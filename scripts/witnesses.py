# /// script
# requires-python = ">=3.14"
# dependencies = [
#     "sympy>=1.14.0",
# ]
# ///
"""Exact witness calculations for Anamnesis.

Every quantity here is computed in exact arithmetic (sympy rationals and
radicals). No floating-point tolerance is used anywhere and no check is
decided numerically: each one is an exact comparison of simplified
expressions, either an equality or a comparison of two rationals. Decimals
are printed only as a reading aid alongside the closed form.

What the checks are. They are matrix and scalar identities about the
concrete data below: overlap agreement, square roots, the normality equation
for ``Theta``, the marginals of ``r_d``, the trace of ``R_d^0`` and ``R_d``,
and their action on named inputs. Complete positivity, CPTP status, and
operational Markovness are nowhere established here; they are proved in
Lean, and the notes below say so where the surrounding mathematics
would otherwise suggest them.

Conventions:

* Fixed tensor-factor order ``A, B, C``. Product bases are lexicographic, so
  a tripartite index is ``a * dB * dC + b * dC + c`` and ``|abc>`` for qubits
  runs ``000, 001, ..., 111``.
* The trace is the ordinary unnormalized matrix trace, so ``Tr(I_H) = dim H``.
  Partial traces use this convention and preserve the total trace.
* ``Tr_A`` traces out the first tensor factor, ``Tr_C`` the last.
* Square roots are the unique positive semidefinite square roots, obtained
  from an exact spectral decomposition.
* ``gamma_B^(-1/2)`` is spectral: ``1/sqrt(lambda)`` on ``lambda > 0`` and zero
  on the kernel. It is not the ordinary inverse.
* Operator products act on the tripartite space by identity extension. With
  order ``A, B, C`` that reads

      Theta_d = (I_A (x) tau_BC^{1/2})
                (I_A (x) gamma_B^{-1/2} (x) I_C)
                (sigma_AB^{1/2} (x) I_C),

  and ``r_d = Theta_d Theta_d^*``.
* The prescribed algebraic test is normality, ``Theta Theta^* = Theta^* Theta``.
* The support-defined Petz expression and its full extension are

      R_d^0(X) = tau_BC^{1/2} ((gamma_B^{-1/2} X gamma_B^{-1/2}) (x) I_C)
                 tau_BC^{1/2},
      R_d(X)   = R_d^0(X) + Tr((I_B - P_B) X) tau_BC,

  with ``P_B`` the support projection of ``gamma_B``.

Run with ``uv run scripts/witnesses.py``. The script exits nonzero if any
check fails.
"""

from __future__ import annotations

import sys
from collections.abc import Callable, Iterable, Sequence

import sympy as sp

Mat = sp.Matrix

# ---------------------------------------------------------------------------
# Exact linear algebra helpers
# ---------------------------------------------------------------------------


def simp(expr):
    """Simplify a scalar or matrix aggressively enough for exact comparison."""
    if isinstance(expr, sp.MatrixBase):
        return expr.applyfunc(lambda e: sp.radsimp(sp.simplify(sp.expand(e))))
    return sp.radsimp(sp.simplify(sp.expand(expr)))


def is_zero(expr) -> bool:
    """Exact zero test for a scalar or a matrix."""
    if isinstance(expr, sp.MatrixBase):
        return bool(simp(expr).is_zero_matrix)
    return simp(expr) == 0


def eq(a, b) -> bool:
    """Exact equality of two scalars or two matrices."""
    return is_zero(a - b)


def kron(*mats: Mat) -> Mat:
    """Kronecker product in the fixed factor order."""
    out = mats[0]
    for right in mats[1:]:
        block = sp.zeros(out.rows * right.rows, out.cols * right.cols)
        for i in range(out.rows):
            for j in range(out.cols):
                if out[i, j] == 0:
                    continue
                block[
                    i * right.rows : (i + 1) * right.rows,
                    j * right.cols : (j + 1) * right.cols,
                ] = out[i, j] * right
        out = block
    return out


def ptrace_first(m: Mat, d1: int, d2: int) -> Mat:
    """Trace out the first factor of a ``d1 (x) d2`` bipartite operator."""
    out = sp.zeros(d2, d2)
    for i in range(d2):
        for j in range(d2):
            out[i, j] = sum(m[k * d2 + i, k * d2 + j] for k in range(d1))
    return out


def ptrace_last(m: Mat, d1: int, d2: int) -> Mat:
    """Trace out the last factor of a ``d1 (x) d2`` bipartite operator."""
    out = sp.zeros(d1, d1)
    for i in range(d1):
        for j in range(d1):
            out[i, j] = sum(m[i * d2 + k, j * d2 + k] for k in range(d2))
    return out


def orthonormalize(vecs: Sequence[Mat]) -> list[Mat]:
    """Gram-Schmidt with the conjugate-linear inner product ``<u, v> = u^* v``."""
    basis: list[Mat] = []
    for raw in vecs:
        w = Mat(raw)
        for u in basis:
            w = w - (u.H * w)[0, 0] * u
        w = simp(w)
        norm_sq = simp((w.H * w)[0, 0])
        if norm_sq == 0:
            continue
        basis.append(simp(w / sp.sqrt(norm_sq)))
    return basis


def spectral(m: Mat) -> list[tuple[sp.Expr, Mat]]:
    """Exact spectral decomposition of a Hermitian matrix.

    Returns ``[(eigenvalue, spectral projector)]``, verified to resolve the
    identity and to reconstruct the input exactly.
    """
    if not eq(m, m.H):
        raise ValueError("spectral decomposition requires a Hermitian matrix")
    pieces: list[tuple[sp.Expr, Mat]] = []
    total = sp.zeros(m.rows, m.rows)
    recon = sp.zeros(m.rows, m.rows)
    for value, _mult, vecs in m.eigenvects():
        value = simp(value)
        if simp(sp.im(value)) != 0:
            raise ValueError(f"non-real eigenvalue {value}")
        proj = sp.zeros(m.rows, m.rows)
        for v in orthonormalize(vecs):
            proj = proj + v * v.H
        proj = simp(proj)
        pieces.append((value, proj))
        total = total + proj
        recon = recon + value * proj
    if not eq(total, sp.eye(m.rows)):
        raise ValueError("spectral projectors do not resolve the identity")
    if not eq(recon, m):
        raise ValueError("spectral reconstruction failed")
    return pieces


def funcalc(m: Mat, f: Callable[[sp.Expr], sp.Expr]) -> Mat:
    """Hermitian functional calculus: ``sum f(lambda) P_lambda``."""
    out = sp.zeros(m.rows, m.rows)
    for value, proj in spectral(m):
        out = out + f(value) * proj
    return simp(out)


def psd_sqrt(m: Mat) -> Mat:
    """The unique positive semidefinite square root."""
    if not is_psd(m):
        raise ValueError("psd_sqrt requires a positive semidefinite matrix")
    return funcalc(m, lambda v: sp.sqrt(v))


def pinv_sqrt(m: Mat) -> Mat:
    """Spectral ``lambda -> 1/sqrt(lambda)`` on the support, zero on the kernel."""
    if not is_psd(m):
        raise ValueError("pinv_sqrt requires a positive semidefinite matrix")
    return funcalc(m, lambda v: sp.Integer(0) if v == 0 else 1 / sp.sqrt(v))


def support_projection(m: Mat) -> Mat:
    """Projection onto the range of a positive semidefinite matrix."""
    return funcalc(m, lambda v: sp.Integer(0) if v == 0 else sp.Integer(1))


def eigenvalues(m: Mat) -> list[tuple[sp.Expr, int]]:
    """Eigenvalues with multiplicities, from the exact spectral decomposition."""
    return [(value, int(simp(proj.trace()))) for value, proj in spectral(m)]


def is_psd(m: Mat) -> bool:
    """Exact positive semidefiniteness test."""
    if not eq(m, m.H):
        return False
    for value, _mult, _vecs in m.eigenvects():
        value = simp(value)
        if simp(sp.im(value)) != 0:
            return False
        if sp.ask(sp.Q.negative(value)) or value < 0:
            return False
    return True


def is_density(m: Mat) -> bool:
    """Positive semidefinite with unit trace."""
    return is_psd(m) and eq(m.trace(), 1)


def von_neumann_entropy(m: Mat) -> sp.Expr:
    """``S(rho) = -sum lambda log lambda`` with ``0 log 0 = 0``, natural log."""
    total = sp.Integer(0)
    for value, mult in eigenvalues(m):
        if value == 0:
            continue
        total = total - mult * value * sp.log(value)
    return sp.simplify(total)


# ---------------------------------------------------------------------------
# The datum, the Petz candidate, and the recovery map
# ---------------------------------------------------------------------------


class Datum:
    """An overlap-agreeing datum together with the constructions it defines."""

    def __init__(
        self, name: str, sigma_ab: Mat, tau_bc: Mat, dims: tuple[int, int, int]
    ):
        self.name = name
        self.dA, self.dB, self.dC = dims
        self.sigma_ab = sigma_ab
        self.tau_bc = tau_bc
        self.gamma_b_from_sigma = ptrace_first(sigma_ab, self.dA, self.dB)
        self.gamma_b_from_tau = ptrace_last(tau_bc, self.dB, self.dC)
        self.overlap_agreement = eq(self.gamma_b_from_sigma, self.gamma_b_from_tau)
        self.gamma_b = self.gamma_b_from_sigma
        self.sqrt_sigma = psd_sqrt(sigma_ab)
        self.sqrt_tau = psd_sqrt(tau_bc)
        self.gamma_pinv_sqrt = pinv_sqrt(self.gamma_b)
        self.p_b = support_projection(self.gamma_b)
        self.theta = simp(
            kron(sp.eye(self.dA), self.sqrt_tau)
            * kron(sp.eye(self.dA), self.gamma_pinv_sqrt, sp.eye(self.dC))
            * kron(self.sqrt_sigma, sp.eye(self.dC))
        )
        self.theta_theta_star = simp(self.theta * self.theta.H)
        self.theta_star_theta = simp(self.theta.H * self.theta)
        self.normal = eq(self.theta_theta_star, self.theta_star_theta)
        self.r_d = self.theta_theta_star

    def rd0(self, x: Mat) -> Mat:
        """``R_d^0(X)``, the support-defined Petz expression."""
        inner = self.gamma_pinv_sqrt * x * self.gamma_pinv_sqrt
        return simp(self.sqrt_tau * kron(inner, sp.eye(self.dC)) * self.sqrt_tau)

    def rd(self, x: Mat) -> Mat:
        """``R_d(X) = R_d^0(X) + Tr((I_B - P_B) X) tau_BC``, the full extension."""
        leak = ((sp.eye(self.dB) - self.p_b) * x).trace()
        return simp(self.rd0(x) + leak * self.tau_bc)

    def id_a_tensor(self, channel: Callable[[Mat], Mat], x_ab: Mat) -> Mat:
        """``(id_A (x) channel)(X_AB)``, acting blockwise in the A index."""
        out = sp.zeros(self.dA * self.dB * self.dC, self.dA * self.dB * self.dC)
        for i in range(self.dA):
            for j in range(self.dA):
                block = x_ab[
                    i * self.dB : (i + 1) * self.dB,
                    j * self.dB : (j + 1) * self.dB,
                ]
                out[
                    i * self.dB * self.dC : (i + 1) * self.dB * self.dC,
                    j * self.dB * self.dC : (j + 1) * self.dB * self.dC,
                ] = channel(block)
        return simp(out)

    def trc_rd(self) -> Mat:
        return ptrace_last(self.r_d, self.dA * self.dB, self.dC)

    def tra_rd(self) -> Mat:
        return ptrace_first(self.r_d, self.dA, self.dB * self.dC)


# ---------------------------------------------------------------------------
# Reporting
# ---------------------------------------------------------------------------


class Report:
    def __init__(self) -> None:
        self.failures: list[str] = []
        self.results: list[tuple[str, bool]] = []

    def section(self, title: str) -> None:
        print()
        print("=" * 72)
        print(title)
        print("=" * 72)

    def note(self, text: str) -> None:
        print(f"  . {text}")

    def value(self, label: str, value) -> None:
        print(f"  {label} = {value}")

    def matrix(self, label: str, m: Mat) -> None:
        print(f"  {label} =")
        for i in range(m.rows):
            row = ", ".join(str(m[i, j]) for j in range(m.cols))
            print(f"      [{row}]")

    def nonzeros(self, label: str, m: Mat, dims: Sequence[int]) -> None:
        print(f"  {label} nonzero entries (row, col as basis labels):")
        found = False
        for i in range(m.rows):
            for j in range(m.cols):
                entry = simp(m[i, j])
                if entry == 0:
                    continue
                found = True
                print(f"      <{label_of(i, dims)}| . |{label_of(j, dims)}> = {entry}")
        if not found:
            print("      (all entries zero)")

    def check(self, name: str, ok: bool) -> bool:
        status = "PASS" if ok else "FAIL"
        print(f"  [{status}] {name}")
        self.results.append((name, ok))
        if not ok:
            self.failures.append(name)
        return ok


def label_of(index: int, dims: Sequence[int]) -> str:
    digits: list[str] = []
    rest = index
    for d in reversed(dims):
        digits.append(str(rest % d))
        rest //= d
    return "".join(reversed(digits))


def diag(entries: Iterable) -> Mat:
    values = list(entries)
    out = sp.zeros(len(values), len(values))
    for i, v in enumerate(values):
        out[i, i] = v
    return out


def ket(dim: int, index: int) -> Mat:
    v = sp.zeros(dim, 1)
    v[index, 0] = 1
    return v


def projector(vec: Mat) -> Mat:
    return simp(vec * vec.H)


R = sp.Rational


# ---------------------------------------------------------------------------
# Check 1: the W state
# ---------------------------------------------------------------------------


def check_w_state(rep: Report) -> None:
    rep.section(
        "Check 1 - W state: an exhibited joint state whose datum fails the test"
    )
    rep.note(
        "rho_W is an ordinary completion of its own marginals. That no Markov "
        "completion of those marginals exists is the criterion, not a result "
        "of this arithmetic."
    )
    dA = dB = dC = 2
    w = (ket(8, 0b001) + ket(8, 0b010) + ket(8, 0b100)) / sp.sqrt(3)
    rho_w = projector(w)
    rep.check("rho_W is a density operator", is_density(rho_w))

    sigma_ab = ptrace_last(rho_w, 4, 2)
    tau_bc = ptrace_first(rho_w, 2, 4)
    expected = Mat([[1, 0, 0, 0], [0, 1, 1, 0], [0, 1, 1, 0], [0, 0, 0, 0]]) / 3
    rep.matrix("sigma_AB = Tr_C rho_W", sigma_ab)
    rep.check("Tr_C rho_W equals the expected matrix", eq(sigma_ab, expected))
    rep.check("Tr_A rho_W equals the expected matrix", eq(tau_bc, expected))

    d = Datum("W", sigma_ab, tau_bc, (dA, dB, dC))
    rep.check("overlap agreement Tr_A sigma_AB = Tr_C tau_BC", d.overlap_agreement)
    rep.matrix("gamma_B", d.gamma_b)
    rep.check("gamma_B = diag(2/3, 1/3)", eq(d.gamma_b, diag([R(2, 3), R(1, 3)])))

    s3 = 1 / sp.sqrt(3)
    s6 = 1 / sp.sqrt(6)
    sqrt_expected = Mat([[s3, 0, 0, 0], [0, s6, s6, 0], [0, s6, s6, 0], [0, 0, 0, 0]])
    rep.matrix("sigma_AB^(1/2)", d.sqrt_sigma)
    rep.check(
        "sigma_AB^(1/2) has 1/sqrt(3) at 00 and 1/sqrt(6) in the 01,10 block",
        eq(d.sqrt_sigma, sqrt_expected),
    )
    rep.check("tau_BC^(1/2) has the same exact form", eq(d.sqrt_tau, sqrt_expected))
    rep.matrix("gamma_B^(-1/2)", d.gamma_pinv_sqrt)

    dims = (dA, dB, dC)
    rep.nonzeros("Theta Theta^*", d.theta_theta_star, dims)
    rep.nonzeros("Theta^* Theta", d.theta_star_theta, dims)

    i001 = 0b001
    tts = simp(d.theta_theta_star[i001, i001])
    stt = simp(d.theta_star_theta[i001, i001])
    rep.value("<001|Theta Theta^*|001>", tts)
    rep.value("<001|Theta^* Theta|001>", stt)
    rep.value("difference", simp(tts - stt))
    rep.check("<001|Theta Theta^*|001> = 1/4", eq(tts, R(1, 4)))
    rep.check("<001|Theta^* Theta|001> = 1/6", eq(stt, R(1, 6)))
    rep.check("the difference is exactly 1/12", eq(tts - stt, R(1, 12)))
    rep.check("normality fails for the W datum", not d.normal)

    rep.value("Tr(r_d)", simp(d.r_d.trace()))
    rep.check("r_d is positive semidefinite", is_psd(d.r_d))
    rep.check("Tr(r_d) = 1", eq(d.r_d.trace(), 1))
    rep.matrix("Tr_C r_d", d.trc_rd())
    rep.check("Tr_C r_d differs from sigma_AB", not eq(d.trc_rd(), sigma_ab))
    rep.check("Tr_A r_d = tau_BC (unconditional BC law)", eq(d.tra_rd(), tau_bc))

    s_ab = von_neumann_entropy(sigma_ab)
    s_bc = von_neumann_entropy(tau_bc)
    s_b = von_neumann_entropy(d.gamma_b)
    s_abc = von_neumann_entropy(rho_w)
    cmi = sp.simplify(s_ab + s_bc - s_b - s_abc)
    rep.value("S(rho_AB)", s_ab)
    rep.value("S(rho_BC)", s_bc)
    rep.value("S(rho_B)", s_b)
    rep.value("S(rho_W)", s_abc)
    rep.value("I(A:C|B)", cmi)
    rep.value("I(A:C|B) decimal", sp.N(cmi, 20))
    rep.check("S(rho_W) = 0 (pure state)", eq(s_abc, 0))
    rep.check(
        "I(A:C|B) = log 3 - (2/3) log 2",
        eq(cmi, sp.log(3) - R(2, 3) * sp.log(2)),
    )
    exp3 = simp(sp.exp(3 * cmi))
    rep.value("exp(3 I(A:C|B))", exp3)
    rep.check("exp(3 I(A:C|B)) = 27/4 exactly", eq(exp3, R(27, 4)))
    rep.check(
        "I(A:C|B) > 0, since exp is strictly increasing and 27/4 > 1",
        bool(R(27, 4) > 1),
    )


# ---------------------------------------------------------------------------
# Check 2: two Bell pairs
# ---------------------------------------------------------------------------


def check_bell(rep: Report) -> None:
    rep.section("Check 2 - Bell pairs: overlap agreement without any joint state")
    dA = dB = dC = 2
    phi = (ket(4, 0b00) + ket(4, 0b11)) / sp.sqrt(2)
    bell = projector(phi)
    d = Datum("Bell", bell, bell, (dA, dB, dC))
    rep.matrix("sigma_AB = tau_BC = |Phi+><Phi+|", bell)
    rep.check("sigma_AB is a density operator", is_density(bell))
    rep.check("overlap agreement holds", d.overlap_agreement)
    rep.matrix("gamma_B", d.gamma_b)
    rep.check("gamma_B = I/2 (maximally mixed)", eq(d.gamma_b, sp.eye(2) / 2))
    rep.check("gamma_B is invertible, so P_B = I_B", eq(d.p_b, sp.eye(2)))

    dims = (dA, dB, dC)
    rep.nonzeros("Theta Theta^*", d.theta_theta_star, dims)
    rep.nonzeros("Theta^* Theta", d.theta_star_theta, dims)
    rep.check("normality fails for the Bell datum", not d.normal)
    rep.check(
        "r_d = (1/2) I_A (x) |Phi+><Phi+|_BC",
        eq(d.r_d, kron(sp.eye(2), bell) / 2),
    )
    rep.check(
        "Theta^* Theta = (1/2) |Phi+><Phi+|_AB (x) I_C",
        eq(d.theta_star_theta, kron(bell, sp.eye(2)) / 2),
    )
    rep.value("Tr(r_d)", simp(d.r_d.trace()))
    rep.check("Tr(r_d) = 1", eq(d.r_d.trace(), 1))
    rep.check("r_d is positive semidefinite", is_psd(d.r_d))
    rep.matrix("Tr_C r_d", d.trc_rd())
    rep.check("Tr_C r_d = I_AB/4, not sigma_AB", eq(d.trc_rd(), sp.eye(4) / 4))
    rep.check("Tr_C r_d differs from sigma_AB", not eq(d.trc_rd(), bell))
    rep.matrix("Tr_A r_d", d.tra_rd())
    rep.check("Tr_A r_d = tau_BC (unconditional BC law)", eq(d.tra_rd(), bell))
    rep.note(
        "Emptiness of the ordinary completion fiber is NOT computed here; it "
        "follows from the pure-marginal extension lemma, not from this test."
    )


# ---------------------------------------------------------------------------
# Check 3: constant B (one-dimensional), two fair bits
# ---------------------------------------------------------------------------


def check_constant_b_trivial(rep: Report) -> None:
    rep.section("Check 3 - constant B (dim 1), two fair bits: controls 3 and 4")
    dA, dB, dC = 2, 1, 2
    p_ind = {(a, c): R(1, 4) for a in range(2) for c in range(2)}
    p_corr = {
        (a, c): (R(1, 2) if a == c else sp.Integer(0))
        for a in range(2)
        for c in range(2)
    }

    sigma_ab = diag([sum(p_ind[(a, c)] for c in range(2)) for a in range(2)])
    tau_bc = diag([sum(p_ind[(a, c)] for a in range(2)) for c in range(2)])
    sigma_ab_corr = diag([sum(p_corr[(a, c)] for c in range(2)) for a in range(2)])
    tau_bc_corr = diag([sum(p_corr[(a, c)] for a in range(2)) for c in range(2)])
    rep.matrix("sigma_AB (from p_ind)", sigma_ab)
    rep.matrix("tau_BC (from p_ind)", tau_bc)
    rep.check("p_ind and p_corr supply the same sigma_AB", eq(sigma_ab, sigma_ab_corr))
    rep.check("p_ind and p_corr supply the same tau_BC", eq(tau_bc, tau_bc_corr))

    d = Datum("constant-B", sigma_ab, tau_bc, (dA, dB, dC))
    rep.check("overlap agreement holds", d.overlap_agreement)
    rep.matrix("gamma_B", d.gamma_b)
    rep.check("gamma_B = [1]", eq(d.gamma_b, sp.eye(1)))
    rep.check("Theta is normal", d.normal)

    rho_ind = diag([p_ind[(a, c)] for a in range(2) for c in range(2)])
    rho_corr = diag([p_corr[(a, c)] for a in range(2) for c in range(2)])
    rep.matrix("r_d", d.r_d)
    rep.check("r_d = diagonal embedding of p_ind", eq(d.r_d, rho_ind))
    rep.check("Tr_C r_d = sigma_AB", eq(d.trc_rd(), sigma_ab))
    rep.check("Tr_A r_d = tau_BC", eq(d.tra_rd(), tau_bc))
    rep.check("rho_corr is a density operator", is_density(rho_corr))
    rep.check(
        "rho_corr has the same AB marginal", eq(ptrace_last(rho_corr, 2, 2), sigma_ab)
    )
    rep.check(
        "rho_corr has the same BC marginal", eq(ptrace_first(rho_corr, 2, 2), tau_bc)
    )
    rep.check("rho_corr != r_d", not eq(rho_corr, d.r_d))
    rep.note(
        "Two distinct joint states share the datum; the reconstruction picks "
        "the independent one, so a Markov completion does not identify the "
        "actual joint state."
    )


# ---------------------------------------------------------------------------
# Check 4: rank-deficient overlap, constant value inside a two-dimensional B
# ---------------------------------------------------------------------------


def check_rank_deficient(rep: Report) -> None:
    rep.section("Check 4 - constant value inside dim-2 B: the support branch")
    dA, dB, dC = 2, 2, 2
    p_ind = {(a, c): R(1, 4) for a in range(2) for c in range(2)}
    p_corr = {
        (a, c): (R(1, 2) if a == c else sp.Integer(0))
        for a in range(2)
        for c in range(2)
    }

    def embed_ab(p):
        return diag(
            [
                sum(p[(a, c)] for c in range(2)) if b == 0 else sp.Integer(0)
                for a in range(dA)
                for b in range(dB)
            ]
        )

    def embed_bc(p):
        return diag(
            [
                sum(p[(a, c)] for a in range(2)) if b == 0 else sp.Integer(0)
                for b in range(dB)
                for c in range(dC)
            ]
        )

    def embed_abc(p):
        return diag(
            [
                p[(a, c)] if b == 0 else sp.Integer(0)
                for a in range(dA)
                for b in range(dB)
                for c in range(dC)
            ]
        )

    sigma_ab = embed_ab(p_ind)
    tau_bc = embed_bc(p_ind)
    rep.matrix("sigma_AB", sigma_ab)
    rep.matrix("tau_BC", tau_bc)
    rep.check("p_corr supplies the same sigma_AB", eq(sigma_ab, embed_ab(p_corr)))
    rep.check("p_corr supplies the same tau_BC", eq(tau_bc, embed_bc(p_corr)))

    d = Datum("rank-deficient", sigma_ab, tau_bc, (dA, dB, dC))
    rep.check("overlap agreement holds", d.overlap_agreement)
    rep.matrix("gamma_B", d.gamma_b)
    rep.check("gamma_B = diag(1, 0) is singular", eq(d.gamma_b, diag([1, 0])))
    rep.matrix("P_B", d.p_b)
    rep.matrix("gamma_B^(-1/2)", d.gamma_pinv_sqrt)
    rep.check(
        "gamma_B^(-1/2) gamma_B gamma_B^(-1/2) = P_B",
        eq(d.gamma_pinv_sqrt * d.gamma_b * d.gamma_pinv_sqrt, d.p_b),
    )
    ia_pb = kron(sp.eye(dA), d.p_b)
    pb_ic = kron(d.p_b, sp.eye(dC))
    rep.check(
        "sigma_AB = (I_A (x) P_B) sigma_AB (I_A (x) P_B)",
        eq(ia_pb * sigma_ab * ia_pb, sigma_ab),
    )
    rep.check(
        "tau_BC = (P_B (x) I_C) tau_BC (P_B (x) I_C)",
        eq(pb_ic * tau_bc * pb_ic, tau_bc),
    )
    rep.check("Theta is normal", d.normal)

    expected_joint = embed_abc(p_ind)
    rep.matrix("r_d", d.r_d)
    rep.check(
        "r_d = diagonal embedding of the independent joint", eq(d.r_d, expected_joint)
    )
    rep.check("Tr_C r_d = sigma_AB", eq(d.trc_rd(), sigma_ab))
    rep.check("Tr_A r_d = tau_BC", eq(d.tra_rd(), tau_bc))

    x00, x01, x10, x11 = sp.symbols("x00 x01 x10 x11")
    x_sym = Mat([[x00, x01], [x10, x11]])
    trace_rd0 = sp.simplify(d.rd0(x_sym).trace())
    trace_pbx = sp.simplify((d.p_b * x_sym).trace())
    rep.value("Tr R_d^0(X) for symbolic X", trace_rd0)
    rep.value("Tr(P_B X)", trace_pbx)
    rep.check(
        "Tr R_d^0(X) = Tr(P_B X) on the full input algebra", eq(trace_rd0, trace_pbx)
    )
    rep.check("Tr R_d^0(X) != Tr X in general", not eq(trace_rd0, x_sym.trace()))
    rep.value("Tr R_d(X) for symbolic X", sp.simplify(d.rd(x_sym).trace()))
    rep.check(
        "R_d is trace preserving on symbolic X", eq(d.rd(x_sym).trace(), x_sym.trace())
    )

    x_out = projector(ket(2, 1))
    rep.matrix("X = |1><1|", x_out)
    rep.check(
        "R_d^0(|1><1|) = 0 (outside the support)", eq(d.rd0(x_out), sp.zeros(4, 4))
    )
    rep.check("Tr R_d^0(|1><1|) = 0 != Tr(|1><1|) = 1", eq(d.rd0(x_out).trace(), 0))
    rep.check("R_d(|1><1|) = tau_BC", eq(d.rd(x_out), tau_bc))
    rep.check("Tr R_d(|1><1|) = 1", eq(d.rd(x_out).trace(), 1))

    x_in = projector(ket(2, 0))
    rep.check(
        "R_d(X) = R_d^0(X) whenever X = P_B X P_B",
        eq(d.rd(x_in), d.rd0(x_in)),
    )
    rep.check("R_d(gamma_B) = tau_BC", eq(d.rd(d.gamma_b), tau_bc))
    rep.check(
        "(id_A (x) R_d)(sigma_AB) = r_d",
        eq(d.id_a_tensor(d.rd, sigma_ab), d.r_d),
    )
    rep.check(
        "(id_A (x) R_d^0)(sigma_AB) = r_d",
        eq(d.id_a_tensor(d.rd0, sigma_ab), d.r_d),
    )


# ---------------------------------------------------------------------------
# Check 5: classical formula specialization with a zero-mass b
# ---------------------------------------------------------------------------


def check_classical_specialization(rep: Report) -> None:
    rep.section("Check 5 - classical p_* specialization with a zero-mass b")
    dA, dB, dC = 2, 3, 2
    p_ab = {
        (0, 0): R(1, 5),
        (1, 0): R(3, 10),
        (0, 1): R(1, 10),
        (1, 1): R(2, 5),
        (0, 2): sp.Integer(0),
        (1, 2): sp.Integer(0),
    }
    p_bc = {
        (0, 0): R(1, 4),
        (0, 1): R(1, 4),
        (1, 0): R(1, 10),
        (1, 1): R(2, 5),
        (2, 0): sp.Integer(0),
        (2, 1): sp.Integer(0),
    }
    p_b = [sum(p_ab[(a, b)] for a in range(dA)) for b in range(dB)]
    rep.value("p_AB", {k: str(v) for k, v in p_ab.items()})
    rep.value("p_BC", {k: str(v) for k, v in p_bc.items()})
    rep.value("p_B", [str(v) for v in p_b])
    rep.check("p_AB sums to 1", eq(sum(p_ab.values()), 1))
    rep.check("p_BC sums to 1", eq(sum(p_bc.values()), 1))
    rep.check("p_B(2) = 0 (zero-mass branch is exercised)", eq(p_b[2], 0))
    rep.check(
        "p_B from p_BC agrees",
        all(eq(p_b[b], sum(p_bc[(b, c)] for c in range(dC))) for b in range(dB)),
    )

    sigma_ab = diag([p_ab[(a, b)] for a in range(dA) for b in range(dB)])
    tau_bc = diag([p_bc[(b, c)] for b in range(dB) for c in range(dC)])
    d = Datum("classical", sigma_ab, tau_bc, (dA, dB, dC))
    rep.check("overlap agreement holds", d.overlap_agreement)
    rep.check("gamma_B = diag(p_B)", eq(d.gamma_b, diag(p_b)))
    rep.check("Theta is normal", d.normal)

    def p_star(a, b, c):
        if p_b[b] == 0:
            return sp.Integer(0)
        return p_ab[(a, b)] * p_bc[(b, c)] / p_b[b]

    joint = diag(
        [p_star(a, b, c) for a in range(dA) for b in range(dB) for c in range(dC)]
    )
    rep.value(
        "p_* nonzero values",
        {
            f"({a},{b},{c})": str(p_star(a, b, c))
            for a in range(dA)
            for b in range(dB)
            for c in range(dC)
            if p_star(a, b, c) != 0
        },
    )
    rep.check("p_* sums to 1", eq(joint.trace(), 1))
    rep.check("r_d = diagonal embedding of p_*", eq(d.r_d, joint))
    rep.check("Tr_C r_d = sigma_AB", eq(d.trc_rd(), sigma_ab))
    rep.check("Tr_A r_d = tau_BC", eq(d.tra_rd(), tau_bc))
    rep.check(
        "(id_A (x) R_d)(sigma_AB) = r_d",
        eq(d.id_a_tensor(d.rd, sigma_ab), d.r_d),
    )
    rep.check("R_d(gamma_B) = tau_BC", eq(d.rd(d.gamma_b), tau_bc))


# ---------------------------------------------------------------------------
# Check 6: reconnaissance, a non-diagonal singular witness that passes
# ---------------------------------------------------------------------------


def check_nondiagonal_singular(rep: Report) -> None:
    rep.section("Check 6 (reconnaissance) - non-diagonal singular datum that passes")
    rep.note(
        "sigma_AB is pure and entangled with a rank-2 marginal inside a "
        "three-dimensional B, so gamma_B is singular and the extended "
        "marginals do not commute. The joint state sigma_AB (x) rho_C is a "
        "product across the AB | C cut, so the criterion predicts a passing "
        "normality test. Markovness itself is proved in Lean; it is not a "
        "conclusion of the checks below."
    )
    dA, dB, dC = 2, 3, 2
    psi = sp.sqrt(R(2, 3)) * ket(dA * dB, 0 * dB + 0) + sp.sqrt(R(1, 3)) * ket(
        dA * dB, 1 * dB + 1
    )
    sigma_ab = projector(psi)
    rho_c = Mat([[R(1, 2), R(1, 4)], [R(1, 4), R(1, 2)]])
    gamma_b = ptrace_first(sigma_ab, dA, dB)
    tau_bc = kron(gamma_b, rho_c)

    rep.matrix("sigma_AB (pure, entangled)", sigma_ab)
    rep.matrix("rho_C", rho_c)
    rep.matrix("gamma_B", gamma_b)
    rep.check("sigma_AB is a pure density operator", is_density(sigma_ab))
    rep.check("sigma_AB is a rank-one projector", eq(sigma_ab * sigma_ab, sigma_ab))
    rep.check("tau_BC is a density operator", is_density(tau_bc))
    rep.check("gamma_B is singular", eq(gamma_b.det(), 0))
    rep.check("gamma_B has rank 2 in dim 3", gamma_b.rank() == 2)

    d = Datum("nondiag-singular", sigma_ab, tau_bc, (dA, dB, dC))
    rep.check("overlap agreement holds", d.overlap_agreement)
    comm = simp(
        kron(sigma_ab, sp.eye(dC)) * kron(sp.eye(dA), tau_bc)
        - kron(sp.eye(dA), tau_bc) * kron(sigma_ab, sp.eye(dC))
    )
    rep.check(
        "the extended marginals do not commute",
        not comm.is_zero_matrix,
    )
    rep.check("Theta is normal", d.normal)
    rep.check("r_d is a density operator", is_density(d.r_d))
    rep.check(
        "r_d = sigma_AB (x) rho_C",
        eq(d.r_d, kron(sigma_ab, rho_c)),
    )
    rep.check("Tr_C r_d = sigma_AB", eq(d.trc_rd(), sigma_ab))
    rep.check("Tr_A r_d = tau_BC", eq(d.tra_rd(), tau_bc))
    rep.check("R_d(gamma_B) = tau_BC", eq(d.rd(d.gamma_b), tau_bc))
    rep.check(
        "(id_A (x) R_d)(sigma_AB) = r_d",
        eq(d.id_a_tensor(d.rd, sigma_ab), d.r_d),
    )
    x_out = projector(ket(dB, 2))
    rep.check(
        "R_d^0(|2><2|) = 0 (outside the support)",
        eq(d.rd0(x_out), sp.zeros(dB * dC, dB * dC)),
    )
    rep.check("R_d(|2><2|) = tau_BC", eq(d.rd(x_out), tau_bc))


# ---------------------------------------------------------------------------
# Check 7: the cat family
# ---------------------------------------------------------------------------


def check_cat(rep: Report, p: sp.Expr) -> None:
    rep.section(f"Cat state sqrt(p)|000> + sqrt(1-p)|111>, p = {p}")
    q = 1 - p
    psi = sp.sqrt(p) * ket(8, 0) + sp.sqrt(q) * ket(8, 7)
    rho = projector(psi)
    sigma_ab = ptrace_last(rho, 4, 2)
    tau_bc = ptrace_first(rho, 2, 4)
    rep.check("rho is a density operator", is_density(rho))
    rep.check("sigma_AB = diag(p, 0, 0, 1-p)", eq(sigma_ab, diag([p, 0, 0, q])))
    rep.check("tau_BC = diag(p, 0, 0, 1-p)", eq(tau_bc, diag([p, 0, 0, q])))
    d = Datum("cat", sigma_ab, tau_bc, (2, 2, 2))
    rep.check("overlap agreement holds", d.overlap_agreement)
    rep.check("gamma_B = diag(p, 1-p)", eq(d.gamma_b, diag([p, q])))
    rep.check("Theta is normal", d.normal)
    dephased = diag([p, 0, 0, 0, 0, 0, 0, q])
    rep.check("r_d is the dephased mixture", eq(d.r_d, dephased))
    rep.check("r_d differs from rho", not eq(d.r_d, rho))
    cmi = sp.simplify(
        von_neumann_entropy(sigma_ab)
        + von_neumann_entropy(tau_bc)
        - von_neumann_entropy(d.gamma_b)
        - von_neumann_entropy(rho)
    )
    rep.value("I(A:C|B)", cmi)
    rep.check(
        "I(A:C|B) = -p log p - (1-p) log(1-p)",
        eq(cmi, -p * sp.log(p) - q * sp.log(q)),
    )
    overlap = simp((psi.H * d.r_d * psi)[0, 0])
    rep.value("<psi| r_d |psi>", overlap)
    rep.check("<psi| r_d |psi> = p^2 + (1-p)^2", eq(overlap, p**2 + q**2))


# ---------------------------------------------------------------------------


def main() -> None:
    rep = Report()
    print("Anamnesis - exact witness calculations")
    print("All arithmetic is exact; no numerical tolerance is used.")
    check_w_state(rep)
    check_bell(rep)
    check_constant_b_trivial(rep)
    check_rank_deficient(rep)
    check_classical_specialization(rep)
    check_nondiagonal_singular(rep)
    check_cat(rep, R(1, 3))
    check_cat(rep, R(1, 2))

    rep.section("Summary")
    passed = sum(1 for _, ok in rep.results if ok)
    print(f"  {passed}/{len(rep.results)} checks passed")
    if rep.failures:
        for name in rep.failures:
            print(f"  FAILED: {name}")
        sys.exit(1)
    print("  All checks passed.")


if __name__ == "__main__":
    main()
