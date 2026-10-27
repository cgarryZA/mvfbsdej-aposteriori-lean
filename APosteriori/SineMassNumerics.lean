/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order

/-!
# The energy of the martingale of the sine-terminal benchmark at the printed data

§7.1.1 of the a-posteriori paper reports `E|M^π_N|² = 1.7 × 10⁻⁴` at `N = 80` for the
sine-terminal benchmark of §6.1.3 at its printed data. With `τ = 1/80`, the one-step factors
`φ = exp(τ ψ(2))`, `φ₄ = exp(τ ψ(4))` of the Lévy exponent `ψ(u) = −u² σ₀²/2 + e^{iuh₀} − 1 − iuh₀`
(`σ₀ = 0.4`, `h₀ = 0.3`, one unit mark), the initial character `χ₀ = e^{1.2 i − 2}` of
`N(0.3, 0.5²)` at `4`, the second moments `R = 0.64 + |e^{0.6 i} − 1|²`,
`S = −0.64 + (e^{0.6 i} − 1)²` and `E₂(z) = e^z − 1 − z`, the closed form of the energy is

`mass = ∑_{i<80} (ε²/2) (|φ^{80−i}|² E₂(τR) − ℜ(φ^{2(80−i)} χ₀ φ₄^i E₂(τS)))`, `ε = 0.3`.

It is enclosed by arithmetic on closed discs of `ℂ` with rational centres and radii (`Ball`):
sums, products, rational multiples, and `exp` through its Taylor polynomial at the centre
(`Complex.exp_bound`) together with `|e^w − 1| ≤ 2|w|`. The discs of the base quantities and of
the powers `φʲ`, `φ₄ʲ`, `j ≤ 80`, are given as certificates in units of `10⁻¹²`; each certificate
contains the disc computed from the previous ones, an inequality between rationals decided by
evaluation. Summing the enclosures of the terms gives `1.65 · 10⁻⁴ < mass < 1.75 · 10⁻⁴`
(`mass_bounds`).

## Main definitions

* `APosteriori.SineMassNumerics.Ball` — a closed disc with rational centre and radius, with its
  arithmetic (`add`, `sub`, `mul`, `smul`, `expBall`) and the inclusion test `Le`.
* `APosteriori.SineMassNumerics.mass` — the closed form of the energy.

## Main statements

* `APosteriori.SineMassNumerics.Ball.mem_mul`, `APosteriori.SineMassNumerics.Ball.mem_expBall` —
  the arithmetic of discs encloses the operations.
* `APosteriori.SineMassNumerics.mass_bounds` — `1.65 · 10⁻⁴ < mass < 1.75 · 10⁻⁴`.
-/

namespace APosteriori.SineMassNumerics

open Complex Finset

/-! ### Discs with rational centre and radius -/

/-- A closed disc of `ℂ` with rational centre `re + i im` and rational radius `r`. -/
structure Ball where
  /-- The real part of the centre. -/
  re : ℚ
  /-- The imaginary part of the centre. -/
  im : ℚ
  /-- The radius. -/
  r : ℚ

namespace Ball

/-- The centre of a disc. -/
noncomputable def ctr (b : Ball) : ℂ := ⟨b.re, b.im⟩

@[simp] theorem ctr_re (b : Ball) : b.ctr.re = b.re := rfl

@[simp] theorem ctr_im (b : Ball) : b.ctr.im = b.im := rfl

/-- `z` lies in the disc `b`. -/
def Mem (b : Ball) (z : ℂ) : Prop := ‖z - b.ctr‖ ≤ (b.r : ℝ)

/-- The bound `|re| + |im|` of the modulus of the centre. -/
def n1 (b : Ball) : ℚ := |b.re| + |b.im|

/-- The sum of two discs. -/
def add (a b : Ball) : Ball := ⟨a.re + b.re, a.im + b.im, a.r + b.r⟩

/-- The difference of two discs. -/
def sub (a b : Ball) : Ball := ⟨a.re - b.re, a.im - b.im, a.r + b.r⟩

/-- A disc containing the products of two discs. -/
def mul (a b : Ball) : Ball :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re, a.n1 * b.r + b.n1 * a.r + a.r * b.r⟩

/-- A rational multiple of a disc. -/
def smul (q : ℚ) (b : Ball) : Ball := ⟨q * b.re, q * b.im, |q| * b.r⟩

/-- The disc `a` lies inside the disc `b`, tested with `|Δre| + |Δim| + r_a ≤ r_b`. -/
def Le (a b : Ball) : Bool := decide (|a.re - b.re| + |a.im - b.im| + a.r ≤ b.r)

/-- `(xⁿ / n!, ∑_{m<n} xᵐ / m!)` at the centre of `x`, the radius ignored. -/
def taylorAux (x : Ball) : ℕ → Ball × Ball
  | 0 => (⟨1, 0, 0⟩, ⟨0, 0, 0⟩)
  | n + 1 =>
    let p := taylorAux x n
    (⟨(p.1.re * x.re - p.1.im * x.im) / (n + 1), (p.1.re * x.im + p.1.im * x.re) / (n + 1), 0⟩,
      ⟨p.2.re + p.1.re, p.2.im + p.1.im, 0⟩)

/-- A disc containing `exp z` for `z` in `x`, from the Taylor polynomial of degree `n − 1` at the
centre: valid for `|re| + |im| ≤ 1` and `r ≤ 1`. -/
def expBall (x : Ball) (n : ℕ) : Ball :=
  let T := (taylorAux x n).2
  let e : ℚ := x.n1 ^ n * ((n + 1) / (n.factorial * n))
  ⟨T.re, T.im, e + (T.n1 + e) * 2 * x.r⟩

/-- The lower bound `max(0, |re| − r)² + max(0, |im| − r)²` of `|z|²` on a disc. -/
def nsqLo (b : Ball) : ℚ := max 0 (|b.re| - b.r) ^ 2 + max 0 (|b.im| - b.r) ^ 2

/-- The upper bound `(|re| + r)² + (|im| + r)²` of `|z|²` on a disc. -/
def nsqHi (b : Ball) : ℚ := (|b.re| + b.r) ^ 2 + (|b.im| + b.r) ^ 2

/-! #### Soundness -/

variable {a b x : Ball} {z w : ℂ}

/-- The modulus of the centre is at most `|re| + |im|`. -/
theorem norm_ctr_le (b : Ball) : ‖b.ctr‖ ≤ (b.n1 : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp [n1]

/-- A disc included in another by `Le` encloses nothing more. -/
theorem Mem.mono (hz : a.Mem z) (h : a.Le b = true) : b.Mem z := by
  simp only [Le, decide_eq_true_eq] at h
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  have hd : ‖a.ctr - b.ctr‖ ≤ |(a.re : ℝ) - b.re| + |(a.im : ℝ) - b.im| :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq (by simp))
  unfold Mem at hz ⊢
  calc ‖z - b.ctr‖ = ‖(z - a.ctr) + (a.ctr - b.ctr)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z - a.ctr‖ + ‖a.ctr - b.ctr‖ := norm_add_le _ _
    _ ≤ (b.r : ℝ) := by linarith

/-- The sum of discs encloses the sums. -/
theorem mem_add (ha : a.Mem z) (hb : b.Mem w) : (a.add b).Mem (z + w) := by
  have e : z + w - (a.add b).ctr = (z - a.ctr) + (w - b.ctr) := by
    apply Complex.ext <;> simp [add, ctr] <;> ring
  unfold Mem at *
  rw [e]
  refine (norm_add_le _ _).trans ?_
  simp only [add, Rat.cast_add]
  linarith

/-- The difference of discs encloses the differences. -/
theorem mem_sub (ha : a.Mem z) (hb : b.Mem w) : (a.sub b).Mem (z - w) := by
  have e : z - w - (a.sub b).ctr = (z - a.ctr) - (w - b.ctr) := by
    apply Complex.ext <;> simp [sub, ctr] <;> ring
  unfold Mem at *
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  simp only [sub, Rat.cast_add]
  linarith

/-- The product of discs encloses the products:
`|zw − cd| ≤ |z − c| |w − d| + |c| |w − d| + |d| |z − c|`. -/
theorem mem_mul (ha : a.Mem z) (hb : b.Mem w) : (a.mul b).Mem (z * w) := by
  have e : z * w - (a.mul b).ctr
      = (z - a.ctr) * (w - b.ctr) + a.ctr * (w - b.ctr) + b.ctr * (z - a.ctr) := by
    have hc : (a.mul b).ctr = a.ctr * b.ctr := by
      apply Complex.ext <;> simp [mul, ctr, Complex.mul_re, Complex.mul_im]
    rw [hc]
    ring
  unfold Mem at *
  rw [e]
  have h1 := norm_ctr_le a
  have h2 := norm_ctr_le b
  have hr : (0 : ℝ) ≤ b.r := (norm_nonneg _).trans hb
  have hr' : (0 : ℝ) ≤ a.r := (norm_nonneg _).trans ha
  have n1a : (0 : ℝ) ≤ a.n1 := (norm_nonneg _).trans h1
  have n1b : (0 : ℝ) ≤ b.n1 := (norm_nonneg _).trans h2
  calc ‖(z - a.ctr) * (w - b.ctr) + a.ctr * (w - b.ctr) + b.ctr * (z - a.ctr)‖
      ≤ ‖z - a.ctr‖ * ‖w - b.ctr‖ + ‖a.ctr‖ * ‖w - b.ctr‖ + ‖b.ctr‖ * ‖z - a.ctr‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (b.ctr)]
        refine add_le_add ((norm_add_le _ _).trans (le_of_eq ?_)) le_rfl
        rw [norm_mul, norm_mul]
    _ ≤ (a.r : ℝ) * b.r + a.n1 * b.r + b.n1 * a.r :=
        add_le_add (add_le_add (mul_le_mul ha hb (norm_nonneg _) hr')
          (mul_le_mul h1 hb (norm_nonneg _) n1a)) (mul_le_mul h2 ha (norm_nonneg _) n1b)
    _ = ((a.mul b).r : ℝ) := by simp only [mul, n1]; push_cast; ring

/-- A rational multiple of a disc encloses the multiples. -/
theorem mem_smul (q : ℚ) (hb : b.Mem z) : (b.smul q).Mem ((q : ℝ) * z) := by
  have e : ((q : ℝ) : ℂ) * z - (b.smul q).ctr = ((q : ℝ) : ℂ) * (z - b.ctr) := by
    apply Complex.ext <;> simp [smul, ctr] <;> ring
  unfold Mem at *
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp only [smul, Rat.cast_mul, Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- A point lies in a disc centred at it. -/
theorem mem_exact (hre : z.re = b.re) (him : z.im = b.im) (hr : 0 ≤ b.r) : b.Mem z := by
  have : z - b.ctr = 0 := by apply Complex.ext <;> simp [hre, him]
  unfold Mem
  rw [this, norm_zero]
  exact_mod_cast hr

/-- A real number in `[lo, hi]` lies in the disc of centre `(lo + hi)/2` and radius
`(hi − lo)/2`. -/
theorem mem_ofReal {t : ℝ} {lo hi : ℚ} (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) :
    (⟨(lo + hi) / 2, 0, (hi - lo) / 2⟩ : Ball).Mem t := by
  have e : (t : ℂ) - (⟨(lo + hi) / 2, 0, (hi - lo) / 2⟩ : Ball).ctr
      = ((t - ((lo : ℝ) + hi) / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ctr]
  unfold Mem
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  push_cast
  constructor <;> linarith

/-- The real part over a disc lies within the radius of the real part of the centre. -/
theorem re_mem (hb : b.Mem z) : (b.re : ℝ) - b.r ≤ z.re ∧ z.re ≤ b.re + b.r := by
  have h := (Complex.abs_re_le_norm (z - b.ctr)).trans hb
  rw [Complex.sub_re, ctr_re, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- The imaginary part over a disc lies within the radius of that of the centre. -/
theorem im_mem (hb : b.Mem z) : (b.im : ℝ) - b.r ≤ z.im ∧ z.im ≤ b.im + b.r := by
  have h := (Complex.abs_im_le_norm (z - b.ctr)).trans hb
  rw [Complex.sub_im, ctr_im, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- `nsqLo` and `nsqHi` bound `|z|²` over a disc. -/
theorem nsq_mem (hb : b.Mem z) : (b.nsqLo : ℝ) ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ b.nsqHi := by
  obtain ⟨h1, h2⟩ := re_mem hb
  obtain ⟨h3, h4⟩ := im_mem hb
  have hr : (0 : ℝ) ≤ b.r := (norm_nonneg _).trans hb
  have hn : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]
    ring
  have hre1 : |z.re| ≤ |(b.re : ℝ)| + b.r := by
    rw [abs_le]; constructor <;> cases abs_cases (b.re : ℝ) <;> linarith
  have him1 : |z.im| ≤ |(b.im : ℝ)| + b.r := by
    rw [abs_le]; constructor <;> cases abs_cases (b.im : ℝ) <;> linarith
  have hre2 : |(b.re : ℝ)| - b.r ≤ |z.re| := by
    cases abs_cases (b.re : ℝ) <;> cases abs_cases z.re <;> linarith
  have him2 : |(b.im : ℝ)| - b.r ≤ |z.im| := by
    cases abs_cases (b.im : ℝ) <;> cases abs_cases z.im <;> linarith
  rw [hn]
  simp only [nsqLo, nsqHi]
  push_cast
  constructor
  · gcongr
    · exact max_le (abs_nonneg _) hre2
    · exact max_le (abs_nonneg _) him2
  · gcongr

/-- `taylorAux` computes `xⁿ / n!` and `∑_{m<n} xᵐ / m!` at the centre. -/
theorem ctr_taylorAux (x : Ball) (n : ℕ) :
    (x.taylorAux n).1.ctr = x.ctr ^ n / n.factorial
      ∧ (x.taylorAux n).2.ctr = ∑ m ∈ range n, x.ctr ^ m / m.factorial := by
  induction n with
  | zero => constructor <;> apply Complex.ext <;> simp [taylorAux, ctr]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : (x.taylorAux (n + 1)).1.ctr
        = ((1 / (n + 1) : ℝ) : ℂ) * ((x.taylorAux n).1.ctr * x.ctr) := by
      apply Complex.ext <;> simp only [taylorAux, ctr, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> push_cast <;> ring
    have h2 : (x.taylorAux (n + 1)).2.ctr = (x.taylorAux n).2.ctr + (x.taylorAux n).1.ctr := by
      apply Complex.ext <;> simp [taylorAux, ctr]
    refine ⟨?_, ?_⟩
    · rw [h1, ih1, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    · rw [h2, ih1, ih2, sum_range_succ]

/-- **`expBall` encloses `exp`**: for `z` in `x` with `|re| + |im| ≤ 1` and `r ≤ 1`,
`|e^z − T| ≤ E + (|T| + E) 2r`, `T` the Taylor polynomial at the centre and `E` its remainder
bound. -/
theorem mem_expBall (hz : x.Mem z) (ha : x.n1 ≤ 1) (hr : x.r ≤ 1) {n : ℕ} (hn : 0 < n) :
    (x.expBall n).Mem (cexp z) := by
  set X := x.ctr with hX
  set T := (x.taylorAux n).2 with hT
  have ha' : (x.n1 : ℝ) ≤ 1 := by exact_mod_cast ha
  have hr' : (x.r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hX1 : ‖X‖ ≤ x.n1 := norm_ctr_le x
  have hTc : T.ctr = ∑ m ∈ range n, X ^ m / m.factorial := (ctr_taylorAux x n).2
  have hb := Complex.exp_bound (hX1.trans ha') hn
  rw [← hTc] at hb
  set e : ℝ := (x.n1 : ℝ) ^ n * ((n + 1) / (n.factorial * n)) with he
  have hbe : ‖cexp X - T.ctr‖ ≤ e := by
    refine hb.trans ?_
    rw [he, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    gcongr
  have hw : ‖z - X‖ ≤ x.r := hz
  have hw1 : ‖cexp (z - X) - 1‖ ≤ 2 * x.r :=
    (Complex.norm_exp_sub_one_le (hw.trans hr')).trans (by linarith)
  have hsplit : cexp z - T.ctr = cexp X * (cexp (z - X) - 1) + (cexp X - T.ctr) := by
    rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
    ring
  have hexpX : ‖cexp X‖ ≤ T.n1 + e := by
    calc ‖cexp X‖ = ‖T.ctr + (cexp X - T.ctr)‖ := by rw [add_sub_cancel]
      _ ≤ ‖T.ctr‖ + ‖cexp X - T.ctr‖ := norm_add_le _ _
      _ ≤ T.n1 + e := add_le_add (norm_ctr_le T) hbe
  have he0 : 0 ≤ e := (norm_nonneg _).trans hbe
  have hr0 : (0 : ℝ) ≤ x.r := (norm_nonneg _).trans hw
  unfold Mem
  have hctr : (x.expBall n).ctr = T.ctr := rfl
  rw [hctr, hsplit]
  calc ‖cexp X * (cexp (z - X) - 1) + (cexp X - T.ctr)‖
      ≤ ‖cexp X‖ * ‖cexp (z - X) - 1‖ + ‖cexp X - T.ctr‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ (T.n1 + e) * (2 * x.r) + e :=
        add_le_add (mul_le_mul hexpX hw1 (norm_nonneg _)
          (add_nonneg ((norm_nonneg _).trans (norm_ctr_le T)) he0)) hbe
    _ = ((x.expBall n).r : ℝ) := by
        simp only [expBall, he, ← hT]
        push_cast
        ring

end Ball

/-! ### The certificates -/

namespace Ball

/-- A disc from integers in units of `10⁻¹²`. -/
def ofInts (t : ℤ × ℤ × ℤ) : Ball := ⟨t.1 / 10 ^ 12, t.2.1 / 10 ^ 12, t.2.2 / 10 ^ 12⟩

/-- The point `1`. -/
def one : Ball := ⟨1, 0, 0⟩

/-- A disc on which `exp` is enclosed by `expBall`: `|re| + |im| ≤ 1` and `r ≤ 1`. -/
def ExpOk (b : Ball) : Bool := decide (b.n1 ≤ 1) && decide (b.r ≤ 1)

/-- `1` lies in the disc `one`. -/
theorem mem_one : one.Mem 1 := mem_exact (by simp [one]) (by simp [one]) (by simp [one])

/-- Membership along an equality of points. -/
theorem Mem.congr {b : Ball} {z z' : ℂ} (h : b.Mem z) (e : z = z') : b.Mem z' := e ▸ h

/-- `mem_expBall` with the conditions on the disc tested by `ExpOk`. -/
theorem mem_expBall' {x : Ball} {z : ℂ} (hz : x.Mem z) (h : x.ExpOk = true) {n : ℕ}
    (hn : 0 < n) : (x.expBall n).Mem (cexp z) := by
  simp only [ExpOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact mem_expBall hz h.1 h.2 hn

/-- Powers along a chain of discs: if `c₀ ∋ 1` and `c_{j+1} ⊇ c_j · b`, then `c_j ∋ z^j`. -/
theorem mem_pow_chain {c : ℕ → Ball} {b : Ball} {z : ℂ} (hb : b.Mem z) (h0 : one.Le (c 0) = true)
    (hc : ∀ j < 80, ((c j).mul b).Le (c (j + 1)) = true) : ∀ j ≤ 80, (c j).Mem (z ^ j) := by
  intro j hj
  induction j with
  | zero => exact (mem_one.mono h0).congr (pow_zero z).symm
  | succ j ih =>
    exact ((mem_mul (ih (by omega)) hb).mono (hc j (by omega))).congr (pow_succ z j).symm

end Ball

open Ball

/-- A disc containing `e^{0.6 i}`. -/
def u0b : Ball := ofInts (825335614910, 564642473395, 2)

/-- A disc containing `e^{1.2 i}`. -/
def u2b : Ball := ofInts (362357754477, 932039085968, 8)

/-- A disc containing `τ ψ(2)`. -/
def tp1b : Ball := ofInts (-6183304814, -441969083, 2)

/-- A disc containing `φ = e^{τ ψ(2)}`. -/
def phib : Ball := ofInts (993835675408, -439244671, 6)

/-- A disc containing `τ ψ(4)`. -/
def tp4b : Ball := ofInts (-23970528069, -3349511425, 2)

/-- A disc containing `φ₄ = e^{τ ψ(4)}`. -/
def phi4b : Ball := ofInts (976309006465, -3270170401, 6)

/-- A disc containing `e^{−1/2 + 0.3 i}`. -/
def w1b : Ball := ofInts (579440870997, 179242065905, 2)

/-- A disc containing `e^{−1 + 0.6 i}`. -/
def w2b : Ball := ofInts (303624004792, 207720357575, 5)

/-- A disc containing `χ₀ = e^{−2 + 1.2 i}`. -/
def chi0b : Ball := ofInts (49039789335, 126137773687, 7)

/-- A disc containing `τ R`. -/
def tRb : Ball := ofInts (12366609627, 0, 2)

/-- A disc containing `E₂(τ R)`. -/
def E2Rb : Ball := ofInts (76782704, 0, 8)

/-- A disc containing `τ S`. -/
def tSb : Ball := ofInts (-11603918442, -2465573260, 2)

/-- A disc containing `E₂(τ S)`. -/
def E2Sb : Ball := ofInts (64061345, 28447425, 8)

/-- The discs of `φ^j`, `j ≤ 80`, in units of `10⁻¹²`. -/
def powPhi : List (ℤ × ℤ × ℤ) :=
  [(1000000000000, 0, 0), (993835675408, -439244671, 7), (987709156778, -873074049, 15),
   (981620213440, -1301538121, 23), (975568616125, -1724686465, 31),
   (969554136954, -2142568254, 39), (963576549433, -2555232256, 47),
   (957635628441, -2962726839, 55), (951731150224, -3365099976, 63),
   (945862892387, -3762399243, 71), (940030633885, -4154671828, 78),
   (934234155014, -4541964529, 85), (928473237404, -4924323759, 92),
   (922747664011, -5301795551, 99), (917057219108, -5674425556, 106),
   (911401688279, -6042259051, 113), (905780858409, -6405340940, 120),
   (900194517677, -6763715754, 127), (894642455548, -7117427659, 134),
   (889124462766, -7466520456, 140), (883640331346, -7811037582, 147),
   (878189854564, -8151022118, 154), (872772826954, -8486516786, 160),
   (867389044296, -8817563955, 166), (862038303611, -9144205644, 172),
   (856720403153, -9466483523, 178), (851435142401, -9784438917, 184),
   (846182322052, -10098112809, 190), (840961744013, -10407545840, 196),
   (835773211394, -10712778314, 202), (830616528503, -11013850200, 208),
   (825491500835, -11310801136, 214), (820397935067, -11603670429, 220),
   (815335639050, -11892497059, 226), (810304421804, -12177319681, 232),
   (805304093507, -12458176629, 237), (800334465492, -12735105916, 242),
   (795395350237, -13008145238, 248), (790486561361, -13277331977, 254),
   (785607913614, -13542703203, 259), (780759222872, -13804295674, 264),
   (775940306131, -14062145843, 269), (771150981497, -14316289856, 274),
   (766391068184, -14566763558, 280), (761660386502, -14813602492, 285),
   (756958757855, -15056841904, 290), (752286004731, -15296516744, 295),
   (747641950698, -15532661668, 300), (743026420396, -15765311042, 305),
   (738439239531, -15994498943, 310), (733880234869, -16220259161, 315),
   (729349234227, -16442625201, 320), (724846066471, -16661630287, 325),
   (720370561506, -16877307362, 330), (715922550271, -17089689091, 335),
   (711501864734, -17298807865, 340), (707108337883, -17504695801, 344),
   (702741803722, -17707384743, 349), (698402097265, -17906906268, 353),
   (694089054529, -18103291685, 357), (689802512527, -18296572037, 361),
   (685542309264, -18486778106, 365), (681308283729, -18673940411, 369),
   (677100275892, -18858089214, 373), (672918126695, -19039254519, 377),
   (668761678047, -19217466075, 381), (664630772819, -19392753380, 385),
   (660525254838, -19565145679, 389), (656444968880, -19734671969, 393),
   (652389760666, -19901361000, 397), (648359476854, -20065241277, 401),
   (644353965036, -20226341062, 404), (640373073731, -20384688376, 408),
   (636416652379, -20540311000, 412), (632484551336, -20693236479, 415),
   (628576621868, -20843492121, 418), (624692716147, -20991105001, 421),
   (620832687243, -21136101963, 425), (616996389121, -21278509619, 429),
   (613183676634, -21418354355, 432), (609394405519, -21555662329, 435)]

/-- The discs of `φ₄^j`, `j ≤ 80`, in units of `10⁻¹²`. -/
def powPhi4 : List (ℤ × ℤ × ℤ) :=
  [(1000000000000, 0, 0), (976309006465, -3270170401, 7), (953168582090, -6385393630, 15),
   (930566190049, -9351140995, 22), (908489572632, -12172713185, 29),
   (886926745194, -14855245226, 36), (865865990224, -17403711297, 43),
   (845295851546, -19822929418, 49), (825205128635, -22117565999, 55),
   (805582871058, -24292140272, 61), (786418373030, -26351028594, 67),
   (767701168085, -28298468632, 72), (749421023861, -30138563431, 78),
   (731567936992, -31875285370, 83), (714132128112, -33512480004, 88),
   (697104036962, -35053869805, 93), (680474317602, -36503057790, 98),
   (664233833724, -37863531056, 102), (648373654065, -39138664209, 106),
   (632885047917, -40331722701, 110), (617759480733, -41445866070, 114),
   (602988609824, -42484151094, 118), (588564280154, -43449534849, 121),
   (574478520215, -44344877688, 124), (560723538000, -45172946130, 127),
   (547291717055, -45936415672, 130), (534175612618, -46637873519, 133),
   (521367947839, -47279821236, 136), (508861610085, -47864677328, 139),
   (496649647319, -48394779742, 142), (484725264559, -48872388304, 144),
   (473081820412, -49299687081, 147), (461712823686, -49678786679, 149),
   (450611930067, -50011726475, 151), (439772938877, -50300476782, 153),
   (429189789895, -50546940960, 155), (418856560247, -50752957456, 157),
   (408767461367, -50920301795, 159), (398916836019, -51050688507, 161),
   (389299155385, -51145773005, 163), (379909016219, -51207153402, 165),
   (370741138054, -51236372282, 166), (361790360481, -51234918414, 167),
   (353051640476, -51204228421, 168), (344520049792, -51145688401, 169),
   (336190772403, -51060635497, 170), (328059102009, -50950359425, 171),
   (320120439587, -50816103954, 172), (312370291003, -50659068350, 173),
   (304804264672, -50480408769, 174), (297418069270, -50281239616, 175),
   (290207511492, -50062634860, 175), (283168493867, -49825629315, 176),
   (276297012611, -49571219880, 176), (269589155535, -49300366743, 177),
   (263041099994, -49013994550, 177), (256649110880, -48712993541, 178),
   (250409538664, -48398220652, 178), (244318817474, -48070500581, 178),
   (238373463221, -47730626828, 178), (232570071762, -47379362700, 178),
   (226905317106, -47017442289, 178), (221375949657, -46645571420, 178),
   (215978794498, -46264428567, 178), (210710749709, -45874665750, 178),
   (205568784726, -45476909397, 178), (200549938733, -45071761186, 178),
   (195651319092, -44659798857, 178), (190870099804, -44241577004, 178),
   (186203520008, -43817627840, 177), (181648882510, -43388461942, 177),
   (177203552345, -42954568970, 177), (172864955372, -42516418366, 176),
   (168630576899, -42074460034, 175), (164497960338, -41629124995, 175),
   (160464705891, -41180826025, 175), (156528469263, -40729958273, 175),
   (152686960406, -40276899862, 174), (148937942288, -39822012466, 174),
   (145279229694, -39365641877, 174), (141708688046, -38908118547, 174)]

/-- The discs of `φ^j`. -/
def P (j : ℕ) : Ball := ofInts (powPhi.getD j 0)

/-- The discs of `φ₄^j`. -/
def Q (j : ℕ) : Ball := ofInts (powPhi4.getD j 0)

/-- The disc of `τ ψ(2)` computed from `e^{0.6 i}`. -/
def tp1Arg : Ball := ((⟨-8 / 25, 0, 0⟩ : Ball).add ((u0b.sub one).sub ⟨0, 3 / 5, 0⟩)).smul (1 / 80)

/-- The disc of `τ ψ(4)` computed from `e^{1.2 i}`. -/
def tp4Arg : Ball := ((⟨-32 / 25, 0, 0⟩ : Ball).add ((u2b.sub one).sub ⟨0, 6 / 5, 0⟩)).smul (1 / 80)

/-- The lower end of the interval of `R = 16/25 + |e^{0.6 i} − 1|²`. -/
def Rlo : ℚ := 16 / 25 + (u0b.sub one).nsqLo

/-- The upper end of the interval of `R`. -/
def Rhi : ℚ := 16 / 25 + (u0b.sub one).nsqHi

/-- The disc of `S = −16/25 + (e^{0.6 i} − 1)²`. -/
def Sball : Ball := (⟨-16 / 25, 0, 0⟩ : Ball).add ((u0b.sub one).mul (u0b.sub one))

/-- The disc of the complex factor of the term `i`. -/
def prodB (i : ℕ) : Ball := (((P (80 - i)).mul (P (80 - i))).mul (chi0b.mul (Q i))).mul E2Sb

/-- The lower bound of the term `i`. -/
def termLo (i : ℕ) : ℚ :=
  9 / 200 * ((P (80 - i)).nsqLo * (E2Rb.re - E2Rb.r) - ((prodB i).re + (prodB i).r))

/-- The upper bound of the term `i`. -/
def termHi (i : ℕ) : ℚ :=
  9 / 200 * ((P (80 - i)).nsqHi * (E2Rb.re + E2Rb.r) - ((prodB i).re - (prodB i).r))

/-- The certificate inclusions of the base discs and the chains, and the final sums. -/
theorem check_u0 : (Ball.expBall ⟨0, 3 / 5, 0⟩ 16).Le u0b = true := by decide +kernel
theorem check_u2 : (u0b.mul u0b).Le u2b = true := by decide +kernel
theorem check_tp1 : tp1Arg.Le tp1b = true ∧ tp1b.ExpOk = true := by decide +kernel
theorem check_phi : (tp1b.expBall 10).Le phib = true := by decide +kernel
theorem check_tp4 : tp4Arg.Le tp4b = true ∧ tp4b.ExpOk = true := by decide +kernel
theorem check_phi4 : (tp4b.expBall 10).Le phi4b = true := by decide +kernel
theorem check_w : (Ball.expBall ⟨-1 / 2, 3 / 10, 0⟩ 22).Le w1b = true
    ∧ (w1b.mul w1b).Le w2b = true ∧ (w2b.mul w2b).Le chi0b = true := by decide +kernel
theorem check_R : ((⟨(Rlo + Rhi) / 2, 0, (Rhi - Rlo) / 2⟩ : Ball).smul (1 / 80)).Le tRb = true
    ∧ tRb.ExpOk = true ∧ (((tRb.expBall 10).sub one).sub tRb).Le E2Rb = true := by decide +kernel
theorem check_S : (Sball.smul (1 / 80)).Le tSb = true ∧ tSb.ExpOk = true
    ∧ (((tSb.expBall 10).sub one).sub tSb).Le E2Sb = true := by decide +kernel
theorem check_P : one.Le (P 0) = true ∧ ∀ j < 80, ((P j).mul phib).Le (P (j + 1)) = true := by
  decide +kernel
theorem check_Q : one.Le (Q 0) = true ∧ ∀ j < 80, ((Q j).mul phi4b).Le (Q (j + 1)) = true := by
  decide +kernel
theorem check_sum : 0 ≤ E2Rb.re - E2Rb.r ∧ 165 / 1000000 < ∑ i ∈ range 80, termLo i
    ∧ ∑ i ∈ range 80, termHi i < 175 / 1000000 := by decide +kernel

/-! ### The energy -/

/-- `e^{0.6 i}`. -/
noncomputable def eu : ℂ := cexp (I * ((3 / 5 : ℝ) : ℂ))

/-- The one-step factor `φ = exp(τ ψ(2))`, `τ = 1/80`, `ψ(2) = −8/25 + e^{0.6 i} − 1 − 0.6 i`. -/
noncomputable def phiC : ℂ :=
  cexp (((1 / 80 : ℝ) : ℂ) * (((-(8 / 25) : ℝ) : ℂ) + (eu - 1 - I * ((3 / 5 : ℝ) : ℂ))))

/-- The one-step factor `φ₄ = exp(τ ψ(4))`, `ψ(4) = −32/25 + e^{1.2 i} − 1 − 1.2 i`. -/
noncomputable def phi4C : ℂ :=
  cexp (((1 / 80 : ℝ) : ℂ) * (((-(32 / 25) : ℝ) : ℂ)
    + (cexp (I * ((6 / 5 : ℝ) : ℂ)) - 1 - I * ((6 / 5 : ℝ) : ℂ))))

/-- The initial character `χ₀ = e^{1.2 i − 2}`. -/
noncomputable def chi0C : ℂ := cexp (6 / 5 * I - 2)

/-- `R = 16/25 + |e^{0.6 i} − 1|²`. -/
noncomputable def tailR : ℝ := 16 / 25 + ‖eu - 1‖ ^ 2

/-- `S = −16/25 + (e^{0.6 i} − 1)²`. -/
noncomputable def tailS : ℂ := ((-(16 / 25) : ℝ) : ℂ) + (eu - 1) ^ 2

/-- `E₂(τ R) = e^{τR} − 1 − τR`. -/
noncomputable def E2R : ℝ := Real.exp (1 / 80 * tailR) - 1 - 1 / 80 * tailR

/-- `E₂(τ S) = e^{τS} − 1 − τS`. -/
noncomputable def E2S : ℂ :=
  cexp (((1 / 80 : ℝ) : ℂ) * tailS) - 1 - ((1 / 80 : ℝ) : ℂ) * tailS

/-- The sum `∑_{i<80} (ε²/2) (|φ^{80−i}|² E₂(τR) − ℜ(φ^{2(80−i)} χ₀ φ₄^i E₂(τS)))`,
`ε = 3/10`. -/
noncomputable def mass : ℝ :=
  ∑ i : Fin 80, 9 / 200 * (‖phiC ^ (80 - (i : ℕ))‖ ^ 2 * E2R
    - ((phiC ^ (80 - (i : ℕ))) ^ 2 * (chi0C * phi4C ^ (i : ℕ)) * E2S).re)

/-- `i q` lies in the disc of centre `i q` and radius `0`. -/
theorem mem_I_mul (q : ℚ) : (⟨0, q, 0⟩ : Ball).Mem (I * ((q : ℝ) : ℂ)) :=
  mem_exact (by simp) (by simp) le_rfl

/-- `q` lies in the disc of centre `q` and radius `0`. -/
theorem mem_ofReal' (q : ℚ) : (⟨q, 0, 0⟩ : Ball).Mem ((q : ℝ) : ℂ) :=
  mem_exact (by simp) (by simp) le_rfl

/-- `e^{0.6 i}` lies in `u0b`. -/
theorem mem_eu : u0b.Mem eu := by
  have h0 : (⟨0, 3 / 5, 0⟩ : Ball).Mem (I * ((3 / 5 : ℝ) : ℂ)) :=
    (mem_I_mul (3 / 5)).congr (by push_cast; ring)
  exact (mem_expBall' h0 (by decide +kernel) (by norm_num)).mono check_u0

/-- `e^{1.2 i}` lies in `u2b`. -/
theorem mem_eu2 : u2b.Mem (cexp (I * ((6 / 5 : ℝ) : ℂ))) := by
  refine ((mem_mul mem_eu mem_eu).mono check_u2).congr ?_
  rw [eu, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `φ` lies in `phib`. -/
theorem mem_phiC : phib.Mem phiC := by
  have h := mem_smul (1 / 80) (mem_add (mem_ofReal' (-8 / 25))
    (mem_sub (mem_sub mem_eu mem_one) (mem_I_mul (3 / 5))))
  have h' : tp1b.Mem (((1 / 80 : ℝ) : ℂ) * (((-(8 / 25) : ℝ) : ℂ)
      + (eu - 1 - I * ((3 / 5 : ℝ) : ℂ)))) :=
    (h.mono check_tp1.1).congr (by push_cast; ring)
  exact (mem_expBall' h' check_tp1.2 (by norm_num)).mono check_phi

/-- `φ₄` lies in `phi4b`. -/
theorem mem_phi4C : phi4b.Mem phi4C := by
  have h := mem_smul (1 / 80) (mem_add (mem_ofReal' (-32 / 25))
    (mem_sub (mem_sub mem_eu2 mem_one) (mem_I_mul (6 / 5))))
  have h' : tp4b.Mem (((1 / 80 : ℝ) : ℂ) * (((-(32 / 25) : ℝ) : ℂ)
      + (cexp (I * ((6 / 5 : ℝ) : ℂ)) - 1 - I * ((6 / 5 : ℝ) : ℂ)))) :=
    (h.mono check_tp4.1).congr (by push_cast; ring)
  exact (mem_expBall' h' check_tp4.2 (by norm_num)).mono check_phi4

/-- `χ₀ = e^{1.2 i − 2} = (e^{−1/2 + 0.3 i})⁴` lies in `chi0b`. -/
theorem mem_chi0C : chi0b.Mem chi0C := by
  have hw : (⟨-1 / 2, 3 / 10, 0⟩ : Ball).Mem (((-1 / 2 : ℝ) : ℂ) + I * ((3 / 10 : ℝ) : ℂ)) :=
    mem_exact (by simp) (by simp) le_rfl
  have h1 := (mem_expBall hw (by norm_num [Ball.n1]) (by norm_num) (by norm_num : 0 < 22)).mono
    check_w.1
  have h2 := (mem_mul h1 h1).mono check_w.2.1
  refine ((mem_mul h2 h2).mono check_w.2.2).congr ?_
  simp only [chi0C, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `E₂(τR)` lies in `E2Rb`. -/
theorem mem_E2R : E2Rb.Mem (E2R : ℂ) := by
  have hn := nsq_mem (mem_sub mem_eu mem_one)
  have hR : (⟨(Rlo + Rhi) / 2, 0, (Rhi - Rlo) / 2⟩ : Ball).Mem (tailR : ℂ) :=
    mem_ofReal (by simp only [Rlo, tailR]; push_cast; linarith [hn.1])
      (by simp only [Rhi, tailR]; push_cast; linarith [hn.2])
  have htR : tRb.Mem (((1 / 80 * tailR : ℝ)) : ℂ) :=
    ((mem_smul (1 / 80) hR).mono check_R.1).congr (by push_cast; ring)
  refine ((mem_sub (mem_sub (mem_expBall' htR check_R.2.1 (by norm_num)) mem_one) htR).mono
    check_R.2.2).congr ?_
  rw [E2R]
  push_cast
  ring

/-- `E₂(τS)` lies in `E2Sb`. -/
theorem mem_E2S : E2Sb.Mem E2S := by
  have hu := mem_sub mem_eu mem_one
  have hS : Sball.Mem tailS :=
    (mem_add (mem_ofReal' (-16 / 25)) (mem_mul hu hu)).congr (by rw [tailS]; push_cast; ring)
  have htS : tSb.Mem (((1 / 80 : ℝ) : ℂ) * tailS) :=
    ((mem_smul (1 / 80) hS).mono check_S.1).congr (by push_cast; ring)
  exact ((mem_sub (mem_sub (mem_expBall' htS check_S.2.1 (by norm_num)) mem_one) htS).mono
    check_S.2.2).congr rfl

/-- **The energy at the printed data lies in `(1.65, 1.75) · 10⁻⁴`.** -/
theorem mass_bounds : 165 / 1000000 < mass ∧ mass < 175 / 1000000 := by
  obtain ⟨hE0, hlo, hhi⟩ := check_sum
  have hP := mem_pow_chain mem_phiC check_P.1 check_P.2
  have hQ := mem_pow_chain mem_phi4C check_Q.1 check_Q.2
  have hE := re_mem mem_E2R
  simp only [Complex.ofReal_re] at hE
  have hE0' : (0 : ℝ) ≤ E2Rb.re - E2Rb.r := by exact_mod_cast hE0
  have hterm : ∀ i : Fin 80,
      (termLo i : ℝ) ≤ 9 / 200 * (‖phiC ^ (80 - (i : ℕ))‖ ^ 2 * E2R
        - ((phiC ^ (80 - (i : ℕ))) ^ 2 * (chi0C * phi4C ^ (i : ℕ)) * E2S).re)
      ∧ 9 / 200 * (‖phiC ^ (80 - (i : ℕ))‖ ^ 2 * E2R
        - ((phiC ^ (80 - (i : ℕ))) ^ 2 * (chi0C * phi4C ^ (i : ℕ)) * E2S).re) ≤ termHi i := by
    intro i
    have hw := hP (80 - i) (by omega)
    have hn := nsq_mem hw
    have hpr : (prodB i).Mem ((phiC ^ (80 - (i : ℕ))) ^ 2 * (chi0C * phi4C ^ (i : ℕ)) * E2S) :=
      (mem_mul (mem_mul (mem_mul hw hw) (mem_mul mem_chi0C (hQ i i.isLt.le))) mem_E2S).congr
        (by rw [pow_two])
    have hre := re_mem hpr
    have hlo0 : (0 : ℝ) ≤ (P (80 - i)).nsqLo := by
      simp only [Ball.nsqLo]; push_cast; positivity
    have hsq0 : (0 : ℝ) ≤ ‖phiC ^ (80 - (i : ℕ))‖ ^ 2 := sq_nonneg _
    simp only [termLo, termHi]
    push_cast
    constructor
    · nlinarith [mul_le_mul hn.1 hE.1 hE0' hsq0]
    · nlinarith [mul_le_mul hn.2 hE.2 (hE0'.trans hE.1) (hsq0.trans hn.2)]
  have hsl : ((∑ i ∈ range 80, termLo i : ℚ) : ℝ) ≤ mass := by
    rw [mass, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => (hterm i).1
  have hsh : mass ≤ ((∑ i ∈ range 80, termHi i : ℚ) : ℝ) := by
    rw [mass, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => (hterm i).2
  have hlo' := (Rat.cast_lt (K := ℝ)).mpr hlo
  have hhi' := (Rat.cast_lt (K := ℝ)).mpr hhi
  push_cast at hlo' hhi' hsl hsh
  constructor <;> linarith

end APosteriori.SineMassNumerics
