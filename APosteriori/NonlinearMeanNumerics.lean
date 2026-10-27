/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The mean/offset system of the nonlinear-mean benchmark on the grid `N = 40`

§6.2.2 of the a-posteriori paper. At `T = 1`, `N = 40` (`τ = 1/40`), `λ = 1` and `Aᵢ = 1`, the
exact discrete reference of the benchmark with nonlinear mean dependence has state means `mᵢ` and
offsets `Cᵢ` with

`m₀ = 0.75`, `m_{i+1} = mᵢ + τ (0.2 mᵢ − (mᵢ + Cᵢ))`,
`Cᵢ = (0.4 mᵢ τ + τ tanh(mᵢ / 0.5) + C_{i+1}) / (1 + τ)`, `C_N = 0.2 m_N`,

equivalently `m_{i+1} = (49/50) mᵢ − Cᵢ / 40` and
`C_{i+1} = (41/40) Cᵢ − mᵢ / 100 − tanh(2 mᵢ) / 40` (`IsShooting`) with `C₄₀ = m₄₀ / 5`. Given the
shooting value `C₀`, both recursions run forward; a lower bound on `mᵢ` together with an upper
bound on `Cᵢ` propagates through one step (`tanh` is increasing), and so does the reverse pair.
Four chains of rational enclosures, from the shooting values `0.538321` and `0.538322` in both
directions, satisfy the one-step inequalities, inequalities between rationals decided by
evaluation (`stepLo`, `stepHi`), with `tanh(2x) = (e^{4x} − 1) / (e^{4x} + 1)` and `e^x` bounded
by its Taylor polynomial of degree `11` (`tanhLo`, `tanhHi`). They show that every solution has
`0.538321 < C₀ < 0.538322`, that the mean falls, that `|m₄₀ − 0.174| < 5 · 10⁻⁴` and that
`tanh(mₖ / 0.5) > 0.3` at every node; the intermediate value theorem gives a solution.

## Main definitions

* `APosteriori.NonlinearMeanNumerics.IsShooting` — the forward form of the mean/offset system.
* `APosteriori.NonlinearMeanNumerics.stepLo`, `APosteriori.NonlinearMeanNumerics.stepHi` — one
  step of an enclosure, as inequalities between rationals.

## Main statements

* `APosteriori.NonlinearMeanNumerics.numerics` — the properties of every solution.
* `APosteriori.NonlinearMeanNumerics.exists_solution` — a solution exists.
-/

namespace APosteriori.NonlinearMeanNumerics

open Finset

/-! ### Rational bounds on `tanh` -/

/-- The Taylor polynomial `∑_{i<n} xⁱ / i!` of `exp` over `ℚ`. -/
def expLow (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => expLow x n + x ^ n / (n.factorial : ℚ)

/-- A lower bound for `tanh(2x)`, `x ≥ 0`: `(E − 1) / (E + 1)` with `E = (∑_{i<12} xⁱ / i!)⁴`. -/
def tanhLo (x : ℚ) : ℚ :=
  (expLow x 12 ^ 4 - 1) / (expLow x 12 ^ 4 + 1)

/-- An upper bound for `tanh(2x)`, `0 ≤ x ≤ 1`: `(E − 1) / (E + 1)` with
`E = (∑_{i<12} xⁱ / i! + 13 x¹² / (12! · 12))⁴`. -/
def tanhHi (x : ℚ) : ℚ :=
  ((expLow x 12 + x ^ 12 * 13 / ((Nat.factorial 12 : ℚ) * 12)) ^ 4 - 1)
    / ((expLow x 12 + x ^ 12 * 13 / ((Nat.factorial 12 : ℚ) * 12)) ^ 4 + 1)

theorem cast_expLow (x : ℚ) (n : ℕ) :
    ((expLow x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ i / i.factorial := by
  induction n with
  | zero => simp [expLow]
  | succ n ih => rw [expLow, sum_range_succ, ← ih]; push_cast; ring

/-- `tanh(2y) = (e^{4y} − 1) / (e^{4y} + 1)`. -/
theorem tanh_two_mul (y : ℝ) :
    Real.tanh (2 * y) = (Real.exp y ^ 4 - 1) / (Real.exp y ^ 4 + 1) := by
  have hu := Real.exp_pos y
  have h2 : Real.exp (2 * y) = Real.exp y ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [Real.tanh_eq, Real.exp_neg, h2]
  field_simp

theorem div_le_div_of_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    (p - 1) / (p + 1) ≤ (q - 1) / (q + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem tanhLo_le {x : ℚ} {m : ℝ} (hx : 0 ≤ x) (hxm : (x : ℝ) ≤ m) :
    ((tanhLo x : ℚ) : ℝ) ≤ Real.tanh (2 * m) := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h0 : (0 : ℝ) ≤ ∑ i ∈ range 12, (x : ℝ) ^ i / i.factorial :=
    sum_nonneg fun i _ => by positivity
  have h1 := (Real.sum_le_exp_of_nonneg hx' 12).trans (Real.exp_le_exp.mpr hxm)
  rw [tanh_two_mul, tanhLo]
  push_cast
  rw [cast_expLow]
  exact div_le_div_of_le (by positivity) (pow_le_pow_left₀ h0 h1 4)

theorem le_tanhHi {x : ℚ} {m : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hxm : m ≤ (x : ℝ)) :
    Real.tanh (2 * m) ≤ ((tanhHi x : ℚ) : ℝ) := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1' : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
  have h1 := (Real.exp_le_exp.mpr hxm).trans (Real.exp_bound' hx' hx1' (n := 12) (by norm_num))
  rw [tanh_two_mul, tanhHi]
  push_cast
  rw [cast_expLow]
  refine div_le_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos m).le ?_ 4)
  convert h1 using 2
  push_cast
  ring

/-! ### The enclosures -/

/-- The mean/offset system in forward form, over the `40` steps:
`m_{i+1} = (49/50) mᵢ − Cᵢ / 40`, `C_{i+1} = (41/40) Cᵢ − mᵢ / 100 − tanh(2 mᵢ) / 40`. -/
def IsShooting (m C : ℕ → ℝ) : Prop :=
  ∀ i < 40, m (i + 1) = 49 / 50 * m i - C i / 40
    ∧ C (i + 1) = 41 / 40 * C i - m i / 100 - Real.tanh (2 * m i) / 40

/-- One step of an enclosure by a lower bound `a.1` of the state and an upper bound `a.2` of the
offset. -/
def stepLo (a b : ℚ × ℚ) : Bool :=
  decide (0 ≤ a.1) && decide (b.1 ≤ 49 / 50 * a.1 - a.2 / 40)
    && decide (41 / 40 * a.2 - a.1 / 100 - tanhLo a.1 / 40 ≤ b.2)

/-- One step of an enclosure by an upper bound `a.1` of the state and a lower bound `a.2` of the
offset. -/
def stepHi (a b : ℚ × ℚ) : Bool :=
  decide (0 ≤ a.1) && decide (a.1 ≤ 1) && decide (49 / 50 * a.1 - a.2 / 40 ≤ b.1)
    && decide (b.2 ≤ 41 / 40 * a.2 - a.1 / 100 - tanhHi a.1 / 40)

/-- The node `j` of a chain of enclosures given by integers in units of `10⁻¹²`. -/
def box (c : List (ℤ × ℤ)) (j : ℕ) : ℚ × ℚ :=
  (((c.getD j 0).1 : ℚ) / 10 ^ 12, ((c.getD j 0).2 : ℚ) / 10 ^ 12)

variable {m C : ℕ → ℝ}

theorem stepLo_sound (hs : IsShooting m C) {i : ℕ} (hi : i < 40) {a b : ℚ × ℚ}
    (hab : stepLo a b = true) (h : (a.1 : ℝ) ≤ m i ∧ C i ≤ a.2) :
    (b.1 : ℝ) ≤ m (i + 1) ∧ C (i + 1) ≤ b.2 := by
  simp only [stepLo, Bool.and_eq_true, decide_eq_true_eq] at hab
  obtain ⟨⟨h0, h1⟩, h2⟩ := hab
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  have ht := tanhLo_le h0 h.1
  obtain ⟨hm, hC⟩ := hs i hi
  constructor <;> linarith [h.1, h.2]

theorem stepHi_sound (hs : IsShooting m C) {i : ℕ} (hi : i < 40) {a b : ℚ × ℚ}
    (hab : stepHi a b = true) (h : m i ≤ (a.1 : ℝ) ∧ (a.2 : ℝ) ≤ C i) :
    m (i + 1) ≤ (b.1 : ℝ) ∧ (b.2 : ℝ) ≤ C (i + 1) := by
  simp only [stepHi, Bool.and_eq_true, decide_eq_true_eq] at hab
  obtain ⟨⟨⟨h0, h01⟩, h1⟩, h2⟩ := hab
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  have ht := le_tanhHi h0 h01 h.1
  obtain ⟨hm, hC⟩ := hs i hi
  constructor <;> linarith [h.1, h.2]

theorem chainLo_sound (hs : IsShooting m C) {c : List (ℤ × ℤ)}
    (hc : ∀ j < 40, stepLo (box c j) (box c (j + 1)) = true)
    (h0 : ((box c 0).1 : ℝ) ≤ m 0 ∧ C 0 ≤ (box c 0).2) :
    ∀ j ≤ 40, ((box c j).1 : ℝ) ≤ m j ∧ C j ≤ (box c j).2 := by
  intro j hj
  induction j with
  | zero => exact h0
  | succ j ih => exact stepLo_sound hs (by omega) (hc j (by omega)) (ih (by omega))

theorem chainHi_sound (hs : IsShooting m C) {c : List (ℤ × ℤ)}
    (hc : ∀ j < 40, stepHi (box c j) (box c (j + 1)) = true)
    (h0 : m 0 ≤ ((box c 0).1 : ℝ) ∧ ((box c 0).2 : ℝ) ≤ C 0) :
    ∀ j ≤ 40, m j ≤ ((box c j).1 : ℝ) ∧ ((box c j).2 : ℝ) ≤ C j := by
  intro j hj
  induction j with
  | zero => exact h0
  | succ j ih => exact stepHi_sound hs (by omega) (hc j (by omega)) (ih (by omega))

/-- The lower state, upper offset enclosure from the shooting value `0.538321`. -/
def chainA : List (ℤ × ℤ) :=
  [(750000000000, 538321000000), (721541975000, 521650318660), (694069877533, 505118236089),
   (667560524080, 488736469594), (641990901858, 472516891386), (617338161536, 456471349891),
   (593579614558, 440611491849), (570692734970, 424948589147), (548655165541, 409493374114),
   (527444727877, 394255886641), (507039436153, 379245336013), (487417514029, 364469979744),
   (468557414254, 349937021081), (450437840441, 335652526171), (433037770477, 321621361246),
   (416336481036, 307847149550), (400313572676, 294332247221), (384948995041, 281077736847),
   (370223071719, 268083437079), (356116524357, 255347926412), (342610495709, 242868579081),
   (329686571317, 230641610943), (317326799617, 218662133232), (305513710293, 206924212135),
   (294230330783, 195420932279), (283460200860, 184144462378), (273187385283, 173086121475),
   (263396484540, 162236444437), (254072643738, 151585245554), (245201559724, 141121679309),
   (236769486546, 130834297572), (228763239375, 120711102652), (221170197021, 110739595811),
   (213978303185, 100906820961), (207176066597, 91199403414), (200752560179, 81603583630),
   (194697419384, 72105246005), (189000839846, 62689942805), (183653574478, 53342913396),
   (178646930153, 44049098956), (173972764076, 34793152893)]

/-- The upper state, lower offset enclosure from the shooting value `0.538322`. -/
def chainB : List (ℤ × ℤ) :=
  [(750000000000, 538322000000), (721541950000, 521651343658), (694069827409, 505119287211),
   (667560448681, 488737548047), (641990801007, 472517998466), (617338035026, 456472486990),
   (593579462151, 440612660460), (570692556397, 424949790871), (548654960498, 409494610665),
   (527444496022, 394257159854), (507039177106, 379246647847), (487417227368, 364471332288),
   (468557099514, 349938416557), (450437497110, 335653966942), (433037397995, 321622849816),
   (416336078790, 307848688573), (400313140000, 294333839502), (384948531213, 281079385345),
   (370222575956, 268085144914), (356115995815, 255349696868), (342609933477, 242870415610),
   (329685974418, 230643517170), (317326167001, 218664112959), (305513040838, 206926269347),
   (294229623288, 195423071151), (283459454044, 184146687279), (273186597782, 173088436976),
   (263395654902, 162238855317), (254071770422, 151587756809), (245200641094, 141124296160),
   (236768520869, 130837025471), (228762224815, 120713947296), (221169131637, 110742563148),
   (213977184926, 100909917204), (207174893298, 91202635050), (200751329556, 81606957432),
   (194696129030, 72108769045), (188999487224, 62693622469), (183652156918, 53346757395),
   (178645444845, 44053115344), (173971208065, 34797350079)]

/-- The lower state, upper offset enclosure from the shooting value `0.538322`. -/
def chainC : List (ℤ × ℤ) :=
  [(750000000000, 538322000000), (721541950000, 521651343660), (694069827408, 505119287214),
   (667560448679, 488737548051), (641990801004, 472517998471), (617338035022, 456472486996),
   (593579462146, 440612660468), (570692556391, 424949790881), (548654960491, 409494610677),
   (527444496014, 394257159867), (507039177097, 379246647861), (487417227358, 364471332303),
   (468557099503, 349938416574), (450437497098, 335653966961), (433037397982, 321622849837),
   (416336078776, 307848688596), (400313139985, 294333839527), (384948531197, 281079385373),
   (370222575938, 268085144944), (356115995795, 255349696900), (342609933456, 242870415644),
   (329685974395, 230643517206), (317326166976, 218664112998), (305513040811, 206926269389),
   (294229623260, 195423071197), (283459454014, 184146687329), (273186597750, 173088437030),
   (263395654869, 162238855375), (254071770387, 151587756871), (245200641057, 141124296226),
   (236768520830, 130837025542), (228762224774, 120713947371), (221169131594, 110742563228),
   (213977184881, 100909917289), (207174893251, 91202635140), (200751329507, 81606957527),
   (194696128978, 72108769146), (188999487169, 62693622576), (183652156861, 53346757509),
   (178645444786, 44053115465), (173971208003, 34797350208)]

/-- The upper state, lower offset enclosure from the shooting value `0.538321`. -/
def chainD : List (ℤ × ℤ) :=
  [(750000000000, 538321000000), (721541975000, 521650318658), (694069877534, 505118236086),
   (667560524082, 488736469589), (641990901861, 472516891380), (617338161540, 456471349884),
   (593579614563, 440611491841), (570692734976, 424948589138), (548655165549, 409493374103),
   (527444727886, 394255886628), (507039436163, 379245335999), (487417514040, 364469979729),
   (468557414266, 349937021064), (450437840455, 335652526153), (433037770493, 321621361226),
   (416336481053, 307847149528), (400313572694, 294332247197), (384948995061, 281077736821),
   (370223071740, 268083437051), (356116524379, 255347926382), (342610495732, 242868579049),
   (329686571342, 230641610909), (317326799643, 218662133195), (305513710321, 206924212095),
   (294230330813, 195420932236), (283460200891, 184144462332), (273187385315, 173086121425),
   (263396484574, 162236444383), (254072643773, 151585245496), (245201559761, 141121679247),
   (236769486585, 130834297505), (228763239416, 120711102581), (221170197064, 110739595735),
   (213978303230, 100906820880), (207176066644, 91199403328), (200752560228, 81603583538),
   (194697419435, 72105245907), (189000839899, 62689942701), (183653574534, 53342913285),
   (178646930212, 44049098838), (173972764137, 34793152767)]

/-! ### The certificates -/

/-- The enclosures of the lower state bound and upper offset bound from the shooting value
`0.538321` satisfy the one-step inequalities. -/
theorem chainA_check : ∀ j < 40, stepLo (box chainA j) (box chainA (j + 1)) = true := by
  decide +kernel

/-- The enclosures of the upper state bound and lower offset bound from the shooting value
`0.538322` satisfy the one-step inequalities. -/
theorem chainB_check : ∀ j < 40, stepHi (box chainB j) (box chainB (j + 1)) = true := by
  decide +kernel

/-- The enclosures of the lower state bound and upper offset bound from the shooting value
`0.538322` satisfy the one-step inequalities. -/
theorem chainC_check : ∀ j < 40, stepLo (box chainC j) (box chainC (j + 1)) = true := by
  decide +kernel

/-- The enclosures of the upper state bound and lower offset bound from the shooting value
`0.538321` satisfy the one-step inequalities. -/
theorem chainD_check : ∀ j < 40, stepHi (box chainD j) (box chainD (j + 1)) = true := by
  decide +kernel

/-- The starting nodes of the four chains, at the state `3/4` and the shooting values
`0.538321 ≤ 0.538322`, and the inequalities at their last nodes: chain A ends with
`C < m / 5`, chain B with `C > m / 5`, chain C keeps `m ≥ 0.17` and ends above `0.1735`, chain D
ends below `0.1745`; and `tanhLo(0.17) > 0.3`. -/
theorem chains_ends :
    (box chainA 0).1 = 3 / 4 ∧ (box chainB 0).1 = 3 / 4 ∧ (box chainC 0).1 = 3 / 4
      ∧ (box chainD 0).1 = 3 / 4 ∧ (box chainC 0).2 = (box chainB 0).2
      ∧ (box chainD 0).2 = (box chainA 0).2 ∧ (box chainA 0).2 ≤ (box chainB 0).2
      ∧ (box chainA 40).2 < (box chainA 40).1 / 5 ∧ (box chainB 40).1 / 5 < (box chainB 40).2
      ∧ (∀ j ≤ 40, 17 / 100 ≤ (box chainC j).1) ∧ 1735 / 10000 < (box chainC 40).1
      ∧ (box chainD 40).1 < 1745 / 10000 ∧ 3 / 10 < tanhLo (17 / 100) := by
  decide +kernel

/-! ### The solutions -/

/-- **The numbers of the nonlinear-mean benchmark**: every solution of the mean/offset system with
`m₀ = 3/4` and `C₄₀ = m₄₀ / 5` has a strictly falling mean, `|m₄₀ − 0.174| < 5 · 10⁻⁴`, and
`tanh(2 mₖ) > 0.3` at every node. -/
theorem numerics (hm0 : m 0 = 3 / 4) (hs : IsShooting m C) (hT : C 40 = m 40 / 5) :
    (∀ i < 40, m (i + 1) < m i) ∧ |m 40 - 174 / 1000| < 5 / 10000
      ∧ ∀ k ≤ 40, 3 / 10 < Real.tanh (2 * m k) := by
  obtain ⟨sA, sB, sC, sD, eCB, eDA, -, fA, fB, fC, fC40, fD, ft⟩ := chains_ends
  have qA : ((box chainA 0).1 : ℝ) = 3 / 4 := by rw [sA]; norm_num
  have qB : ((box chainB 0).1 : ℝ) = 3 / 4 := by rw [sB]; norm_num
  have qC : ((box chainC 0).1 : ℝ) = 3 / 4 := by rw [sC]; norm_num
  have qD : ((box chainD 0).1 : ℝ) = 3 / 4 := by rw [sD]; norm_num
  have rA := (Rat.cast_lt (K := ℝ)).mpr fA
  have rB := (Rat.cast_lt (K := ℝ)).mpr fB
  have rC := (Rat.cast_lt (K := ℝ)).mpr fC40
  have rD := (Rat.cast_lt (K := ℝ)).mpr fD
  have rt := (Rat.cast_lt (K := ℝ)).mpr ft
  push_cast at rA rB rC rD rt
  have hlo : ((box chainA 0).2 : ℝ) < C 0 := by
    by_contra h
    have := chainLo_sound hs chainA_check ⟨by rw [qA, hm0], not_lt.mp h⟩ 40 le_rfl
    linarith [this.1, this.2]
  have hhi : C 0 < ((box chainB 0).2 : ℝ) := by
    by_contra h
    have := chainHi_sound hs chainB_check ⟨by rw [qB, hm0], not_lt.mp h⟩ 40 le_rfl
    linarith [this.1, this.2]
  have hC := chainLo_sound hs chainC_check ⟨by rw [qC, hm0], by rw [eCB]; exact hhi.le⟩
  have hD := chainHi_sound hs chainD_check ⟨by rw [qD, hm0], by rw [eDA]; exact hlo.le⟩
  have hlow' : ∀ k ≤ 40, (((17 / 100 : ℚ)) : ℝ) ≤ m k := fun k hk =>
    le_trans ((Rat.cast_le (K := ℝ)).mpr (fC k hk)) (hC k hk).1
  have hlow : ∀ k ≤ 40, (17 / 100 : ℝ) ≤ m k := fun k hk => by
    have := hlow' k hk
    push_cast at this
    exact this
  have htanh : ∀ k ≤ 40, (3 / 10 : ℝ) < Real.tanh (2 * m k) := fun k hk =>
    lt_of_lt_of_le rt (tanhLo_le (by norm_num) (hlow' k hk))
  have hCpos : ∀ j ≤ 40, 0 < C (40 - j) := by
    intro j hj
    induction j with
    | zero => rw [hT]; linarith [hlow 40 le_rfl]
    | succ j ih =>
      obtain ⟨-, hCs⟩ := hs (40 - (j + 1)) (by omega)
      rw [show 40 - (j + 1) + 1 = 40 - j by omega] at hCs
      have := ih (by omega)
      linarith [hlow (40 - (j + 1)) (by omega), htanh (40 - (j + 1)) (by omega)]
  refine ⟨fun i hi => ?_, ?_, htanh⟩
  · have hCi := hCpos (40 - i) (by omega)
    rw [show 40 - (40 - i) = i by omega] at hCi
    linarith [(hs i hi).1, hlow i hi.le]
  · rw [abs_lt]
    constructor <;> linarith [(hC 40 le_rfl).1, (hD 40 le_rfl).1]

/-- The forward trajectory of the mean/offset system from `m₀ = 3/4` and the shooting value
`C₀ = c`. -/
noncomputable def shoot (c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (3 / 4, c)
  | n + 1 => (49 / 50 * (shoot c n).1 - (shoot c n).2 / 40,
      41 / 40 * (shoot c n).2 - (shoot c n).1 / 100 - Real.tanh (2 * (shoot c n).1) / 40)

theorem isShooting_shoot (c : ℝ) :
    IsShooting (fun n => (shoot c n).1) (fun n => (shoot c n).2) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

theorem continuous_shoot (n : ℕ) : Continuous fun c => shoot c n := by
  induction n with
  | zero => exact continuous_const.prodMk continuous_id
  | succ n ih =>
    have h1 := ih.fst
    have h2 := ih.snd
    exact ((h1.const_mul _).sub (h2.div_const _)).prodMk
      (((h2.const_mul _).sub (h1.div_const _)).sub
        ((continuous_tanh.comp (h1.const_mul 2)).div_const _))

/-- **The mean/offset system has a solution** with `m₀ = 3/4` and `C₄₀ = m₄₀ / 5`. -/
theorem exists_solution :
    ∃ m C : ℕ → ℝ, m 0 = 3 / 4 ∧ IsShooting m C ∧ C 40 = m 40 / 5 := by
  obtain ⟨sA, sB, -, -, -, -, hab, fA, fB, -⟩ := chains_ends
  set a : ℝ := ((box chainA 0).2 : ℝ)
  set b : ℝ := ((box chainB 0).2 : ℝ)
  have hab' : a ≤ b := (Rat.cast_le (K := ℝ)).mpr hab
  have rA := (Rat.cast_lt (K := ℝ)).mpr fA
  have rB := (Rat.cast_lt (K := ℝ)).mpr fB
  push_cast at rA rB
  have ha : ((box chainA 40).1 : ℝ) ≤ (shoot a 40).1 ∧ (shoot a 40).2 ≤ (box chainA 40).2 :=
    chainLo_sound (isShooting_shoot a) chainA_check
      ⟨by rw [show ((box chainA 0).1 : ℝ) = 3 / 4 by rw [sA]; norm_num]; exact le_rfl, le_rfl⟩
      40 le_rfl
  have hb : (shoot b 40).1 ≤ ((box chainB 40).1 : ℝ) ∧ ((box chainB 40).2 : ℝ) ≤ (shoot b 40).2 :=
    chainHi_sound (isShooting_shoot b) chainB_check
      ⟨by rw [show ((box chainB 0).1 : ℝ) = 3 / 4 by rw [sB]; norm_num]; exact le_rfl, le_rfl⟩
      40 le_rfl
  have hφ : Continuous fun c => (shoot c 40).2 - (shoot c 40).1 / 5 :=
    (continuous_shoot 40).snd.sub ((continuous_shoot 40).fst.div_const 5)
  have h0 : (0 : ℝ) ∈ Set.Icc ((shoot a 40).2 - (shoot a 40).1 / 5)
      ((shoot b 40).2 - (shoot b 40).1 / 5) :=
    ⟨by linarith [ha.1, ha.2], by linarith [hb.1, hb.2]⟩
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hab' hφ.continuousOn h0
  have hc' : (shoot c 40).2 - (shoot c 40).1 / 5 = 0 := hc
  exact ⟨fun n => (shoot c n).1, fun n => (shoot c n).2, rfl, isShooting_shoot c, by
    change (shoot c 40).2 = (shoot c 40).1 / 5
    linarith⟩

end APosteriori.NonlinearMeanNumerics
