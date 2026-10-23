/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CutoffCompletion

/-!
# Conditional moments of cell increments with node-measurable coefficients

Let `m ≤ mΩ` be the node σ-algebra of a cell, `W` a square-integrable increment and `S` a vector
of square-integrable cell increments with the conditional moments

`E[Sⱼ | m] = 0`,   `E[W Sⱼ | m] = 0`,   `E[Sⱼ Sₖ | m] = Kⱼₖ`

for a constant matrix `K`. For square-integrable `m`-measurable coefficient vectors `a`, `b` the
increments `∑ⱼ aⱼ Sⱼ` are then conditionally centred, conditionally orthogonal to `W` and have
the conditional cross moment `∑ⱼₖ aⱼ bₖ Kⱼₖ`. The moments hold in particular when `S` is a
function of a random element independent of `m` jointly with `W`: then `E[Sⱼ | m] = E Sⱼ`,
`E[Sⱼ Sₖ | m] = E[Sⱼ Sₖ]` and `E[W Sⱼ | m] = E[Sⱼ] E[W | m]`.

## Main statements

* `condExp_sum_of_condMoments` — the conditional moments of `∑ⱼ aⱼ Sⱼ`.
* `condMoments_of_indep` — the conditional moments of increments independent of the node
  σ-algebra jointly with `W`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The conditional moments for square-integrable node-measurable coefficients.** If the cell
increments `Sⱼ` satisfy `E[Sⱼ | m] = 0`, `E[W Sⱼ | m] = 0` and `E[Sⱼ Sₖ | m] = Kⱼₖ`, then for
square-integrable `m`-measurable coefficient vectors `a`, `b`:
`E[∑ⱼ aⱼ Sⱼ | m] = 0`, `E[W ∑ⱼ aⱼ Sⱼ | m] = 0` and
`E[(∑ⱼ aⱼ Sⱼ)(∑ₖ bₖ Sₖ) | m] = ∑ⱼₖ aⱼ bₖ Kⱼₖ`. -/
theorem condExp_sum_of_condMoments {J : ℕ} {S : Fin J → Ω → ℝ} {W : Ω → ℝ}
    {K : Matrix (Fin J) (Fin J) ℝ} (hS : ∀ j, MemLp (S j) 2 P) (hW : MemLp W 2 P)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (h0 : ∀ j, P[S j | m] =ᵐ[P] 0)
    (hWS : ∀ j, P[fun ω => W ω * S j ω | m] =ᵐ[P] 0)
    (hSS : ∀ j k, P[fun ω => S j ω * S k ω | m] =ᵐ[P] fun _ => K j k)
    {a b : Fin J → Ω → ℝ} (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hb : ∀ k, StronglyMeasurable[m] (b k)) (ha2 : ∀ j, MemLp (a j) 2 P)
    (hb2 : ∀ k, MemLp (b k) 2 P) :
    P[fun ω => ∑ j, a j ω * S j ω | m] =ᵐ[P] 0
      ∧ P[fun ω => W ω * ∑ j, a j ω * S j ω | m] =ᵐ[P] 0
      ∧ P[fun ω => (∑ j, a j ω * S j ω) * (∑ k, b k ω * S k ω) | m]
        =ᵐ[P] fun ω => ∑ j, ∑ k, a j ω * b k ω * K j k := by
  have haS : ∀ j, MemLp (fun ω => a j ω * S j ω) 2 P := fun j =>
    memLp_mul_of_condExp_mul_self hm (ha j) (ha2 j) (hS j) (hSS j j)
  have hbS : ∀ k, MemLp (fun ω => b k ω * S k ω) 2 P := fun k =>
    memLp_mul_of_condExp_mul_self hm (hb k) (hb2 k) (hS k) (hSS k k)
  have hpull : ∀ {c g : Ω → ℝ} {v : ℝ}, StronglyMeasurable[m] c →
      Integrable (fun ω => c ω * g ω) P → Integrable g P → P[g | m] =ᵐ[P] (fun _ => v) →
      P[fun ω => c ω * g ω | m] =ᵐ[P] fun ω => c ω * v := fun {c g v} hc hcg hg hv => by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hc hcg hg, hv] with ω h h'
    change P[c * g | m] ω = _
    rw [h, Pi.mul_apply, h']
  have hsum : ∀ {f : Fin J → Ω → ℝ}, (∀ j, Integrable (f j) P) →
      P[fun ω => ∑ j, f j ω | m] =ᵐ[P] fun ω => ∑ j, P[f j | m] ω := fun {f} hf => by
    have e : (fun ω => ∑ j, f j ω) = ∑ j, f j := by
      funext ω
      rw [Finset.sum_apply]
    filter_upwards [condExp_finsetSum (fun j _ => hf j) m] with ω h
    rw [e, h, Finset.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsum fun j => (haS j).integrable one_le_two,
      ae_all_iff.2 fun j => hpull (v := 0) (ha j) ((haS j).integrable one_le_two)
        ((hS j).integrable one_le_two) (h0 j)]
      with ω h h'
    rw [h]
    simp [h']
  · have e : (fun ω => W ω * ∑ j, a j ω * S j ω) = fun ω => ∑ j, a j ω * (W ω * S j ω) := by
      funext ω
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have hWS' : ∀ j, Integrable (fun ω => a j ω * (W ω * S j ω)) P := fun j =>
      (hW.integrable_mul (haS j)).congr (Eventually.of_forall fun ω => by
        simp only [Pi.mul_apply]
        ring)
    filter_upwards [hsum hWS', ae_all_iff.2 fun j => hpull (v := 0) (ha j) (hWS' j)
      (hW.integrable_mul (hS j)) (hWS j)]
      with ω h h'
    rw [h]
    simp [h']
  · have e : (fun ω => (∑ j, a j ω * S j ω) * (∑ k, b k ω * S k ω))
        = fun ω => ∑ j, ∑ k, a j ω * (b k ω * (S j ω * S k ω)) := by
      funext ω
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have hi : ∀ j k, Integrable (fun ω => S j ω * S k ω) P :=
      fun j k => (hS j).integrable_mul (hS k)
    have hik : ∀ j k, Integrable (fun ω => a j ω * (b k ω * (S j ω * S k ω))) P := fun j k =>
      ((haS j).integrable_mul (hbS k)).congr (Eventually.of_forall fun ω => by
        simp only [Pi.mul_apply]
        ring)
    have hin : ∀ j, Integrable (fun ω => ∑ k, a j ω * (b k ω * (S j ω * S k ω))) P := fun j =>
      integrable_finsetSum _ fun k _ => hik j k
    have hjk : ∀ j k, P[fun ω => a j ω * (b k ω * (S j ω * S k ω)) | m]
        =ᵐ[P] fun ω => a j ω * (b k ω * K j k) := fun j k => by
      have hcg : Integrable (fun ω => (a j * b k) ω * (S j ω * S k ω)) P :=
        (hik j k).congr (Eventually.of_forall fun ω => by
          simp only [Pi.mul_apply]
          ring)
      have h := hpull ((ha j).mul (hb k)) hcg (hi j k) (hSS j k)
      filter_upwards [h] with ω h
      have e : (fun ω => a j ω * (b k ω * (S j ω * S k ω)))
          = fun ω => (a j * b k) ω * (S j ω * S k ω) := by
        funext ω
        rw [Pi.mul_apply]
        ring
      rw [e, h, Pi.mul_apply]
      ring
    filter_upwards [hsum hin, ae_all_iff.2 fun j => hsum fun k => hik j k,
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => hjk j k] with ω h h' h''
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h' j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h'' j k]
    ring

/-- **The conditional moments of increments independent of the node σ-algebra jointly with `W`.**
Let `S` be square-integrable cell increments measurable for a σ-algebra `𝒬 ≤ mΩ` independent of
`m ⊔ σ(W)`, with `W` square integrable and measurable. Then `E[Sⱼ | m] = E Sⱼ`,
`E[Sⱼ Sₖ | m] = E[Sⱼ Sₖ]` and `E[W Sⱼ | m] = E[Sⱼ] E[W | m]`. -/
theorem condMoments_of_indep {J : ℕ} {S : Fin J → Ω → ℝ} {W : Ω → ℝ}
    {𝒬 m : MeasurableSpace Ω} (h𝒬 : 𝒬 ≤ mΩ) (hm : m ≤ mΩ) (hSm : ∀ j, Measurable[𝒬] (S j))
    (hS : ∀ j, MemLp (S j) 2 P) (hW : MemLp W 2 P) (hWm : Measurable[mΩ] W)
    (hind : Indep 𝒬 (m ⊔ MeasurableSpace.comap W inferInstance) P) (j k : Fin J) :
    P[S j | m] =ᵐ[P] (fun _ => ∫ ω, S j ω ∂P)
      ∧ P[fun ω => S j ω * S k ω | m] =ᵐ[P] (fun _ => ∫ ω, S j ω * S k ω ∂P)
      ∧ P[fun ω => W ω * S j ω | m] =ᵐ[P] fun ω => (∫ ω, S j ω ∂P) * P[W | m] ω := by
  set 𝒜 := m ⊔ MeasurableSpace.comap W inferInstance with h𝒜def
  have h𝒜 : 𝒜 ≤ mΩ := sup_le hm hWm.comap_le
  have hm𝒜 : m ≤ 𝒜 := le_sup_left
  have hindm : Indep 𝒬 m P := indep_of_indep_of_le_right hind hm𝒜
  have hW𝒜 : StronglyMeasurable[𝒜] W :=
    ((measurable_iff_comap_le (m₁ := 𝒜) (f := W)).2 le_sup_right).stronglyMeasurable
  refine ⟨condExp_indep_eq h𝒬 hm (hSm j).stronglyMeasurable hindm,
    condExp_indep_eq h𝒬 hm ((hSm j).mul (hSm k)).stronglyMeasurable hindm, ?_⟩
  have hSj : Indep (MeasurableSpace.comap (S j) inferInstance) 𝒜 P :=
    indep_of_indep_of_le_left hind (measurable_iff_comap_le.1 (hSm j))
  exact condExp_mul_of_indep hm𝒜 h𝒜 hW hW𝒜 (hS j) ((hSm j).mono h𝒬 le_rfl) hSj

end APosteriori
