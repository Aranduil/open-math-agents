import OMAReductions.R_efx_existence_additive_R3
import Mathlib

/- A strict violation persists on an open neighborhood. There are finitely many
allocations, so one positive translation suffices to exclude all of them.
Translating the two thresholds back preserves the branch of the parent split. -/
namespace OMA.R_efx_existence_additive_R3_H2_R1

open OMA.S_efx_existence_additive Filter Topology Finset

def H1 : Prop :=
  ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ), 0 < n → n < m →
    (∀ i g, 0 < v i g) → ¬ (∀ S : Finset (Fin m),
    (∃ b a : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
      (∀ i, ∀ g ∈ S, v i g = b i ∨ a i ≤ v i g) ∧
      ∀ i, ∀ g ∈ S, a i < v i g → ∀ j, j ≠ i → v j g = b j) ∨
    ∃ g ∈ S, ∀ i, ∀ x ∈ S, v i g ≤ v i x) → (∃ f : Fin n ↪ Fin m, ∀ i g, v i g ≤ v i (f i)) → ∃ a, IsEFX v a

def H2 : Prop :=
  ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ), 0 < n → n < m →
    (∀ i g, 0 < v i g) → ¬ (∀ S : Finset (Fin m),
    (∃ b a : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
      (∀ i, ∀ g ∈ S, v i g = b i ∨ a i ≤ v i g) ∧
      ∀ i, ∀ g ∈ S, a i < v i g → ∀ j, j ≠ i → v j g = b j) ∨
    ∃ g ∈ S, ∀ i, ∀ x ∈ S, v i g ≤ v i x) → ¬ (∃ f : Fin n ↪ Fin m, ∀ i g, v i g ≤ v i (f i)) → ∃ a, IsEFX v a

variable {n m : ℕ} {v : Fin n → Fin m → ℝ}

lemma pullback (hv : ∀ i g, 0 ≤ v i g) (t : ℝ)
    (h : (∀ S : Finset (Fin m),
    (∃ b a : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
      (∀ i, ∀ g ∈ S, (v i g + t) = b i ∨ a i ≤ (v i g + t)) ∧
      ∀ i, ∀ g ∈ S, a i < (v i g + t) → ∀ j, j ≠ i → (v j g + t) = b j) ∨
    ∃ g ∈ S, ∀ i, ∀ x ∈ S, (v i g + t) ≤ (v i x + t))) : (∀ S : Finset (Fin m),
    (∃ b a : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
      (∀ i, ∀ g ∈ S, v i g = b i ∨ a i ≤ v i g) ∧
      ∀ i, ∀ g ∈ S, a i < v i g → ∀ j, j ≠ i → v j g = b j) ∨
    ∃ g ∈ S, ∀ i, ∀ x ∈ S, v i g ≤ v i x) := by
  intro S
  rcases h S with ⟨b,a,hba,hgap,hbonus⟩ | ⟨g,hg,hmin⟩
  · left
    refine ⟨fun i => max 0 (b i - t), fun i => max 0 (a i - t),
      fun i => ⟨le_max_left _ _, max_le_max le_rfl (sub_le_sub_right (hba i).2 t)⟩, ?_, ?_⟩
    · intro i g hg
      rcases hgap i g hg with he | hle
      · left
        change v i g = max 0 (b i - t)
        change v i g + t = b i at he
        rw [← he, add_sub_cancel_right, max_eq_right (hv i g)]
      · exact Or.inr (max_le (hv i g) (sub_le_iff_le_add.mpr hle))
    · intro i g hg hgt j hji
      have ha := lt_of_le_of_lt (le_max_right 0 (a i - t)) hgt
      have he : v j g + t = b j := hbonus i g hg (sub_lt_iff_lt_add.mp ha) j hji
      change v j g = max 0 (b j - t)
      rw [← he, add_sub_cancel_right,
        max_eq_right (hv j g)]
  · exact Or.inr ⟨g,hg,fun i x hx => le_of_add_le_add_right (hmin i x hx)⟩

lemma few (hv : ∀ i g, 0 ≤ v i g) (hm : m ≤ n) : ∃ a, IsEFX v a := by
  refine ⟨Fin.castLE hm, ?_⟩
  intro i j _ g hg _
  unfold bundleVal
  have he : (univ.filter fun x : Fin m => Fin.castLE hm x = j ∧ some x ≠ some g) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxj, hxg⟩ := (mem_filter.mp hx).2
    exact hxg (congrArg some (Fin.castLE_injective hm (hxj.trans hg.symm)))
  rw [he, sum_empty]
  exact sum_nonneg fun x _ => hv i x

theorem main : H1 → H2 → OMA.R_efx_existence_additive_R3.H2 := by
  classical
  intro h₁ h₂ n m v hn hv hbad
  rcases le_or_gt m n with hm | hm
  · exact few hv hm
  let w := fun (t : ℝ) i g => v i g + t
  have hw : ∀ t : ℝ, 0 < t → ∃ a, IsEFX (w t) a := by
    intro t ht
    have hp : ∀ i g, 0 < w t i g := fun i g => add_pos_of_nonneg_of_pos (hv i g) ht
    have hb : ¬ (∀ S : Finset (Fin m),
    (∃ b a : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
      (∀ i, ∀ g ∈ S, w t i g = b i ∨ a i ≤ w t i g) ∧
      ∀ i, ∀ g ∈ S, a i < w t i g → ∀ j, j ≠ i → w t j g = b j) ∨
    ∃ g ∈ S, ∀ i, ∀ x ∈ S, w t i g ≤ w t i x) := fun h => hbad (pullback hv t h)
    exact Classical.byCases (h₁ n m (w t) hn hm hp hb) (h₂ n m (w t) hn hm hp hb)
  by_contra h
  have fail : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, ¬ IsEFX (w t) a := by
    apply Filter.eventually_all.mpr
    intro a
    have ha : ¬ IsEFX v a := fun e => h ⟨a,e⟩
    unfold IsEFX at ha
    push Not at ha
    obtain ⟨i,j,hij,g,hg,hpos,hlt⟩ := ha
    have hc (k : Fin n) (d : Option (Fin m)) :
        ContinuousAt (fun t => bundleVal (w t) a i k d) 0 := by
      unfold bundleVal
      exact (continuous_finsetSum _ fun x _ => continuous_const.add continuous_id).continuousAt
    have hz : w 0 = v := by funext k x; exact add_zero _
    have hl := (hc i none).eventually_lt (hc j (some g)) (by simpa only [hz] using hlt)
    have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < w t i g :=
      continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id)
        (by simpa only [hz] using hpos)
    exact (hl.and hp).mono fun t ht e => ht.1.not_ge (e i j hij g hg ht.2)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hno⟩ := (hp.and (fail.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a,ha⟩ := hw t ht
  exact hno a ha

end OMA.R_efx_existence_additive_R3_H2_R1
