import OMAReductions.R_arxiv_2603_24915_R1_H2_R1_H1_R1
import Mathlib

-- Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
open Finset
open scoped Classical
noncomputable section
namespace CosetCount
variable {G : Type} [Group G]

def hit (H : Subgroup G) (g : G) : ℝ := if g ∈ H then 1 else 0

variable {I : Type} {r : G → I} {s : I → G}
variable (hs : ∀ i, r (s i) = i)
  (hr : ∀ x y, r x = r y → ∀ g, r (x*g) = r (y*g))

include hs hr in
theorem permute (g : G) :
    ∃ e : Equiv.Perm I, ∀ i, e i = r (s i*g) := by
  let w := fun i => r (s i*g)
  have eq (x : G) : w (r x) = r (x*g) := hr _ _ (hs _) g
  refine ⟨Equiv.ofBijective w ⟨?_,?_⟩,fun _ => rfl⟩
  · intro i j h
    have t := hr (s i*g) (s j*g) h g⁻¹
    simpa [hs] using t
  · intro i
    exact ⟨r (s i*g⁻¹),by rw [eq,inv_mul_cancel_right,hs]⟩

theorem conjugate_hit {H : Subgroup G} {t : G} (ht : t ∈ H) (x : G) :
    hit H (t*x*t⁻¹) = hit H x := by
  have iff : t*x*t⁻¹ ∈ H ↔ x ∈ H := by
    refine ⟨fun a => ?_, fun a => H.mul_mem (H.mul_mem ht a) (H.inv_mem ht)⟩
    simpa using H.mul_mem (H.inv_mem ht) (H.mul_mem a ht)
  simp only [hit, iff]

theorem one_coset {H : Subgroup G} (T : Finset G) (eT : ∀ x, ∃! g, g ∈ T ∧ g⁻¹*x ∈ H) (t x : G) :
    (∑ g ∈ T, hit H (t*g) * hit H (g⁻¹*x*g)) = hit H (t*x*t⁻¹) := by
  have m (g : G) : g⁻¹ * t⁻¹ ∈ H ↔ t*g ∈ H := by
    rw [← mul_inv_rev, Subgroup.inv_mem_iff]
  obtain ⟨a,ha,unique⟩ := eT t⁻¹
  have b := (m a).mp ha.2
  rw [sum_eq_single_of_mem a ha.1]
  · rw [show hit H (t*a) = 1 by simp [hit,b], one_mul, ← conjugate_hit b (a⁻¹*x*a)]
    congr 1
    group
  · intro g hg ne
    have no : t*g ∉ H := fun h => ne (unique g ⟨hg,(m g).mpr h⟩)
    simp [hit,no]

variable [Fintype I]

include hs hr in
theorem all_cosets {H : Subgroup G} (T : Finset G) (eT : ∀ x, ∃! g, g ∈ T ∧ g⁻¹*x ∈ H)
    (u : ∀ x y, r x = r y → x ∈ H → y ∈ H) (x : G) :
    (∑ i, hit H (s i*x*(s i)⁻¹)) =
      (∑ i, hit H (s i)) * (∑ g ∈ T, hit H (g⁻¹*x*g)) := by
  simp_rw [← one_coset T eT]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_mul]
  congr 1
  obtain ⟨e,he⟩ := permute hs hr g
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => hit H (s i)))
  refine sum_congr rfl fun i _ => ?_
  have k : r (s i*g) = r (s (e i)) := by rw [hs,he]
  have b : s i*g ∈ H ↔ s (e i) ∈ H := ⟨u _ _ k,u _ _ k.symm⟩
  simp only [hit,b]

end CosetCount

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H2_R1_H1_R1.H2 := by
  intro G _ I _ r s hs hr H u T eT x
  exact CosetCount.all_cosets hs hr T eT u x
