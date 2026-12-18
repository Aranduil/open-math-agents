import OMAStatements.S_mo_266558
import Mathlib
open OMA.S_mo_266558 CategoryTheory Finset
namespace DW
variable {G H K : Type} [Group G] [Group H] [Group K]
lemma compMap (f : G →* H) (g : H →* K) : hmap (g.comp f) = hmap f ≫ hmap g := by
  exact groupHomology.map_comp (A := Rep.trivial ℤ G ℤ) (B := Rep.trivial ℤ H ℤ) (C := Rep.trivial ℤ K ℤ) f g (𝟙 _) (𝟙 _) 4
lemma idMap (x : H4 G) : hmap (MonoidHom.id G) x = x := by
  simp [hmap]
lemma mkPull (w : Character G) (f : H →* G) : ∃ v : Multiplicative (H4 H) →* ℂ, ∀ x : H4 H, v (Multiplicative.ofAdd x) = (w (Multiplicative.ofAdd (hmap f x)) : ℂ) := by
  refine ⟨{ toFun := fun x => (w (Multiplicative.ofAdd (hmap f x.toAdd)) : ℂ), map_one' := ?_, map_mul' := ?_ }, fun _ => rfl⟩
  · change (w (Multiplicative.ofAdd (hmap f 0)) : ℂ) = 1; simp
  · intro x y
    change (w (Multiplicative.ofAdd (hmap f (x.toAdd + y.toAdd))) : ℂ) = _
    rw [map_add]
    exact congrArg (fun a : Circle => (a : ℂ)) (map_mul w _ _)

lemma restrictSum [Finite G] [Finite H] [Fintype (H →* G)] [DecidableEq G] (w : Character G) (p : Finset H) (x : H4 H) :
    (∑ f : H →* G with (∀ b ∈ p, f b = 1), (w (Multiplicative.ofAdd (hmap f x)) : ℂ)) =
      stateSum w (hmap (QuotientGroup.mk' (Subgroup.normalClosure (p : Set H))) x) := by
  classical
  let N := Subgroup.normalClosure (p : Set H)
  let q := QuotientGroup.mk' N
  have hker (f : H →* G) : (∀ b ∈ p, f b = 1) ↔ N ≤ f.ker := by
    rw [← Subgroup.normalClosure_subset_iff]; rfl
  unfold stateSum
  refine Finset.sum_bij' (fun f hf => QuotientGroup.lift N f ((hker f).1 (Finset.mem_filter.mp hf).2)) (fun g _ => g.comp q) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro g hg
    apply mem_filter.mpr
    refine ⟨mem_univ _, (hker _).2 ?_⟩
    intro b hb
    change g (q b) = 1
    have he : q b = 1 := (QuotientGroup.eq_one_iff b).2 hb
    simp [he]
  · intro f hf; exact QuotientGroup.lift_comp_mk' _ _ _
  · intro g hg; ext t; rfl
  · intro f hf
    let g := QuotientGroup.lift N f ((hker f).1 (mem_filter.mp hf).2)
    change (w (Multiplicative.ofAdd (hmap f x)) : ℂ) = (w (Multiplicative.ofAdd (hmap g (hmap q x))) : ℂ)
    have he : hmap f = hmap q ≫ hmap g := compMap q g
    rw [he]; rfl

lemma excludeSum {A B : Type} [Fintype A] [DecidableEq B] (k : A → B → Prop) [DecidableRel k] (v : A → ℂ)
    (h : ∀ p : Finset B, ∑ i : A with (∀ b ∈ p, k i b), v i = 0)
    (q p : Finset B) : ∑ i : A with ((∀ b ∈ p, k i b) ∧ ∀ b ∈ q, ¬k i b), v i = 0 := by
  classical
  induction q using Finset.induction_on generalizing p with
  | empty => simpa using h p
  | @insert b s hb ih =>
    let t := univ.filter fun i : A => (∀ c ∈ p, k i c) ∧ ∀ c ∈ s, ¬k i c
    have h₁ : ∑ i ∈ t, v i = 0 := ih p
    have h₂ : ∑ i ∈ t with k i b, v i = 0 := by
      convert ih (insert b p) using 2; ext i; simp [t, and_comm, and_left_comm]
    have h₃ := Finset.sum_filter_add_sum_filter_not t (fun i => k i b) v
    rw [h₁, h₂, zero_add] at h₃
    convert h₃ using 2; ext i; simp [t, and_assoc, and_comm]

lemma hit {A B : Type} [Monoid A] (s : Finset B) (v w : B → A →* ℂ) (i : B) (hi : i ∈ s)
    (h : ∀ x, ∑ j ∈ s, v j x = ∑ j ∈ s, w j x) : ∃ j ∈ s, v j = w i := by
  classical
  let d (a : B → A →* ℂ) : (A →* ℂ) →₀ ℂ := ∑ j ∈ s, Finsupp.single (a j) 1
  have hd : d v = d w := by
    apply (linearIndependent_monoidHom A ℂ)
    ext x
    simpa [d, map_sum, Finset.sum_apply, Finsupp.linearCombination_single] using h x
  by_contra! hn
  have hz : d v (w i) = 0 := by
    simp [d, Finsupp.finsetSum_apply, Finsupp.single_apply]; exact hn
  have hw : d w (w i) = ((s.filter fun j => w j = w i).card : ℂ) := by
    simp [d, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]
  rw [hd, hw] at hz
  have hpos := Finset.card_pos.mpr (show (s.filter fun j => w j = w i).Nonempty from ⟨i, by simp [hi]⟩)
  exact (Nat.ne_of_gt hpos) (by exact_mod_cast hz)
end DW

open DW
set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266558.main) := by
  classical
  rintro ⟨G, _, _, w, u, hne, hs⟩
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofInjective (fun f : G →* G => (f : G → G)) DFunLike.coe_injective
  choose v hv using fun f : G →* G => mkPull w f
  choose z hz using fun f : G →* G => mkPull u f
  let q : Finset G := univ.erase 1
  let s := univ.filter fun f : G →* G => ∀ b ∈ q, f b ≠ 1
  have hi : MonoidHom.id G ∈ s := by simp [s, q]
  have he (x : Multiplicative (H4 G)) : ∑ j ∈ s, v j x = ∑ j ∈ s, z j x := by
    let k (f : G →* G) (b : G) := f b = 1
    let val (f : G →* G) := v f x - z f x
    have h (p : Finset G) : ∑ f : G →* G with (∀ b ∈ p, k f b), val f = 0 := by
      simp only [val, k, Finset.sum_sub_distrib, sub_eq_zero]
      change (∑ f : G →* G with (∀ b ∈ p, f b = 1), v f (Multiplicative.ofAdd x.toAdd)) = ∑ f : G →* G with (∀ b ∈ p, f b = 1), z f (Multiplicative.ofAdd x.toAdd)
      simp_rw [hv, hz]
      have hQ := hs (G ⧸ Subgroup.normalClosure (p : Set G)) inferInstance inferInstance (hmap (QuotientGroup.mk' (Subgroup.normalClosure (p : Set G))) x.toAdd)
      have hR := (restrictSum w p x.toAdd).trans (hQ.trans (restrictSum u p x.toAdd).symm)
      convert hR using 2 <;> ext f <;> simp
    have hh := excludeSum k val (fun p => by convert h p using 2 <;> ext f <;> simp) q ∅
    simpa [s, val, k, Finset.sum_sub_distrib, sub_eq_zero] using hh
  obtain ⟨f, hf, hchar⟩ := hit s v z _ hi he
  have hinj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply le_antisymm _ bot_le
    intro b hb
    by_contra hn
    exact (mem_filter.mp hf).2 b (by simpa [q] using hn) hb
  let a := MulEquiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  obtain ⟨x, hx⟩ := hne a
  apply hx
  apply Subtype.ext
  have hh := DFunLike.congr_fun hchar (Multiplicative.ofAdd x)
  rw [hv, hz, idMap] at hh
  exact hh