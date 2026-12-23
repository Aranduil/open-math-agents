import OMAStatements.S_oeis_a075344
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a075344_R1
open Finset OMA.S_oeis_a075344
open scoped Classical
noncomputable section

-- The OEIS A075343 prefix is used only as a certificate, not as an assumption on b.
-- The board observations by PetrouilFan and tygyh motivated looking at the gap scale.
def H1 : Prop :=
  let start (i : ℕ) : ℕ := [1,5,9,15,22,29,37,47,57,70,85,99,117,133].getD i 0
  let wit (i : ℕ) : ℕ := [2,7,11,17,23,31,41,53,59,71,89,101,127].getD i 0
  let c (u v : ℕ) : ℕ :=
    ((Ioo u v).filter fun m => 1 < m ∧ ¬ m.Prime).card
  ∀ j : Fin 13, let i := j.val
    c (start i) (start (i+1)) = i+1 ∧ c (start i) (start (i+1)-1) ≤ i ∧
    start i < wit i ∧ wit i < start (i+1) ∧ (wit i).Prime

-- A uniform short-interval input, independent of the greedy recursion.
def H2 : Prop := ∀ x : ℕ, 133 ≤ x → ∃ p : ℕ, x < p ∧ p.Prime ∧ (p-x)^2 ≤ x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem initialChain : H1 := by
  unfold H1
  decide +kernel

theorem count_eq (u v : ℕ) : compositeCountBetween u v = ((Ioo u v).filter fun m => 1 < m ∧ ¬ m.Prime).card := by
  unfold compositeCountBetween
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [IsComposite, and_assoc]

theorem len (u v n : ℕ) (h : ((Ioo u v).filter fun m => 1 < m ∧ ¬ m.Prime).card = n+1) : u+n+2 ≤ v := by
  have hle : ((Ioo u v).filter fun m => 1 < m ∧ ¬ m.Prime).card ≤ (Ioo u v).card := card_filter_le ..
  rw [Nat.card_Ioo] at hle
  omega

theorem span (u v n : ℕ) (hu : 3 ≤ u) (h : ((Ioo u v).filter fun m => 1 < m ∧ ¬ m.Prime).card = n+1) : v ≤ u+2*n+4 := by
  by_contra! hn
  let f (r : ℕ) := 2 * (u / 2 + 1 + r)
  have inj : Function.Injective f := by
    intro r s
    unfold f
    omega
  have sub : (range (n+2)).image f ⊆ ((Ioo u v).filter fun m => 1 < m ∧ ¬ m.Prime) := by
    intro m hm
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hm
    have hr' := mem_range.mp hr
    apply mem_filter.mpr
    unfold f
    refine ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
    exact Nat.not_prime_mul (by omega) (by omega)
  have hc : ((range (n+2)).image f).card ≤ ((Ioo u v).filter fun m => 1 < m ∧ ¬ m.Prime).card := card_le_card sub
  rw [card_image_of_injective _ inj, card_range] at hc
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075344.main := by
  intro base gap b seed rule
  let start (i : ℕ) : ℕ := [1,5,9,15,22,29,37,47,57,70,85,99,117,133].getD i 0
  let wit (i : ℕ) : ℕ := [2,7,11,17,23,31,41,53,59,71,89,101,127].getD i 0
  let c (u v : ℕ) : ℕ :=
    ((Ioo u v).filter fun m => 1 < m ∧ ¬ m.Prime).card
  have counts (i : ℕ) : c (b i) (b (i+1)) = i+1 := by
    exact (count_eq _ _).symm.trans (rule i).1.2
  have initialValues (i : ℕ) (hi : i ≤ 13) : b i = start i := by
    induction i with
    | zero => exact seed
    | succ j ih =>
      have prev := ih (by omega)
      obtain ⟨e,lt,lo,up,_⟩ := base ⟨j,hi⟩
      change start j < wit j at lo
      change wit j < start (j+1) at up
      change c (start j) (start (j+1)) = j+1 at e
      change c (start j) (start (j+1)-1) ≤ j at lt
      apply le_antisymm
      · apply (rule j).2
        exact ⟨by rw [prev]; exact lo.trans up, by rw [prev, count_eq]; exact e⟩
      · by_contra! bad
        have cm : c (b j) (b (j+1)) ≤ c (start j) (start (j+1)-1) := by
          apply card_le_card
          intro m hm
          obtain ⟨mem,prop⟩ := mem_filter.mp hm
          obtain ⟨ml,mr⟩ := mem_Ioo.mp mem
          exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,prop⟩
        rw [counts] at cm
        omega
  intro n
  by_cases low : n < 13
  · obtain ⟨_,_,lo,up,pr⟩ := base ⟨n,low⟩
    rw [initialValues n (by omega), initialValues (n+1) low]
    exact ⟨wit n,lo,up,pr⟩
  have bd (i : ℕ) (hi : 13 ≤ i) : 133 ≤ b i ∧ b i < (i+2)^2 := by
    induction i, hi using Nat.le_induction with
    | base =>
      rw [initialValues 13 le_rfl]
      decide
    | succ j _ ih =>
      have L := len _ _ _ (counts j)
      have U := span _ _ _ (by omega) (counts j)
      exact ⟨by omega, by nlinarith [ih.2]⟩
  obtain ⟨x,y⟩ := bd n (by omega)
  obtain ⟨p,hp,pr,sz⟩ := gap (b n) x
  have L := len _ _ _ (counts n)
  have z : p-b n < n+2 := by nlinarith
  exact ⟨p,hp,by omega,pr⟩

end
end OMA.R_oeis_a075344_R1
