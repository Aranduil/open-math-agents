import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- At fixed surplus d it suffices to consider a bounded population.

namespace OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1

open Finset OMA.S_efx_pareto_optimal_allocation_three_types_of_goods

-- A local exchange can be tested after replacing its participants by distinct copies.
set_option maxHeartbeats 850000 in
private theorem transfer {n l d : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (w x : Fin n → Fin 3 → ℕ) (v z : Fin l → Fin 3 → ℕ)
    (copy : ∀ A : Finset (Fin n), A.card ≤ 5*d →
      ∃ f : Fin n → Fin l, Set.InjOn f ↑A ∧ ∀ i ∈ A, w i = v (f i) ∧ x i = z (f i))
    (ok :
      let score := fun i (b : Fin 3 → ℕ) => ∑ c, v i c * b c
      (∀ i, 1 ≤ (∑ c, z i c) ∧ (∑ c, z i c) ≤ d+1) ∧
        (∀ i j c, 1 ≤ z j c → score i (z j) ≤ score i (z i) + v i c) ∧
        ∀ A : Finset (Fin l), A.card ≤ 5 * d →
          A.card ≤ max 3 (5 * ((∑ i ∈ A, ∑ c, z i c) - A.card)) →
          ∀ y : Fin l → Fin 3 → ℕ,
          let bal (U : Finset (Fin l)) := ∀ c, ∑ i ∈ U, z i c = ∑ i ∈ U, y i c
          bal A → (A.card ≤ 3 ∨ ∀ U ⊂ A, U.Nonempty → ¬ bal U) →
          (∀ i ∈ A, 1 ≤ ∑ c, y i c) → (∀ i ∈ A, score i (z i) ≤ score i (y i)) →
          ∀ j ∈ A, score j (y j) ≤ score j (z j)) :
      let score := fun i (z : Fin 3 → ℕ) => ∑ c, w i c * z c
      (∀ i, 1 ≤ (∑ c, x i c) ∧ (∑ c, x i c) ≤ d+1) ∧
        (∀ i j c, 1 ≤ x j c → score i (x j) ≤ score i (x i) + w i c) ∧
        ∀ A : Finset (Fin n), A.card ≤ 5 * d →
          A.card ≤ max 3 (5 * ((∑ i ∈ A, ∑ c, x i c) - A.card)) →
          ∀ y : Fin n → Fin 3 → ℕ,
          let bal (U : Finset (Fin n)) := ∀ c, ∑ i ∈ U, x i c = ∑ i ∈ U, y i c
          bal A → (A.card ≤ 3 ∨ ∀ U ⊂ A, U.Nonempty → ¬ bal U) →
          (∀ i ∈ A, 1 ≤ ∑ c, y i c) → (∀ i ∈ A, score i (x i) ≤ score i (y i)) →
          ∀ j ∈ A, score j (y j) ≤ score j (x j) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨sizes,fair,localTest⟩ := ok
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨f,_,a⟩ := copy {i} (by simp; omega)
    rw [(a i (by simp)).2]
    exact sizes _
  · intro i j c hc
    obtain ⟨f,_,a⟩ := copy {i,j} ((card_insert_le _ _).trans (by simp; omega))
    obtain ⟨wi,xi⟩ := a i (by simp)
    have xj := (a j (by simp)).2
    dsimp only
    rw [wi,xi,xj]
    rw [xj] at hc
    exact fair _ _ _ hc
  intro A small bound y bal eq indec alive weak j hj
  obtain ⟨f,inj,a⟩ := copy A small
  let g := Function.invFunOn f (↑A : Set (Fin n))
  have gf : ∀ i ∈ A, g (f i) = i := fun i hi => inj.leftInvOn_invFunOn hi
  let Y := fun b => y (g b)
  have link (U : Finset (Fin n)) (sub : U ⊆ A) :
      (∀ c, ∑ b ∈ U.image f, z b c = ∑ b ∈ U.image f, Y b c) ↔ bal U := by
    have I : Set.InjOn f ↑U := inj.mono sub
    have e₁ (c : Fin 3) : ∑ b ∈ U.image f, z b c = ∑ i ∈ U, x i c := by
      rw [sum_image I]
      exact sum_congr rfl fun i hi => congrFun (a i (sub hi)).2.symm c
    have e₂ (c : Fin 3) : ∑ b ∈ U.image f, Y b c = ∑ i ∈ U, y i c := by
      rw [sum_image I]
      exact sum_congr rfl fun i hi => by rw [show Y (f i) = y i from congrArg y (gf i (sub hi))]
    simp only [e₁,e₂]
    rfl
  have num := card_image_of_injOn inj
  have mass : (∑ b ∈ A.image f, ∑ c, z b c) = ∑ i ∈ A, ∑ c, x i c := by
    rw [sum_image inj]
    exact sum_congr rfl fun i hi => by rw [(a i hi).2]
  have jy : Y (f j) = y j := congrArg y (gf j hj)
  dsimp only
  rw [(a j hj).1,(a j hj).2,← jy]
  refine localTest (A.image f) (by rwa [num]) (by rwa [mass,num]) Y
    ((link A (Subset.refl _)).mpr eq) ?_ ?_ ?_ (f j) (mem_image_of_mem f hj)
  · rcases indec with low|high
    · exact Or.inl (by rwa [num])
    right
    intro V proper ne same
    let U := A.filter (fun i => f i ∈ V)
    have sub : U ⊆ A := filter_subset _ _
    have back : U.image f = V := by
      ext b
      constructor
      · intro hb
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        exact (mem_filter.mp hi).2
      · intro hb
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (proper.1 hb)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hb⟩,rfl⟩
    rw [← back] at ne same
    exact high U ⟨sub,fun t => proper.2 (back ▸ image_subset_image t)⟩
      (image_nonempty.mp ne) ((link U sub).mp same)
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    simpa only [Y,gf i hi] using (show 1 ≤ ∑ c, y i c from alive i hi)
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have H := weak i hi
    dsimp only [Y] at H ⊢
    rw [gf i hi]
    rw [(a i hi).1,(a i hi).2] at H
    exact H

-- Round population and supply counts at a common scale, keeping slack on all cuts.
def H1 : Prop :=
  ∀ (T : Type) [Fintype T] [DecidableEq T] (n d : ℕ) (m : Fin 3 → ℕ) (w : Fin n → T),
    (∀ c, 0 < m c) → (∑ c, m c) = n + d →
    let k := Fintype.card T
    (k+4) * ((d + k * 3 * (5*d) + 2) * ((k+4)^(k+3) + 1)) < n →
    ∃ (R : Finset (Fin n)) (s : Fin 3 → ℕ),
      0 < R.card ∧ R.card < n ∧ (∀ c, s c < m c) ∧ (∑ c, s c) = R.card ∧
      ∀ (U : Finset T) (V : Finset (Fin 3)),
        (∑ c ∈ V, s c) < (R.filter fun i => w i ∈ U).card →
        (∑ c ∈ V, (m c - s c)) + d + Fintype.card T * 3 * (5*d) <
          (Rᶜ.filter fun i => w i ∈ U).card

-- Restore removed agents using frequent singleton bundles and local copies.
def H2 : Prop :=
  ∀ (T : Type) [Fintype T] [DecidableEq T] (n d : ℕ) (m : Fin 3 → ℕ) (w : Fin n → T)
      (R : Finset (Fin n)) (s : Fin 3 → ℕ),
    0 < d → R.card < n → (∀ c, s c < m c) → (∑ c, s c) = R.card →
    (∑ c, m c) = n + d →
    (∀ (U : Finset T) (V : Finset (Fin 3)),
        (∑ c ∈ V, s c) < (R.filter fun i => w i ∈ U).card →
        (∑ c ∈ V, (m c - s c)) + d + Fintype.card T * 3 * (5*d) <
          (Rᶜ.filter fun i => w i ∈ U).card) →
    ∀ x : (↥(Rᶜ : Finset (Fin n))) → Fin 3 → ℕ,
    (∀ i, 1 ≤ ∑ c, x i c) → (∀ c, (∑ i, x i c) = m c - s c) →
    ∃ X : Fin n → Fin 3 → ℕ, (∀ c, (∑ i, X i c) = m c) ∧
      ∀ A : Finset (Fin n), A.card ≤ 5*d →
        ∃ f : Fin n → ↥(Rᶜ : Finset (Fin n)),
          Set.InjOn f ↑A ∧ ∀ i ∈ A, w i = w (f i) ∧ X i = x (f i)

-- Finite population test for each fixed surplus d.
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : Fin 3 → ℕ, (∀ c, 1 ≤ m c) → n < ∑ c, m c →
    let d := (∑ c, m c) - n
    let B := d + 1
    let k := (3*B^2 + 1)^3
    n ≤ (k+4) * ((d + k * 3 * (5*d) + 2) * ((k+4)^(k+3) + 1)) →
    let size := fun z : Fin 3 → ℕ => 1 ≤ (∑ c, z c) ∧ (∑ c, z c) ≤ B
    ∀ w : Fin n → Fin 3 → ℕ, (∀ i c, 0 < w i c ∧ w i c ≤ 3 * B^2) →
      let score := fun i (z : Fin 3 → ℕ) => ∑ c, w i c * z c
      ∃ x, (IsCompleteAllocation m x ∧ ∀ i, size (x i)) ∧
        (∀ i j c, 1 ≤ x j c → score i (x j) ≤ score i (x i) + w i c) ∧
        ∀ A : Finset (Fin n), A.card ≤ 5 * d →
          A.card ≤ max 3 (5 * ((∑ i ∈ A, ∑ c, x i c) - A.card)) →
          ∀ y : Fin n → Fin 3 → ℕ,
          let bal (U : Finset (Fin n)) := ∀ c, ∑ i ∈ U, x i c = ∑ i ∈ U, y i c
          bal A → (A.card ≤ 3 ∨ ∀ U ⊂ A, U.Nonempty → ¬ bal U) →
          (∀ i ∈ A, 1 ≤ ∑ c, y i c) → (∀ i ∈ A, score i (x i) ≤ score i (y i)) →
          ∀ j ∈ A, score j (y j) ≤ score j (x j)

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → H3 →
    OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1.H2 := by
  intro shrink lift finiteCase
  unfold OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1.H2
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn m hm more d B size w hw score
    have hd : 0 < d := Nat.sub_pos_of_lt more
    have total : (∑ c, m c) = n + d := (Nat.add_sub_of_le more.le).symm
    let T := Fin 3 → Fin (3*B^2+1)
    let k := (3*B^2+1)^3
    have kt : Fintype.card T = k := by simp [T,k]
    by_cases small : n ≤ (k+4) * ((d + k * 3 * (5*d) + 2) * ((k+4)^(k+3) + 1))
    · exact finiteCase n hn m hm more small w hw
    let typeOfAgent (i : Fin n) : T := fun c => ⟨w i c, Nat.lt_succ_iff.mpr (hw i c).2⟩
    obtain ⟨R,s,hR,lt,hs,rs,cut⟩ := shrink T n d m typeOfAgent hm total
      (by rw [kt]; exact lt_of_not_ge small)
    let K := (Rᶜ : Finset (Fin n))
    let l := K.card
    have count : l + R.card = n := by
      unfold l K
      rw [card_compl,Fintype.card_fin,Nat.sub_add_cancel lt.le]
    let m' (c) := m c - s c
    have hm' : ∀ c, 1 ≤ m' c := fun c => Nat.sub_pos_of_lt (hs c)
    have t : (∑ c, m' c) = l + d := by
      have e : (∑ c, m' c) + ∑ c, s c = ∑ c, m c := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun c _ => Nat.sub_add_cancel (hs c).le
      omega
    let e : (↥K) ≃ Fin l := K.equivFin
    let v (i : Fin l) := w (e.symm i)
    have solve := ih l (by omega) (by omega) m' hm' (by omega)
    dsimp only at solve
    rw [show (∑ c, m' c) - l = d by omega] at solve
    obtain ⟨z,⟨cz,sz⟩,fair,test⟩ := solve v (fun i => hw _)
    let x := fun i : ↥K => z (e i)
    have cx (c) : (∑ i, x i c) = m c - s c :=
      (e.sum_comp (fun j => z j c)).trans (cz c)
    obtain ⟨X,cX,copy⟩ := lift T n d m typeOfAgent R s hd lt hs rs total cut x
      (fun i => (sz (e i)).1) cx
    have copies (A : Finset (Fin n)) (ha : A.card ≤ 5*d) :
        ∃ f : Fin n → Fin l, Set.InjOn f ↑A ∧ ∀ i ∈ A, w i = v (f i) ∧ X i = z (f i) := by
      obtain ⟨g,inj,ok⟩ := copy A ha
      refine ⟨fun i => e (g i), fun i hi j hj h => inj hi hj (e.injective h), ?_⟩
      intro i hi
      refine ⟨?_,(ok i hi).2⟩
      unfold v
      rw [e.symm_apply_apply]
      funext c
      exact congrArg Fin.val (congrFun (ok i hi).1 c)
    obtain ⟨sizes,F,L⟩ := transfer hn hd w X v z copies ⟨sz,fair,test⟩
    exact ⟨X,⟨cX,sizes⟩,F,L⟩

end OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1
