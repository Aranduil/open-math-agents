import OMAStatements.S_mo_444762
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

open OMA.S_mo_444762
namespace FibDual
open Nat (fib fib_add_two fib_mono fib_pos)
open Finset

lemma grow (k : ℕ) : k ≤ fib (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k=0
    · subst k; decide
    exact ih.trans_lt (Nat.fib_lt_fib_succ (by omega))

lemma bounds {n : ℕ} (h : 1 ≤ n) :
    1 ≤ idx n ∧ fib (idx n+1) ≤ n ∧ n < fib (idx n+2) := by
  have l : fib (1+1) ≤ n := by simpa using h
  refine ⟨Nat.le_findGreatest h l,Nat.findGreatest_spec (P:=fun j => fib (j+1)≤n) h l,?_⟩
  by_contra! e
  exact Nat.findGreatest_is_greatest (P:=fun j => fib (j+1)≤n)
    (Nat.lt_succ_self (idx n)) ((grow _).trans e) e

lemma index {k r : ℕ} (h : r < fib k) : idx (fib (k+1)+r)=k := by
  unfold idx
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(grow k).trans (by omega),fun _ => by omega,?_⟩
  intro j hj _ e
  have := fib_mono (show k+2 ≤ j+1 by omega)
  rw [fib_add_two] at this
  omega

def f (n : ℕ) := permutation n - auxiliary n

lemma size (n : ℕ) : auxiliary n ≤ n ∧ auxiliary n ≤ permutation n := by
  by_cases z : n=0
  · subst n; rw [auxiliary,permutation];simp
  obtain ⟨_,l,_⟩ := bounds (show 1≤n by omega)
  have b : fib (idx n+1) ≤ permutation n := by
    rw [permutation,dif_neg z]
    exact Nat.le_add_right _ _
  have h : auxiliary n ≤ fib (idx n+1) := by
    have := fib_mono (show idx n-1 ≤ idx n+1 by omega)
    have := fib_mono (show idx n ≤ idx n+1 by omega)
    rw [auxiliary,dif_neg z]
    dsimp only
    split_ifs <;> omega
  exact ⟨h.trans l,h.trans b⟩

private lemma auxiliary_zero : auxiliary 0 = 0 := by
  rw [auxiliary]; simp

private lemma permutation_zero : permutation 0 = 0 := by
  rw [permutation]; simp

private lemma idx_1 : idx 1 = 1 := by decide
private lemma idx_2 : idx 2 = 2 := by decide
private lemma idx_3 : idx 3 = 3 := by decide
private lemma idx_4 : idx 4 = 3 := by decide
private lemma idx_8 : idx 8 = 5 := by decide
private lemma idx_9 : idx 9 = 5 := by decide
private lemma fib_vals :
    Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧
    Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 ∧ Nat.fib 7 = 13 := by
  decide

private lemma aux_1 : auxiliary 1 = 0 := by
  rw [auxiliary]
  simp [idx_1, fib_vals.1, fib_vals.2.1]

private lemma aux_2 : auxiliary 2 = 1 := by
  rw [auxiliary]
  simp [idx_2, fib_vals.2.1, fib_vals.2.2.1, auxiliary_zero]

private lemma aux_3 : auxiliary 3 = 1 := by
  rw [auxiliary]
  simp [idx_3, fib_vals.2.2.1, fib_vals.2.2.2.1]

private lemma aux_4 : auxiliary 4 = 0 := by
  rw [auxiliary]
  simp [idx_4, fib_vals.2.2.1, fib_vals.2.2.2.1]

private lemma aux_8 : auxiliary 8 = 3 := by
  rw [auxiliary]
  simp [idx_8, fib_vals.2.2.2.2.1, fib_vals.2.2.2.2.2.1]

private lemma aux_9 : auxiliary 9 = 3 := by
  rw [auxiliary]
  simp [idx_9, fib_vals.2.2.2.2.1, fib_vals.2.2.2.2.2.1]

private lemma perm_1 : permutation 1 = 1 := by
  rw [permutation]
  simp [idx_1, fib_vals.2.2.1]

private lemma perm_2 : permutation 2 = 2 := by
  rw [permutation]
  simp [idx_2, fib_vals.2.2.2.1]

private lemma perm_3 : permutation 3 = 3 := by
  rw [permutation]
  simp [idx_3, fib_vals.2.2.2.2.1]

private lemma perm_4 : permutation 4 = 4 := by
  rw [permutation]
  simp [idx_4, fib_vals.2.2.2.2.1, idx_1, perm_1, aux_1]

private lemma f_1 : f 1 = 1 := by simp [f, perm_1, aux_1]
private lemma f_2 : f 2 = 1 := by simp [f, perm_2, aux_2]
private lemma f_3 : f 3 = 2 := by simp [f, perm_3, aux_3]
private lemma f_4 : f 4 = 4 := by simp [f, perm_4, aux_4]

-- Three regions in a block act by translated copies of the original
-- permutation or of the difference f. The first two regions give the
-- same formula for the difference.
lemma step (j s : ℕ) (h : s<fib (j+4)) :
    let n := fib (j+5)+s
    permutation n = fib (j+5)+(if s<fib (j+2) then permutation s else
      if s<fib (j+3) then fib (j+2)+f s else f s) ∧
    f n = if s<fib (j+3) then fib (j+4)+permutation s else fib (j+5)+f s := by
  let n := fib (j+5)+s
  have u : fib (j+5)=fib (j+3)+fib (j+4) := fib_add_two
  have v : fib (j+4)=fib (j+2)+fib (j+3) := fib_add_two
  have l : fib (j+2) ≤ fib (j+3) := fib_mono (by omega)
  have y : 0<fib (j+5) := fib_pos.mpr (by omega)
  have z : n≠0 := by unfold n;omega
  have i : idx n=j+4 := index h
  have a : auxiliary n = if s<fib (j+2) then fib (j+3) else
      if s<fib (j+3) then fib (j+4)-auxiliary s else 0 := by
    rw [auxiliary,dif_neg z]
    simp only [i,show j+4-1=j+3 by omega,show n-fib (j+4)=fib (j+3)+s by unfold n;omega,
      Nat.add_sub_cancel_left]
    split_ifs <;> omega
  have p : permutation n = fib (j+5)+(if s<fib (j+2) then permutation s else
      if s<fib (j+3) then fib (j+2)+f s else f s) := by
    rw [permutation,dif_neg z]
    simp only [i,show n-fib (j+5)=s by unfold n;omega]
    by_cases e : s=0
    · subst s; simp [permutation_zero]
    obtain ⟨_,lo,hi⟩ := bounds (show 1≤s by omega)
    by_cases w : s<fib (j+2)
    · have t : idx s+1<j+2 := lt_of_not_ge fun h => w.not_ge ((fib_mono h).trans lo)
      simp [e,w,show j+4≠idx s+2 by omega,show j+4≠idx s+3 by omega,show idx s+3<j+4 by omega]
    by_cases x : s<fib (j+3)
    · have t : idx s=j+1 := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with g|g
        · have := fib_mono (show idx s+2≤j+2 by omega);omega
        · have := fib_mono (show j+3≤idx s+1 by omega);omega
      simp [e,w,x,t,f]
    have t : idx s=j+2 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with g|g
      · have := fib_mono (show idx s+2≤j+3 by omega);omega
      · have := fib_mono (show j+4≤idx s+1 by omega);omega
    simp [e,w,x,t,f]
  refine ⟨p,?_⟩
  have := size s
  change f n=_
  rw [f,a,p,f]
  split_ifs <;> omega

def Hit (k y : ℕ) : Prop :=
  ∃ x, fib (k+1) ≤ x ∧ x < fib (k+2) ∧ f x=y

-- The second invariant says that the images of the two adjacent
-- difference blocks cover a full interval when placed end to end.
lemma cover (k : ℕ) :
    (∀ y < fib (k+2), ∃ x < fib (k+2), permutation x=y) ∧
    (2≤k → ∀ y, fib k ≤ y → y < fib (k+2) →
      Hit k y ∨ ∃ x, fib k ≤ x ∧ x < fib (k+1) ∧ fib k+f x=y) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k<4
    · constructor
      · intro y hy
        refine ⟨y,hy,?_⟩
        have z : y<5 := hy.trans_le ((fib_mono (show k+2≤5 by omega)).trans (by decide))
        interval_cases y <;> simp [permutation_zero,perm_1,perm_2,perm_3,perm_4]
      intro hk y lo hi
      interval_cases k
      · change 1≤y at lo
        change y<3 at hi
        interval_cases y
        · exact .inl ⟨2,by decide,by decide,f_2⟩
        · exact .inr ⟨1,by decide,by decide,by rw [f_1];decide⟩
      · change 2≤y at lo
        change y<5 at hi
        interval_cases y
        · exact .inl ⟨3,by decide,by decide,f_3⟩
        · exact .inr ⟨2,by decide,by decide,by rw [f_2];decide⟩
        · exact .inl ⟨4,by decide,by decide,f_4⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 4≤k by omega)
    have u : fib (j+5)=fib (j+3)+fib (j+4) := fib_add_two
    have v : fib (j+6)=fib (j+4)+fib (j+5) := fib_add_two
    have l : fib (j+2)≤fib (j+3) := fib_mono (by omega)
    have r : fib (j+3)≤fib (j+4) := fib_mono (by omega)
    have A : ∀ y < fib (j+3), ∃ s < fib (j+3), permutation s=y :=
      (ih (j+1) (by omega)).1
    have B : ∀ y, fib (j+2) ≤ y → y < fib (j+4) →
        (∃ s, fib (j+3) ≤ s ∧ s < fib (j+4) ∧ f s=y) ∨
        ∃ s, fib (j+2) ≤ s ∧ s < fib (j+3) ∧ fib (j+2)+f s=y :=
      (ih (j+2) (by omega)).2 (by omega)
    have C : ∀ y, fib (j+3) ≤ y → y < fib (j+5) →
        (∃ s, fib (j+4) ≤ s ∧ s < fib (j+5) ∧ f s=y) ∨
        ∃ s, fib (j+3) ≤ s ∧ s < fib (j+4) ∧ fib (j+3)+f s=y :=
      (ih (j+3) (by omega)).2 (by omega)
    constructor
    · intro y hy
      change y<fib (j+6) at hy
      change ∃ x < fib (j+6), permutation x=y
      by_cases e : y<fib (j+5)
      · obtain ⟨s,a,b⟩ := (ih (j+3) (by omega)).1 y e
        change s<fib (j+5) at a
        exact ⟨s,by omega,b⟩
      by_cases t : y-fib (j+5)<fib (j+2)
      · obtain ⟨s,a,b⟩ := (ih j (by omega)).1 _ t
        exact ⟨fib (j+5)+s,by omega,by rw [(step j s (by omega)).1,if_pos a];omega⟩
      rcases B (y-fib (j+5)) (by omega) (by omega)
        with ⟨s,a,b,c⟩|⟨s,a,b,c⟩
      · exact ⟨fib (j+5)+s,by omega,by rw [(step j s b).1,if_neg (by omega),if_neg (by omega)];omega⟩
      · exact ⟨fib (j+5)+s,by omega,by rw [(step j s (by omega)).1,if_neg (by omega),if_pos b];omega⟩
    · intro _ y lo hi
      change fib (j+4) ≤ y at lo
      change y<fib (j+6) at hi
      change (∃ x, fib (j+5) ≤ x ∧ x < fib (j+6) ∧ f x=y) ∨
        ∃ x, fib (j+4) ≤ x ∧ x < fib (j+5) ∧ fib (j+4)+f x=y
      by_cases e : y<fib (j+5)
      · obtain ⟨s,a,b⟩ := A (y-fib (j+4)) (by omega)
        exact .inl ⟨fib (j+5)+s,by omega,by omega,by rw [(step j s (by omega)).2,if_pos a];omega⟩
      rcases C (y-fib (j+4)) (by omega) (by omega)
        with ⟨s,a,b,c⟩|⟨s,a,b,c⟩
      · exact .inr ⟨s,a,b,by omega⟩
      · exact .inl ⟨fib (j+5)+s,by omega,by omega,by rw [(step j s b).2,if_neg (by omega)];omega⟩

lemma perm_bijective : Function.Bijective permutation := by
  have h (k) : (range (fib (k+2))).image permutation = range (fib (k+2)) := by
    symm
    apply eq_of_subset_of_card_le _ card_image_le
    intro y hy
    obtain ⟨x,a,e⟩ := (cover k).1 y (mem_range.mp hy)
    exact mem_image.mpr ⟨x,mem_range.mpr a,e⟩
  constructor
  · intro x y e
    have i : Set.InjOn permutation ↑(range (fib (x+y+2))) :=
      injOn_of_card_image_eq (by rw [h])
    have b : x+y+1 ≤ fib (x+y+2) := grow (x+y+1)
    exact i (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
  · intro y
    obtain ⟨x,_,e⟩ := (cover y).1 y (grow (y+1))
    exact ⟨x,e⟩

private def swap89 (n : ℕ) : ℕ :=
  if n = 8 then 9 else if n = 9 then 8 else n

private lemma swap89_involutive : Function.Involutive swap89 := by
  intro n
  unfold swap89
  split_ifs <;> omega

private lemma swap89_eq_zero_iff (n : ℕ) : swap89 n = 0 ↔ n = 0 := by
  by_cases h8 : n = 8
  · subst h8; decide
  · by_cases h9 : n = 9
    · subst h9; decide
    · simp [swap89, h8, h9]

private lemma idx_swap89 (n : ℕ) : idx (swap89 n) = idx n := by
  unfold swap89
  split_ifs with h8 h9
  · subst h8; rw [idx_9, idx_8]
  · subst h9; rw [idx_8, idx_9]
  · rfl

private lemma aux_swap89 (n : ℕ) : auxiliary (swap89 n) = auxiliary n := by
  unfold swap89
  split_ifs with h8 h9
  · subst h8; rw [aux_9, aux_8]
  · subst h9; rw [aux_8, aux_9]
  · rfl

private def sigma (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  let k := idx n
  let r := Nat.fib (k + 1)
  r + swap89 (n - r)

private lemma swap89_lt_fib {k s : ℕ} (hs : s < fib k) : swap89 s < fib k := by
  by_cases z : s=0
  · subst s; exact hs
  have l := (bounds (show 1≤s by omega)).2.1
  have a : idx s+1<k := lt_of_not_ge fun h => hs.not_ge ((fib_mono h).trans l)
  have t := (bounds (show 1≤swap89 s by have := swap89_eq_zero_iff s;omega)).2.2
  rw [idx_swap89] at t
  exact t.trans_le (fib_mono (by omega))

private lemma sigma_props {n : ℕ} (hn : n≠0) :
    sigma n≠0 ∧ idx (sigma n)=idx n ∧
    sigma n-fib (idx n+1)=swap89 (n-fib (idx n+1)) := by
  obtain ⟨_,a,b⟩ := bounds (show 1≤n by omega)
  rw [fib_add_two] at b
  have d := index (swap89_lt_fib (show n-fib (idx n+1) < fib (idx n) by omega))
  simp [sigma,hn,d]

private lemma sigma_involutive : Function.Involutive sigma := by
  intro n
  by_cases hn : n = 0
  · subst hn; simp [sigma]
  · obtain ⟨hne, hidx, hsub⟩ := sigma_props hn
    have hr_le : Nat.fib (idx n + 1) ≤ n := (bounds (show 1≤n by omega)).2.1
    have h1 : sigma (sigma n) =
        Nat.fib (idx (sigma n) + 1) + swap89 (sigma n - Nat.fib (idx (sigma n) + 1)) := by
      conv_lhs => rw [sigma]
      simp only [hne, ↓reduceIte]
    rw [h1, hidx, hsub, swap89_involutive]
    omega

private lemma second_admissible :
    ∃ c : ℕ → ℕ, Function.Bijective c ∧ c ≠ permutation ∧
      ∃ d : ℕ → ℕ, Function.Bijective d ∧ ∀ n : ℕ, (d n : ℤ) = transform c n := by
  refine ⟨fun n => permutation (swap89 n), perm_bijective.comp swap89_involutive.bijective, ?_,
    fun n => permutation (sigma n), perm_bijective.comp sigma_involutive.bijective, ?_⟩
  · intro heq
    have h := perm_bijective.1 (congrFun heq 8)
    exact (by decide : swap89 8≠8) h
  · intro n
    by_cases hn : n = 0
    · subst hn
      simp [sigma, permutation_zero, transform]
    · obtain ⟨hne, hidx, hsub⟩ := sigma_props hn
      dsimp only
      conv_lhs => rw [permutation]
      conv_rhs => rw [transform]
      simp only [hne, hn, ↓reduceDIte, ↓reduceIte, hidx, hsub]
      set k := idx n
      set r := Nat.fib (k + 1)
      set s := n - r
      have hsw0 : (swap89 s = 0) ↔ (s = 0) := swap89_eq_zero_iff s
      have hsw_idx : idx (swap89 s) = idx s := idx_swap89 s
      have hsw_aux : auxiliary (swap89 s) = auxiliary s := aux_swap89 s
      have hle : auxiliary (swap89 s) ≤ permutation (swap89 s) := (size (swap89 s)).2
      rw [hsw_aux] at hle
      rw [hsw_idx, hsw_aux]
      have hcast_v : ((permutation (swap89 s) - auxiliary s : ℕ) : ℤ) =
          (permutation (swap89 s) : ℤ) - (auxiliary s : ℤ) := Nat.cast_sub hle
      by_cases hs0 : s = 0
      · have hsws0 : swap89 s = 0 := hsw0.mpr hs0
        rw [hsws0, hs0]
        simp
      · have hsws0 : swap89 s ≠ 0 := fun h => hs0 (hsw0.mp h)
        simp only [hs0, hsws0, ↓reduceIte]
        split_ifs <;> push_cast [hcast_v] <;> omega

end FibDual

theorem OMA.solution : type_of% @OMA.S_mo_444762.main :=
  ⟨FibDual.perm_bijective, FibDual.second_admissible⟩
