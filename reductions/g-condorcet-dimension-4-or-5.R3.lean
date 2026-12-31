import OMAStatements.S_g_condorcet_dimension_4_or_5
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

-- Credit: @mikkolaaks0
-- Source: https://hexagonmath.org/2611.00898
-- Uses the formulation by @thatoneguy006.

/-!
# Structure of minimum-electorate obstructions

Take the least possible number of voters for a fixed number of candidates.
It is even. For any nonempty proper group of voters U there is a four-set
whose blockers B satisfy 2|B| + |U| < n + 2|B ∩ U|. In particular every
pair of voters is simultaneously covered by ALL blockers of some four-set,
and all these blockers have exactly half the votes.

Next choose the profile maximizing the total rank of candidate c. Moving
c down one place on any ballot creates a winning committee, necessarily
of size four. In the old profile c is the only blocker of that committee,
the candidate passed is in it and exactly half the ballots support c.

The remaining cases distinguish pair coverage by these unique-blocker
committees from a pair requiring a committee with multiple blockers.
The proofs below do not assume any computational bounds on elections.
-/

namespace OMA.R_g_condorcet_dimension_4_or_5_R3

open Finset OMA.S_g_condorcet_dimension_4_or_5

/-- Apply minimality of the electorate to a retained set of voters. -/
private lemma subprofile {n m : ℕ} (P : Fin n → (Fin m ≃ Fin m))
    (small : ∀ k, 0 < k → k < n → ∀ R : Fin k → (Fin m ≃ Fin m),
      ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning R S)
    (T : Finset (Fin n)) (pos : 0 < T.card) (lt : T.card < n) :
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧
      ∀ a ∉ S, 2 * (T.filter fun v => ∀ s ∈ S, P v a < P v s).card < T.card := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f := fun i : Fin T.card => (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have img : univ.image f = T := by
    ext v
    exact mem_image.trans ⟨fun ⟨i,_,h⟩ => h ▸ (e i).property,fun hv =>
      ⟨e.symm ⟨v,hv⟩,mem_univ _,by simp [f]⟩⟩
  obtain ⟨S,hs,w⟩ := small _ pos lt (fun i => P (f i))
  refine ⟨S,hs,fun a ha => ?_⟩
  have same (p : Fin n → Prop) [DecidablePred p] :
      (T.filter p).card = (univ.filter fun i => p (f i)).card := by
    conv_lhs => rw [← img,filter_image,card_image_of_injective _ inj]
  rw [same]
  exact w a ha

/-- A winning set remains winning if enlarged. -/
private lemma extend_win {n m : ℕ} (P : Fin n → (Fin m ≃ Fin m))
    (T : Finset (Fin n)) (hm : 4 ≤ m) (S : Finset (Fin m)) (hs : S.card ≤ 4)
    (w : ∀ a ∉ S, 2 * (T.filter fun v => ∀ s ∈ S, P v a < P v s).card < T.card) :
    ∃ R : Finset (Fin m), R.card = 4 ∧
      ∀ a ∉ R, 2 * (T.filter fun v => ∀ s ∈ R, P v a < P v s).card < T.card := by
  obtain ⟨R,hSR,_,hr⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simpa using hm)
  refine ⟨R,hr,fun a ha => ?_⟩
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_le_card ?_))
    (w a (fun h => ha (hSR h)))
  intro v hv
  obtain ⟨h,h'⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h,fun s hs => h' s (hSR hs)⟩

private lemma first_place (n m : ℕ) (hm : 0 < m)
    (P : Fin n → (Fin m ≃ Fin m)) (hn : 0 < n) (le : n ≤ 4) :
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning P S := by
  let winner := fun i => (P i).symm ⟨0,hm⟩
  refine ⟨univ.image winner,card_image_le.trans (by simpa using le),?_⟩
  intro a _
  have none : (univ.filter fun u => ∀ s ∈ univ.image winner, P u a < P u s) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    have h := (mem_filter.mp hu).2 (winner u) (mem_image_of_mem winner (mem_univ _))
    simp [winner] at h
    exact Nat.not_lt_zero (P u a).val h
  rw [none,card_empty,mul_zero]
  exact hn

/-- Every deletion exposes a committee. Every blocker of that committee
in the full electorate is supported by a strict majority of deleted voters. -/
private lemma deletion {n m : ℕ} (P : Fin n → (Fin m ≃ Fin m))
    (small : ∀ k, 0 < k → k < n → ∀ R : Fin k → (Fin m ≃ Fin m),
      ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning R S)
    (hm : 4 ≤ m) (U : Finset (Fin n)) (pos : 0 < U.card) (lt : U.card < n) :
    ∃ S : Finset (Fin m), S.card = 4 ∧
      ∀ a ∉ S,
        let B := univ.filter fun v => ∀ s ∈ S, P v a < P v s
        2*B.card+U.card < n+2*(B ∩ U).card := by
  let T : Finset (Fin n) := univ \ U
  have size : T.card = n-U.card := by simp [T,card_sdiff_of_subset]
  obtain ⟨R,hr,w⟩ := subprofile P small T (by omega) (by omega)
  obtain ⟨S,hs,win⟩ := extend_win P T hm R hr w
  refine ⟨S,hs,?_⟩
  intro a ha B
  have eq : B \ U = T.filter (fun v => ∀ s ∈ S, P v a < P v s) := by
    ext v
    simp [B,T,and_comm]
  have count := card_sdiff_add_card_inter B U
  rw [eq] at count
  have := win a ha
  omega

private lemma pairs {n m : ℕ} (P : Fin n → (Fin m ≃ Fin m)) (hn : 4 < n)
    (small : ∀ k, 0 < k → k < n → ∀ R : Fin k → (Fin m ≃ Fin m),
      ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning R S)
    (hm : 4 ≤ m) (he : n%2=0) (u v : Fin n) (ne : u ≠ v) :
    ∃ S : Finset (Fin m), S.card = 4 ∧
      ∀ a ∉ S,
        let B := univ.filter fun i => ∀ s ∈ S, P i a < P i s
        n ≤ 2*B.card → 2*B.card = n ∧ u ∈ B ∧ v ∈ B := by
  have size := card_pair ne
  obtain ⟨S,hs,win⟩ := deletion P small hm {u,v} (by omega) (by omega)
  refine ⟨S,hs,?_⟩
  intro a ha B hb
  have d : 2*B.card+({u,v}:Finset (Fin n)).card < n+2*(B ∩ {u,v}).card := win a ha
  have sub : B ∩ {u,v} ⊆ ({u,v} : Finset (Fin n)) := inter_subset_right
  have := card_le_card sub
  have all := eq_of_subset_of_card_le sub (by omega)
  have mem : ({u,v}:Finset (Fin n)) ⊆ B := by rw [← all]; exact inter_subset_left
  exact ⟨by omega,mem (by simp),mem (by simp)⟩


-- Only the pair of adjacent ranks can lose its strict ordering.
private lemma lostPair {m : ℕ} {c d x y : Fin m} (h : d.val = c.val + 1)
    (hxy : x < y) (hlost : ¬ Equiv.swap c d x < Equiv.swap c d y) :
    x = c ∧ y = d := by
  simp only [Equiv.swap_apply_def] at hlost
  split_ifs at hlost <;> omega

lemma promote (n m : ℕ) (_hn : 0 < n) (he : n % 2 = 0) (c : Fin m)
    (P : Fin n → (Fin m ≃ Fin m))
    (bad : ∀ S : Finset (Fin m), S.card ≤ 4 → ¬ winning P S) :
    ∃ Q : Fin n → (Fin m ≃ Fin m),
      (∀ S : Finset (Fin m), S.card ≤ 4 → ¬ winning Q S) ∧
      ∀ (v : Fin n) (d : Fin m), (Q v d).val = (Q v c).val + 1 →
        ∃ S : Finset (Fin m), S.card = 4 ∧ d ∈ S ∧ c ∉ S ∧
          (∀ s ∈ S, Q v c < Q v s) ∧
          2 * (univ.filter fun u => ∀ s ∈ S, Q u c < Q u s).card = n ∧
          ∀ a ∉ S, n ≤ 2 * (univ.filter fun u => ∀ s ∈ S, Q u a < Q u s).card → a = c := by
  classical
  let F := univ.filter fun Q : Fin n → (Fin m ≃ Fin m) =>
    ∀ S : Finset (Fin m), S.card ≤ 4 → ¬ winning Q S
  have hP : P ∈ F := mem_filter.mpr ⟨mem_univ _, bad⟩
  obtain ⟨Q, hQ, hmax⟩ := F.exists_max_image (fun Q => ∑ v, (Q v c).val) ⟨P, hP⟩
  have hbad : ∀ S : Finset (Fin m), S.card ≤ 4 → ¬ winning Q S := (mem_filter.mp hQ).2
  refine ⟨Q, hbad, ?_⟩
  intro v d hadj
  let R : Fin n → (Fin m ≃ Fin m) := fun u =>
    if u = v then (Q v).trans (Equiv.swap (Q v c) (Q v d)) else Q u
  -- The swap strictly raises the objective, so the new profile has a winning set.
  have hw : ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning R S := by
    by_contra h
    have hR : R ∈ F := mem_filter.mpr ⟨mem_univ _, fun S hs hwin => h ⟨S, hs, hwin⟩⟩
    have hv : (Q v c).val < (R v c).val := by
      simpa [R] using (show (Q v c).val < (Q v d).val by omega)
    apply (not_lt_of_ge (hmax R hR))
    refine Finset.sum_lt_sum ?_ ⟨v, mem_univ _, hv⟩
    intro u _
    by_cases huv : u = v
    · subst u
      exact hv.le
    · simp [R, huv]
  obtain ⟨S, hS, win⟩ := hw
  let B := fun (T : Fin n → (Fin m ≃ Fin m)) (a : Fin m) =>
    univ.filter fun u => ∀ s ∈ S, T u a < T u s
  -- Each former blocker has lost a supporter. That voter must be v.
  have lost (a : Fin m) (ha : a ∉ S) (hb : n ≤ 2 * (B Q a).card) :
      a = c ∧ d ∈ S ∧ v ∈ B Q a := by
    have hlt : 2 * (B R a).card < n := win a ha
    have hns : ¬ B Q a ⊆ B R a := fun h =>
      (not_lt_of_ge (hb.trans (Nat.mul_le_mul_left 2 (card_le_card h)))) hlt
    obtain ⟨u, hu, hu'⟩ := Finset.not_subset.mp hns
    have huv : u = v := by
      by_contra hne
      apply hu'
      exact mem_filter.mpr ⟨mem_univ _, fun s hs => by
        simpa [R, hne] using (mem_filter.mp hu).2 s hs⟩
    subst u
    have hfail : ¬ ∀ s ∈ S, R v a < R v s :=
      fun h => hu' (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨s, hs, hnlt⟩ := not_forall₂.mp hfail
    have hcomp : ¬ Equiv.swap (Q v c) (Q v d) (Q v a) <
        Equiv.swap (Q v c) (Q v d) (Q v s) := by
      simpa [R] using hnlt
    obtain ⟨hac, hsd⟩ := lostPair hadj ((mem_filter.mp hu).2 s hs) hcomp
    exact ⟨(Q v).injective hac, (Q v).injective hsd ▸ hs, hu⟩
  have unique (a : Fin m) (ha : a ∉ S) (hb : n ≤ 2 * (B Q a).card) : a = c :=
    (lost a ha hb).1
  have hnot := hbad S hS
  unfold winning at hnot
  obtain ⟨a, ha, hna⟩ := not_forall₂.mp hnot
  have hb : n ≤ 2 * (B Q a).card := le_of_not_gt hna
  obtain ⟨hac, hd, hv⟩ := lost a ha hb
  subst a
  refine ⟨S, ?_, hd, ha, (mem_filter.mp hv).2, ?_, unique⟩
  · -- A smaller S would win after inserting its unique blocker.
    by_contra hne
    apply hbad (insert c S) (by have := card_insert_le c S; omega)
    intro x hx
    have hxc : x ≠ c := fun h => hx (mem_insert.mpr (Or.inl h))
    have hxS : x ∉ S := fun h => hx (mem_insert_of_mem h)
    apply lt_of_not_ge
    intro hblock
    apply hxc
    apply unique x hxS
    refine hblock.trans (Nat.mul_le_mul_left 2 (card_le_card ?_))
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, fun s hs =>
      (mem_filter.mp hu).2 s (mem_insert_of_mem hs)⟩
  · -- Only one supporter can disappear, and n is even.
    have hsub : B Q c ⊆ insert v (B R c) := by
      intro u hu
      by_cases huv : u = v
      · exact mem_insert.mpr (Or.inl huv)
      · apply mem_insert_of_mem
        exact mem_filter.mpr ⟨mem_univ _, fun s hs => by
          simpa [R, huv] using (mem_filter.mp hu).2 s hs⟩
    have hcount := (card_le_card hsub).trans (card_insert_le v (B R c))
    have hlt : 2 * (B R c).card < n := win c ha
    change 2 * (B Q c).card = n
    omega


private lemma obstruction {n m : ℕ} (P : Fin n → (Fin m ≃ Fin m))
    (bad : ∀ S : Finset (Fin m), S.card ≤ 4 → ¬ winning P S)
    (S : Finset (Fin m)) (h : S.card ≤ 4) :
    ∃ a ∉ S, n ≤ 2 * (univ.filter fun v => ∀ s ∈ S, P v a < P v s).card := by
  by_contra fail
  apply bad S h
  exact fun a ha => lt_of_not_ge fun hx => fail ⟨a,ha,hx⟩

private lemma even_min {n m : ℕ} (P : Fin n → (Fin m ≃ Fin m)) (hn : 4 < n)
    (hm : 4 ≤ m) (bad : ∀ S : Finset (Fin m), S.card ≤ 4 → ¬ winning P S)
    (small : ∀ k, 0 < k → k < n → ∀ R : Fin k → (Fin m ≃ Fin m),
      ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning R S) : n%2=0 := by
  let v : Fin n := ⟨0,by omega⟩
  have one : ({v}:Finset (Fin n)).card = 1 := card_singleton _
  obtain ⟨S,hs,win⟩ := deletion P small hm {v} (by omega) (by omega)
  obtain ⟨a,ha,hb⟩ := obstruction P bad S hs.le
  let B := univ.filter fun u => ∀ s ∈ S, P u a < P u s
  change n ≤ 2*B.card at hb
  have d : 2*B.card+({v}:Finset (Fin n)).card < n+2*(B ∩ {v}).card := win a ha
  have h := card_le_card (show B ∩ {v} ⊆ ({v}:Finset (Fin n)) from inter_subset_right)
  omega

/-- Every pair has a certificate with a unique blocker. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (Q : Fin n → (Fin m ≃ Fin m)) (c : Fin m), 4 < n → 4 < m → n%2=0 →
    let B := fun (S : Finset (Fin m)) (a : Fin m) =>
      univ.filter fun i => ∀ s ∈ S, Q i a < Q i s
    let cover := fun (u v : Fin n) (S : Finset (Fin m)) =>
      ∀ a ∉ S, n ≤ 2*(B S a).card → 2*(B S a).card = n ∧ u ∈ B S a ∧ v ∈ B S a
    (∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a ∉ S, n ≤ 2*(B S a).card) →
    (∀ U : Finset (Fin n), 0 < U.card → U.card < n →
      ∃ S : Finset (Fin m), S.card = 4 ∧
        ∀ a ∉ S, 2*(B S a).card+U.card < n+2*(B S a ∩ U).card) →
    (∀ (v : Fin n) (d : Fin m), (Q v d).val = (Q v c).val + 1 →
      ∃ S : Finset (Fin m), S.card = 4 ∧ d ∈ S ∧ c ∉ S ∧ v ∈ B S c ∧
        2*(B S c).card = n ∧ ∀ a ∉ S, n ≤ 2*(B S a).card → a = c) →
    (∀ u v : Fin n, u ≠ v → ∃ S : Finset (Fin m), S.card = 4 ∧ cover u v S ∧
      ∃ a ∉ S, n ≤ 2*(B S a).card ∧ ∀ b ∉ S, n ≤ 2*(B S b).card → b = a) → False

/-- Some pair needs multiple tied blockers on every covering committee. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (Q : Fin n → (Fin m ≃ Fin m)) (c : Fin m), 4 < n → 4 < m → n%2=0 →
    let B := fun (S : Finset (Fin m)) (a : Fin m) =>
      univ.filter fun i => ∀ s ∈ S, Q i a < Q i s
    let cover := fun (u v : Fin n) (S : Finset (Fin m)) =>
      ∀ a ∉ S, n ≤ 2*(B S a).card → 2*(B S a).card = n ∧ u ∈ B S a ∧ v ∈ B S a
    (∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a ∉ S, n ≤ 2*(B S a).card) →
    (∀ U : Finset (Fin n), 0 < U.card → U.card < n →
      ∃ S : Finset (Fin m), S.card = 4 ∧
        ∀ a ∉ S, 2*(B S a).card+U.card < n+2*(B S a ∩ U).card) →
    (∀ (v : Fin n) (d : Fin m), (Q v d).val = (Q v c).val + 1 →
      ∃ S : Finset (Fin m), S.card = 4 ∧ d ∈ S ∧ c ∉ S ∧ v ∈ B S c ∧
        2*(B S c).card = n ∧ ∀ a ∉ S, n ≤ 2*(B S a).card → a = c) →
    (∀ u v : Fin n, u ≠ v → ∃ S : Finset (Fin m), S.card = 4 ∧ cover u v S) →
    (∃ u v : Fin n, u ≠ v ∧ ∀ S : Finset (Fin m), S.card = 4 → cover u v S →
      ∃ a ∉ S, ∃ b ∉ S, a ≠ b ∧ 2*(B S a).card = n ∧ 2*(B S b).card = n) → False

theorem main : H1 → H2 → type_of% @OMA.S_g_condorcet_dimension_4_or_5.main := by
  classical
  intro single multiple N m P hp
  by_cases low : m ≤ 4
  · exact ⟨univ,by simpa using low,fun _ ha => (ha (mem_univ _)).elim⟩
  by_contra fail
  let bad := fun (k : ℕ) (R : Fin k → (Fin m ≃ Fin m)) =>
    ∀ S : Finset (Fin m), S.card ≤ 4 → ¬ winning R S
  have ex : ∃ k, 0 < k ∧ ∃ R : Fin k → (Fin m ≃ Fin m), bad k R :=
    ⟨N,hp,P,fun S hs h => fail ⟨S,hs,h⟩⟩
  let n := Nat.find ex
  obtain ⟨pos,R,hr⟩ := Nat.find_spec ex
  change 0 < n at pos
  have small : ∀ k, 0 < k → k < n → ∀ T : Fin k → (Fin m ≃ Fin m),
      ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning T S := by
    intro k hk lt T
    by_contra F
    exact Nat.find_min ex lt ⟨hk,T,fun S hs w => F ⟨S,hs,w⟩⟩
  have hn : 4 < n := by
    by_contra! h
    obtain ⟨S,hs,w⟩ := first_place n m (by omega) R pos h
    exact hr S hs w
  have he := even_min R hn (by omega) hr small
  let c : Fin m := ⟨0,by omega⟩
  obtain ⟨Q,hq,adj⟩ := promote n m pos he c R hr
  have lost := deletion Q small (by omega)
  have hits := pairs Q hn small (by omega) he
  have newadj (v : Fin n) (d : Fin m) (h : (Q v d).val = (Q v c).val + 1) :
      ∃ S : Finset (Fin m), S.card = 4 ∧ d ∈ S ∧ c ∉ S ∧
        v ∈ (univ.filter fun i => ∀ s ∈ S, Q i c < Q i s) ∧
        2 * (univ.filter fun i => ∀ s ∈ S, Q i c < Q i s).card = n ∧
          ∀ a ∉ S, n ≤ 2 * (univ.filter fun i => ∀ s ∈ S, Q i a < Q i s).card → a = c := by
    obtain ⟨S,size,hd,hc,vote,eq,unique⟩ := adj v d h
    exact ⟨S,size,hd,hc,mem_filter.mpr ⟨mem_univ _,vote⟩,eq,unique⟩
  let B := fun (S : Finset (Fin m)) (a : Fin m) =>
    univ.filter fun i => ∀ s ∈ S, Q i a < Q i s
  let cover := fun (u v : Fin n) (S : Finset (Fin m)) =>
    ∀ a ∉ S, n ≤ 2*(B S a).card → 2*(B S a).card = n ∧ u ∈ B S a ∧ v ∈ B S a
  by_cases uniq : ∀ u v : Fin n, u ≠ v → ∃ S : Finset (Fin m), S.card = 4 ∧ cover u v S ∧
      ∃ a ∉ S, n ≤ 2*(B S a).card ∧ ∀ b ∉ S, n ≤ 2*(B S b).card → b = a
  · exact single n m Q c hn (by omega) he (obstruction Q hq) lost newadj uniq
  apply multiple n m Q c hn (by omega) he (obstruction Q hq) lost newadj hits
  obtain ⟨u,h⟩ := not_forall.mp uniq
  obtain ⟨v,h⟩ := not_forall.mp h
  obtain ⟨ne,noOne⟩ := Classical.not_imp.mp h
  refine ⟨u,v,ne,?_⟩
  intro S hs both
  obtain ⟨a,ha,hb⟩ := obstruction Q hq S hs.le
  have other : ∃ b ∉ S, n ≤ 2*(B S b).card ∧ b ≠ a := by
    by_contra h
    exact noOne ⟨S,hs,both,a,ha,hb,fun b hbs block => by
      by_contra e
      exact h ⟨b,hbs,block,e⟩⟩
  obtain ⟨b,hbs,block,ne'⟩ := other
  exact ⟨a,ha,b,hbs,ne'.symm,(both a ha hb).1,(both b hbs block).1⟩

end OMA.R_g_condorcet_dimension_4_or_5_R3
