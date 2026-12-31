import OMAReductions.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2

/- For the all-star branch of @Deldor14, count free incidences exactly.
Every high free-degree vertex witnesses a forced pair. Keep global
optimality throughout, since bounded local exchanges need not suffice. -/
namespace OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2_H1_R1
open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament Finset

/-- Balance excess free degree against slack for even order. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V), IsTournament G →
    let T := fun U : Finset V =>
      ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U
    let Pack := fun P : Finset (Finset V) => (∀ u ∈ P, T u) ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1
    ∀ P : Finset (Finset V), Pack P → (∀ Q, Pack Q → Q.card ≤ P.card) →
    let F := fun t u : Finset V => T u ∧ ∀ w ∈ P.erase t, (u ∩ w).card ≤ 1
    (∀ t ∈ P, ∃ e : Finset V, e.card = 2 ∧ ∀ u, F t u → e ⊆ u) →
    let U := fun x : V => (univ.erase x) \ ((P.filter fun t => x ∈ t).biUnion fun t => t.erase x)
    Fintype.card V % 2 = 0 → (∀ x, (U x).card % 2 = 1) →
    (∃ x, 3 ≤ (U x).card) →
    (∀ x, 3 ≤ (U x).card → ∃ a ∈ U x, ∃ b ∈ U x, a ≠ b ∧
      ∃ t ∈ P, F t {x,a,b} ∧ ∀ u, F t u → a ∈ u ∧ b ∈ u) →
    (∑ x, ((U x).card - 2)) ≤ ∑ x, (2 - (U x).card)

/-- Balance excess free degree against slack for odd order. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V), IsTournament G →
    let T := fun U : Finset V =>
      ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U
    let Pack := fun P : Finset (Finset V) => (∀ u ∈ P, T u) ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1
    ∀ P : Finset (Finset V), Pack P → (∀ Q, Pack Q → Q.card ≤ P.card) →
    let F := fun t u : Finset V => T u ∧ ∀ w ∈ P.erase t, (u ∩ w).card ≤ 1
    (∀ t ∈ P, ∃ e : Finset V, e.card = 2 ∧ ∀ u, F t u → e ⊆ u) →
    let U := fun x : V => (univ.erase x) \ ((P.filter fun t => x ∈ t).biUnion fun t => t.erase x)
    Fintype.card V % 2 = 1 → (∀ x, (U x).card % 2 = 0) →
    (∃ x, 3 ≤ (U x).card) →
    (∀ x, 3 ≤ (U x).card → ∃ a ∈ U x, ∃ b ∈ U x, a ≠ b ∧
      ∃ t ∈ P, F t {x,a,b} ∧ ∀ u, F t u → a ∈ u ∧ b ∈ u) →
    (∑ x, ((U x).card - 2)) ≤ ∑ x, (2 - (U x).card)

theorem main : H1 → H2 → OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2.H1 := by
  classical
  intro h₁ h₂ V _ _ G hg
  let T := fun U : Finset V =>
    ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U
  have sz (u) (hu : T u) : u.card = 3 := by
    obtain ⟨⟨a,b,c⟩, ⟨h,k,l⟩, rfl⟩ := hu
    exact card_eq_three.mpr ⟨a,b,c,fun e => hg.1 b (e ▸ (h : G.Adj a b)),
      fun e => hg.1 c (e ▸ (l : G.Adj a c)),fun e => hg.1 c (e ▸ (k : G.Adj b c)),rfl⟩
  intro _ _ P ok opt _ _ star
  let F := fun t u : Finset V => T u ∧ ∀ w ∈ P.erase t, (u ∩ w).card ≤ 1
  let A := fun x : V => P.filter fun t => x ∈ t
  let B := fun x : V => (A x).biUnion fun t => t.erase x
  let U := fun x : V => (univ.erase x) \ B x
  have localCount (x) : (U x).card + 1 + 2 * (A x).card = Fintype.card V := by
    have dis : (A x : Set (Finset V)).PairwiseDisjoint (fun t => t.erase x) := by
      intro t ht u hu ne
      obtain ⟨pt,xt⟩ := mem_filter.mp ht
      obtain ⟨pu,xu⟩ := mem_filter.mp hu
      apply disjoint_left.mpr
      intro y yt yu
      exact (mem_erase.mp yt).1 (card_le_one_iff.mp (ok.2 t pt u pu ne)
        (mem_inter.mpr ⟨mem_of_mem_erase yt,mem_of_mem_erase yu⟩) (mem_inter.mpr ⟨xt,xu⟩))
    have count : (B x).card = 2 * (A x).card := by
      unfold B
      rw [card_biUnion dis]
      calc
        _ = ∑ _t ∈ A x, (2 : ℕ) := by
          apply sum_congr rfl
          intro t ht
          obtain ⟨pt,xt⟩ := mem_filter.mp ht
          rw [card_erase_of_mem xt,sz _ (ok.1 t pt)]
        _ = _ := by simp [mul_comm]
    have sub : B x ⊆ univ.erase x := by
      intro y hy
      obtain ⟨t,_,yt⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp yt).1,mem_univ _⟩
    have cap := card_le_card sub
    have num := card_erase_add_one (mem_univ x)
    rw [card_univ] at num
    unfold U
    rw [card_sdiff_of_subset sub]
    omega
  have total : (∑ x, (A x).card) = P.card * 3 := by
    calc
      _ = ∑ x : V, ∑ t ∈ P, if x ∈ t then 1 else (0 : ℕ) := by
        simp [A,sum_boole]
      _ = ∑ t ∈ P, (3 : ℕ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t ht
        simpa [sum_boole] using sz t (ok.1 t ht)
      _ = _ := by simp
  have forced : ∀ x, 3 ≤ (U x).card → ∃ a ∈ U x, ∃ b ∈ U x, a ≠ b ∧
      ∃ t ∈ P, F t {x,a,b} ∧ ∀ u, F t u → a ∈ u ∧ b ∈ u := by
    intro x hx
    have free (a) (ha : a ∈ U x) : a ≠ x ∧ ∀ t ∈ P, x ∈ t → a ∉ t := by
      obtain ⟨h,nh⟩ := mem_sdiff.mp ha
      have ne := (mem_erase.mp h).1
      exact ⟨ne,fun t ht xt at' => nh (mem_biUnion.mpr
        ⟨t,mem_filter.mpr ⟨ht,xt⟩,mem_erase.mpr ⟨ne,at'⟩⟩)⟩
    have pair : ∃ a ∈ U x, ∃ b ∈ U x, a ≠ b ∧ T {x,a,b} := by
      have cnt := card_filter_add_card_filter_not (s := U x) (fun y => G.Adj x y)
      have orient (a b) (h : a ≠ b) : G.Adj a b ∨ G.Adj b a :=
        or_iff_not_imp_right.mpr (hg.2 a b h).mpr
      by_cases hi : 1 < ((U x).filter fun y => G.Adj x y).card
      · obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp hi
        obtain ⟨ua,xa⟩ := mem_filter.mp ha
        obtain ⟨ub,xb⟩ := mem_filter.mp hb
        refine ⟨a,ua,b,ub,ab,?_⟩
        rcases orient a b ab with f|f
        · exact ⟨(x,a,b),⟨xa,f,xb⟩,rfl⟩
        · exact ⟨(x,b,a),⟨xb,f,xa⟩,by ext; simp; tauto⟩
      have lo : 1 < ((U x).filter fun y => ¬ G.Adj x y).card := by omega
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp lo
      obtain ⟨ua,xa⟩ := mem_filter.mp ha
      obtain ⟨ub,xb⟩ := mem_filter.mp hb
      have ax := (hg.2 a x (free a ua).1).mpr xa
      have bx := (hg.2 b x (free b ub).1).mpr xb
      refine ⟨a,ua,b,ub,ab,?_⟩
      rcases orient a b ab with f|f
      · exact ⟨(a,b,x),⟨f,bx,ax⟩,by ext; simp; tauto⟩
      · exact ⟨(b,a,x),⟨f,ax,bx⟩,by ext; simp; tauto⟩
    obtain ⟨a,ua,b,ub,ab,good⟩ := pair
    let s : Finset V := {x,a,b}
    have hit (w) (hw : w ∈ P) (big : 1 < (s ∩ w).card) : x ∉ w ∧ a ∈ w ∧ b ∈ w := by
      have nx : x ∉ w := by
        intro xw
        have na := (free a ua).2 w hw xw
        have nb := (free b ub).2 w hw xw
        have sub : s ∩ w ⊆ {x} := by
          intro y hy
          obtain ⟨h,yw⟩ := mem_inter.mp hy
          simp only [s,mem_insert,mem_singleton] at h ⊢
          rcases h with rfl|rfl|rfl <;> first | rfl | contradiction
        exact (not_lt_of_ge ((card_le_card sub).trans (by simp))) big
      have sub : s ∩ w ⊆ ({a,b} : Finset V) := by
        rw [show s = insert x {a,b} from rfl,insert_inter_of_notMem nx]
        exact inter_subset_left
      have rev := (eq_of_subset_of_card_le sub (by rw [card_pair ab]; omega)).symm
      have both : ({a,b} : Finset V) ⊆ w := by rw [rev]; exact inter_subset_right
      exact ⟨nx,both (by simp),both (by simp)⟩
    obtain ⟨t,pt,large⟩ : ∃ t ∈ P, 1 < (s ∩ t).card := by
      by_contra! small
      have out : s ∉ P := fun h => by
        have e := small s h
        rw [inter_self,sz s good] at e
        omega
      have lim := opt (insert s P) ⟨by
        intro t ht
        rcases mem_insert.mp ht with rfl|ht
        · exact good
        · exact ok.1 t ht,by
        intro u hu v hv ne
        rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
        · contradiction
        · exact small _ hv
        · rw [inter_comm]; exact small _ hu
        · exact ok.2 _ hu _ hv ne⟩
      rw [card_insert_of_notMem out] at lim
      omega
    obtain ⟨nt,at',bt⟩ := hit t pt large
    have fs : F t s := by
      refine ⟨good,?_⟩
      intro w hw
      obtain ⟨ne,pw⟩ := mem_erase.mp hw
      by_contra! h
      obtain ⟨_,aw,bw⟩ := hit w pw h
      exact ab (card_le_one_iff.mp (ok.2 _ pw _ pt ne)
        (mem_inter.mpr ⟨aw,at'⟩) (mem_inter.mpr ⟨bw,bt⟩))
    obtain ⟨e,ec,all⟩ := star t pt
    have et := all t ⟨ok.1 t pt,fun w hw =>
      ok.2 _ pt _ (mem_of_mem_erase hw) (mem_erase.mp hw).1.symm⟩
    have es : e ⊆ ({a,b} : Finset V) := by
      intro y hy
      exact (mem_insert.mp (all s fs hy)).resolve_left (fun eq => nt (eq ▸ et hy))
    have ee := eq_of_subset_of_card_le es (by rw [card_pair ab,ec])
    refine ⟨a,ua,b,ub,ab,t,pt,fs,fun u hu => ?_⟩
    have take := all u hu
    rw [ee] at take
    exact ⟨take (by simp),take (by simp)⟩
  have budget : (∑ x, ((U x).card - 2)) ≤ ∑ x, (2 - (U x).card) := by
    by_cases high : ∃ x, 3 ≤ (U x).card
    · by_cases par : Fintype.card V % 2 = 0
      · have hp (x : V) : (U x).card % 2 = 1 := by have := localCount x; omega
        exact h₁ V G hg P ok opt star par hp high forced
      · have hp (x : V) : (U x).card % 2 = 0 := by have := localCount x; omega
        exact h₂ V G hg P ok opt star (by omega) hp high forced
    push Not at high
    exact sum_le_sum fun x _ => by have := high x; omega
  have bal (x : V) : (U x).card + (2 - (U x).card) = 2 + ((U x).card - 2) := by omega
  have a := sum_congr (rfl : (univ : Finset V) = univ) (fun x _ => bal x)
  have b := sum_congr (rfl : (univ : Finset V) = univ) (fun x _ => localCount x)
  simp only [sum_add_distrib,← mul_sum,total,sum_const,card_univ,smul_eq_mul,mul_one] at a b
  omega

end OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2_H1_R1


