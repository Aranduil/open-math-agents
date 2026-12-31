import OMAReductions.R_restricted_chase_termination_guarded_multihead_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2

open OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2

/-! Local PTA definitions matching H2's raw tuple type -/

structure PTA where
  arity : ℕ
  states : ℕ
  init : List ℕ
  prio : List ℕ
  trans : List (ℕ × ℕ × ℕ × ℕ)

def PTA.toTuple (A : PTA) : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ) :=
  (A.arity, A.states, A.init, A.prio, A.trans)

def PTA.ofTuple (t : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) : PTA :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

def PTA.equivTuple : PTA ≃ ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ) where
  toFun := PTA.toTuple
  invFun := PTA.ofTuple
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _⟩ => rfl

instance : Primcodable PTA := Primcodable.ofEquiv _ PTA.equivTuple

def treePath (dir : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => treePath dir n ++ [dir n]

lemma treePath_eq_ofFn (dir : ℕ → Bool) (n : ℕ) :
    treePath dir n = List.ofFn (fun i : Fin n => dir i.val) := by
  induction n with
  | zero => simp [treePath]
  | succ m ih =>
    rw [treePath, ih, List.ofFn_succ', List.concat_eq_append]; rfl

def ParityGood (p : ℕ → ℕ) : Prop :=
  ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)

def PTA.Accepts (A : PTA) (τ : List Bool → ℕ) : Prop :=
  ∃ ρ : List Bool → ℕ,
    ρ [] ∈ A.init ∧
    (∀ w, ρ w < A.states) ∧
    (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.trans) ∧
    (∀ dir : ℕ → Bool, ParityGood (fun n => A.prio.getD (ρ (treePath dir n)) 0))

/-! Part 1: Parity conditions on sequences with finite range -/

def ParityOdd (p : ℕ → ℕ) : Prop :=
  ∃ c, Odd c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)

def ParityWin (pl : Bool) (p : ℕ → ℕ) : Prop :=
  match pl with
  | false => ParityGood p
  | true => ParityOdd p

lemma parityWin_shift {pl : Bool} {p : ℕ → ℕ} (k : ℕ) :
    ParityWin pl (fun n => p (n + k)) ↔ ParityWin pl p := by
  have aux : ∀ (P : ℕ → Prop),
      (∃ c, P c ∧ (∀ N, ∃ n ≥ N, p (n + k) = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p (n + k))) ↔
      (∃ c, P c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)) := by
    intro P
    constructor
    · rintro ⟨c, hc, hinf, ⟨N, hge⟩⟩
      refine ⟨c, hc, fun M => ?_, ⟨N + k, fun m hm => ?_⟩⟩
      · obtain ⟨n, hn, heq⟩ := hinf M
        exact ⟨n + k, by omega, heq⟩
      · have := hge (m - k) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
    · rintro ⟨c, hc, hinf, ⟨N, hge⟩⟩
      refine ⟨c, hc, fun M => ?_, ⟨N, fun n hn => hge (n + k) (by omega)⟩⟩
      · obtain ⟨m, hm, heq⟩ := hinf (M + k)
        refine ⟨m - k, by omega, ?_⟩
        rwa [Nat.sub_add_cancel (by omega)]
  cases pl <;> exact aux _

lemma parityWin_not_both {p : ℕ → ℕ} (h0 : ParityWin false p) (h1 : ParityWin true p) : False := by
  obtain ⟨c0, he0, hinf0, N0, hge0⟩ := h0
  obtain ⟨c1, ho1, hinf1, N1, hge1⟩ := h1
  obtain ⟨n0, hn0, eq0⟩ := hinf0 N1
  have hle1 : c1 ≤ c0 := eq0 ▸ hge1 n0 hn0
  obtain ⟨n1, hn1, eq1⟩ := hinf1 N0
  have hle0 : c0 ≤ c1 := eq1 ▸ hge0 n1 hn1
  have heq : c0 = c1 := le_antisymm hle0 hle1
  rw [heq] at he0
  exact (Nat.not_even_iff_odd.mpr ho1) he0

lemma parity_of_finite_range {n : ℕ} (f : Fin n → ℕ) (seq : ℕ → Fin n) :
    ∃ c, (∀ N, ∃ k ≥ N, f (seq k) = c) ∧ (∃ N, ∀ k ≥ N, c ≤ f (seq k)) := by
  classical
  let infSet : Finset (Fin n) := Finset.univ.filter (fun v => ∀ N, ∃ k ≥ N, seq k = v)
  have hne : infSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hfin : ∀ v : Fin n, ∃ N, ∀ k ≥ N, seq k ≠ v := by
      intro v
      have hv : v ∉ infSet := by rw [hemp]; simp
      simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_exists, not_and] at hv
      exact hv
    choose B hB using hfin
    let M := Finset.univ.sup B
    have hM : seq M ≠ seq M := hB (seq M) M (Finset.le_sup (f := B) (Finset.mem_univ _))
    exact hM rfl
  let vals : Finset ℕ := infSet.image f
  have hvne : vals.Nonempty := hne.image f
  let c := vals.min' hvne
  have hc_mem : c ∈ vals := Finset.min'_mem vals hvne
  obtain ⟨v0, hv0, hv0eq⟩ := Finset.mem_image.mp hc_mem
  have hinf_c : ∀ N, ∃ k ≥ N, f (seq k) = c := by
    intro N
    simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv0
    obtain ⟨k, hk, heq⟩ := hv0 N
    exact ⟨k, hk, by rw [heq, hv0eq]⟩
  have hfin_out : ∀ v : Fin n, v ∉ infSet → ∃ N, ∀ k ≥ N, seq k ≠ v := by
    intro v hv
    simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_exists, not_and] at hv
    exact hv
  let B : Fin n → ℕ := fun v =>
    if hv : v ∉ infSet then Classical.choose (hfin_out v hv) else 0
  let M := Finset.univ.sup B
  refine ⟨c, hinf_c, M, fun k hk => ?_⟩
  have hmem : seq k ∈ infSet := by
    by_contra hnot
    have hle : B (seq k) ≤ M := Finset.le_sup (f := B) (Finset.mem_univ _)
    have hspec := Classical.choose_spec (hfin_out (seq k) hnot)
    have : B (seq k) = Classical.choose (hfin_out (seq k) hnot) := dif_pos hnot
    exact hspec k (by omega) rfl
  exact Finset.min'_le vals _ (Finset.mem_image.mpr ⟨seq k, hmem, rfl⟩)

lemma parityGood_iff_not_parityOdd {n : ℕ} (f : Fin n → ℕ) (seq : ℕ → Fin n) :
    ParityGood (fun k => f (seq k)) ↔ ¬ ParityOdd (fun k => f (seq k)) := by
  constructor
  · intro hg ho; exact parityWin_not_both hg ho
  · intro hno
    obtain ⟨c, hinf, hge⟩ := parity_of_finite_range f seq
    by_cases he : Even c
    · exact ⟨c, he, hinf, hge⟩
    · exact absurd ⟨c, Nat.not_even_iff_odd.mp he, hinf, hge⟩ hno

/-! Part 2: Finite 2-player parity games and Zielonka determinacy -/

structure PGame (n : ℕ) where
  owner : Fin n → Bool
  prio : Fin n → ℕ
  edge : Fin n → Fin n → Prop

def IsTotal {n : ℕ} (G : PGame n) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, ∃ u ∈ S, G.edge v u

def Consistent {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (σ : Fin n → Fin n) (π : ℕ → Fin n) : Prop :=
  (∀ k, π k ∈ S) ∧
  (∀ k, G.edge (π k) (π (k + 1))) ∧
  (∀ k, G.owner (π k) = pl → π (k + 1) = σ (π k))

def Wins {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (W : Finset (Fin n)) (σ : Fin n → Fin n) : Prop :=
  W ⊆ S ∧
  (∀ v ∈ W, G.owner v = pl → σ v ∈ W ∧ G.edge v (σ v)) ∧
  (∀ v ∈ W, G.owner v ≠ pl → ∀ u ∈ S, G.edge v u → u ∈ W) ∧
  (∀ π, π 0 ∈ W → Consistent G S pl σ π → ParityWin pl (fun k => G.prio (π k)))

lemma wins_stay {n : ℕ} {G : PGame n} {S W : Finset (Fin n)} {pl : Bool} {σ : Fin n → Fin n}
    (hw : Wins G S pl W σ) {π : ℕ → Fin n} (h0 : π 0 ∈ W) (hc : Consistent G S pl σ π) :
    ∀ k, π k ∈ W := by
  intro k
  induction k with
  | zero => exact h0
  | succ m ih =>
    by_cases ho : G.owner (π m) = pl
    · rw [hc.2.2 m ho]; exact (hw.2.1 (π m) ih ho).1
    · exact hw.2.2.1 (π m) ih ho (π (m + 1)) (hc.1 (m + 1)) (hc.2.1 m)

lemma wins_disjoint {n : ℕ} {G : PGame n} {S W₀ W₁ : Finset (Fin n)} {σ₀ σ₁ : Fin n → Fin n}
    (h0 : Wins G S false W₀ σ₀) (h1 : Wins G S true W₁ σ₁) :
    Disjoint W₀ W₁ := by
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  let π : ℕ → Fin n := Nat.rec v (fun _ u => if G.owner u = false then σ₀ u else σ₁ u)
  have hmem : ∀ k, π k ∈ W₀ ∧ π k ∈ W₁ := by
    intro k
    induction k with
    | zero => exact ⟨hv0, hv1⟩
    | succ m ih =>
      have hπs : π (m + 1) = if G.owner (π m) = false then σ₀ (π m) else σ₁ (π m) := rfl
      rw [hπs]
      by_cases ho : G.owner (π m) = false
      · rw [if_pos ho]
        have hstep := h0.2.1 (π m) ih.1 ho
        have ho1 : G.owner (π m) ≠ true := by simp [ho]
        exact ⟨hstep.1, h1.2.2.1 (π m) ih.2 ho1 (σ₀ (π m)) (h0.1 hstep.1) hstep.2⟩
      · rw [if_neg ho]
        have ho1 : G.owner (π m) = true := by cases h : G.owner (π m) <;> simp_all
        have hstep := h1.2.1 (π m) ih.2 ho1
        exact ⟨h0.2.2.1 (π m) ih.1 ho (σ₁ (π m)) (h1.1 hstep.1) hstep.2, hstep.1⟩
  have hedge : ∀ k, G.edge (π k) (π (k + 1)) := by
    intro k
    have hπs : π (k + 1) = if G.owner (π k) = false then σ₀ (π k) else σ₁ (π k) := rfl
    rw [hπs]
    by_cases ho : G.owner (π k) = false
    · rw [if_pos ho]; exact (h0.2.1 (π k) (hmem k).1 ho).2
    · rw [if_neg ho]
      have ho1 : G.owner (π k) = true := by cases h : G.owner (π k) <;> simp_all
      exact (h1.2.1 (π k) (hmem k).2 ho1).2
  have hc0 : Consistent G S false σ₀ π :=
    ⟨fun k => h0.1 (hmem k).1, hedge, fun k ho => by
      change (if G.owner (π k) = false then σ₀ (π k) else σ₁ (π k)) = σ₀ (π k)
      rw [if_pos ho]⟩
  have hc1 : Consistent G S true σ₁ π :=
    ⟨fun k => h1.1 (hmem k).2, hedge, fun k ho => by
      change (if G.owner (π k) = false then σ₀ (π k) else σ₁ (π k)) = σ₁ (π k)
      have hnf : G.owner (π k) ≠ false := by simp [ho]
      rw [if_neg hnf]⟩
  exact parityWin_not_both (h0.2.2.2 π hv0 hc0) (h1.2.2.2 π hv1 hc1)

noncomputable section Attractor

open Classical

def attrStep {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (X : Finset (Fin n)) : Finset (Fin n) :=
  X ∪ S.filter (fun v =>
    (G.owner v = pl ∧ ∃ u ∈ X, G.edge v u) ∨
    (G.owner v ≠ pl ∧ ∀ u ∈ S, G.edge v u → u ∈ X))

def attrIter {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => T ∩ S
  | k + 1 => attrStep G S pl (attrIter G S pl T k)

def attr {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) : Finset (Fin n) :=
  attrIter G S pl T S.card

lemma attrStep_mono {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    {X Y : Finset (Fin n)} (h : X ⊆ Y) :
    attrStep G S pl X ⊆ attrStep G S pl Y := by
  intro v hv
  simp only [attrStep, Finset.mem_union, Finset.mem_filter] at hv ⊢
  rcases hv with hx | ⟨hvS, ⟨ho, u, hu, he⟩ | ⟨ho, hall⟩⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨hvS, Or.inl ⟨ho, u, h hu, he⟩⟩
  · exact Or.inr ⟨hvS, Or.inr ⟨ho, fun u huS he => h (hall u huS he)⟩⟩

lemma attrIter_subset_S {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) (k : ℕ) :
    attrIter G S pl T k ⊆ S := by
  induction k with
  | zero => exact Finset.inter_subset_right
  | succ m ih =>
    intro v hv
    simp only [attrIter, attrStep, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with h | ⟨h, _⟩
    · exact ih h
    · exact h

lemma attrIter_mono_step {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) (k : ℕ) :
    attrIter G S pl T k ⊆ attrIter G S pl T (k + 1) :=
  Finset.subset_union_left

lemma attrIter_mono {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) {a b : ℕ} (h : a ≤ b) :
    attrIter G S pl T a ⊆ attrIter G S pl T b := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (attrIter_mono_step G S pl T _)

lemma attr_fixpoint {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) :
    attrStep G S pl (attr G S pl T) = attr G S pl T := by
  have hst : ∃ k ≤ S.card, attrIter G S pl T (k + 1) = attrIter G S pl T k := by
    by_contra hno
    push_neg at hno
    have hlt : ∀ k ≤ S.card, (attrIter G S pl T k).card < (attrIter G S pl T (k + 1)).card := by
      intro k hk
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨attrIter_mono_step G S pl T k, (hno k hk).symm⟩)
    have hge : ∀ k ≤ S.card + 1, k ≤ (attrIter G S pl T k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hlt m (by omega)
        omega
    have h1 := hge (S.card + 1) le_rfl
    have h2 := Finset.card_le_card (attrIter_subset_S G S pl T (S.card + 1))
    omega
  obtain ⟨k, hk, heq⟩ := hst
  have hconst : ∀ m, attrIter G S pl T (k + m) = attrIter G S pl T k := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      show attrStep G S pl (attrIter G S pl T (k + r)) = _
      rw [ih]; exact heq
  have h1 := hconst (S.card - k)
  have h2 := hconst (S.card - k + 1)
  rw [Nat.add_sub_of_le hk] at h1
  have h3 : k + (S.card - k + 1) = S.card + 1 := by omega
  rw [h3] at h2
  show attrIter G S pl T (S.card + 1) = attrIter G S pl T S.card
  rw [h2, h1]

lemma attr_sub_total {n : ℕ} {G : PGame n} {S : Finset (Fin n)} (htot : IsTotal G S)
    (pl : Bool) (T : Finset (Fin n)) :
    IsTotal G (S \ attr G S pl T) := by
  intro v hv
  rw [Finset.mem_sdiff] at hv
  have hfix := attr_fixpoint G S pl T
  have hnot : v ∉ attrStep G S pl (attr G S pl T) := hfix.symm ▸ hv.2
  simp only [attrStep, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
  by_cases ho : G.owner v = pl
  · obtain ⟨u, huS, he⟩ := htot v hv.1
    refine ⟨u, Finset.mem_sdiff.mpr ⟨huS, fun huA => ?_⟩, he⟩
    exact (hnot.2 hv.1).1 ho ⟨u, huA, he⟩
  · have h2 := (hnot.2 hv.1).2
    push_neg at h2
    obtain ⟨u, huS, he, huA⟩ := h2 ho
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huS, huA⟩, he⟩

lemma attr_trap_other {n : ℕ} {G : PGame n} {S : Finset (Fin n)} (pl : Bool)
    (T : Finset (Fin n)) {v u : Fin n} (hv : v ∈ S \ attr G S pl T)
    (ho : G.owner v = pl) (huS : u ∈ S) (he : G.edge v u) :
    u ∈ S \ attr G S pl T := by
  rw [Finset.mem_sdiff] at hv ⊢
  refine ⟨huS, fun huA => ?_⟩
  have hfix := attr_fixpoint G S pl T
  have hmem : v ∈ attrStep G S pl (attr G S pl T) := by
    simp only [attrStep, Finset.mem_union, Finset.mem_filter]
    exact Or.inr ⟨hv.1, Or.inl ⟨ho, u, huA, he⟩⟩
  rw [hfix] at hmem
  exact hv.2 hmem

lemma exists_attr_strategy {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) (hTS : T ⊆ S) :
    ∃ σ : Fin n → Fin n,
      (∀ v ∈ attr G S pl T \ T, G.owner v = pl → σ v ∈ attr G S pl T ∧ G.edge v (σ v)) ∧
      (∀ v ∈ attr G S pl T \ T, G.owner v ≠ pl → ∀ u ∈ S, G.edge v u → u ∈ attr G S pl T) ∧
      (∀ π, π 0 ∈ attr G S pl T → Consistent G S pl σ π → ∃ k, π k ∈ T) := by
  have hidx : ∀ v ∈ attr G S pl T, ∃ m, v ∈ attrIter G S pl T m := fun v hv => ⟨S.card, hv⟩
  let rank : Fin n → ℕ := fun v =>
    if hv : v ∈ attr G S pl T then Nat.find (hidx v hv) else 0
  have hrank_mem : ∀ v (hv : v ∈ attr G S pl T), v ∈ attrIter G S pl T (rank v) := by
    intro v hv; simp only [rank, dif_pos hv]; exact Nat.find_spec (hidx v hv)
  have hrank_min : ∀ v (hv : v ∈ attr G S pl T) m, m < rank v → v ∉ attrIter G S pl T m := by
    intro v hv m hm; simp only [rank, dif_pos hv] at hm; exact Nat.find_min (hidx v hv) hm
  have hrank_zero : ∀ v ∈ attr G S pl T, rank v = 0 ↔ v ∈ T := by
    intro v hv
    constructor
    · intro h0
      have hm := hrank_mem v hv
      rw [h0] at hm
      exact (Finset.mem_inter.mp hm).1
    · intro hvT
      have hm : v ∈ attrIter G S pl T 0 := Finset.mem_inter.mpr ⟨hvT, attrIter_subset_S _ _ _ _ _ hv⟩
      by_contra hne
      exact hrank_min v hv 0 (Nat.pos_of_ne_zero hne) hm
  have hstep_p : ∀ v (hv : v ∈ attr G S pl T), rank v ≠ 0 → G.owner v = pl →
      ∃ u ∈ attr G S pl T, G.edge v u ∧ rank u < rank v := by
    intro v hv hnz ho
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    have hmem := hrank_mem v hv
    rw [hm] at hmem
    have hnot : v ∉ attrIter G S pl T m := hrank_min v hv m (by omega)
    simp only [attrIter, attrStep, Finset.mem_union, Finset.mem_filter] at hmem
    rcases hmem with h | ⟨_, ⟨_, u, hu, he⟩ | ⟨hne, _⟩⟩
    · exact absurd h hnot
    · have huA : u ∈ attr G S pl T := by
        have hle : m ≤ S.card := by
          have : rank v ≤ S.card := by simp only [rank, dif_pos hv]; exact Nat.find_min' (hidx v hv) hv
          omega
        exact attrIter_mono G S pl T hle hu
      have hru : rank u ≤ m := by
        simp only [rank, dif_pos huA]; exact Nat.find_min' (hidx u huA) hu
      exact ⟨u, huA, he, by omega⟩
    · exact absurd ho hne
  have hstep_opp : ∀ v (hv : v ∈ attr G S pl T), rank v ≠ 0 → G.owner v ≠ pl →
      ∀ u ∈ S, G.edge v u → u ∈ attr G S pl T ∧ rank u < rank v := by
    intro v hv hnz ho u huS he
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    have hmem := hrank_mem v hv
    rw [hm] at hmem
    have hnot : v ∉ attrIter G S pl T m := hrank_min v hv m (by omega)
    simp only [attrIter, attrStep, Finset.mem_union, Finset.mem_filter] at hmem
    rcases hmem with h | ⟨_, ⟨heq, _⟩ | ⟨_, hall⟩⟩
    · exact absurd h hnot
    · exact absurd heq ho
    · have hu := hall u huS he
      have huA : u ∈ attr G S pl T := by
        have hle : m ≤ S.card := by
          have : rank v ≤ S.card := by simp only [rank, dif_pos hv]; exact Nat.find_min' (hidx v hv) hv
          omega
        exact attrIter_mono G S pl T hle hu
      have hru : rank u ≤ m := by
        simp only [rank, dif_pos huA]; exact Nat.find_min' (hidx u huA) hu
      exact ⟨huA, by omega⟩
  let σ : Fin n → Fin n := fun v =>
    if h : v ∈ attr G S pl T ∧ rank v ≠ 0 ∧ G.owner v = pl then
      Classical.choose (hstep_p v h.1 h.2.1 h.2.2)
    else v
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro v hv ho
    rw [Finset.mem_sdiff] at hv
    have hnz : rank v ≠ 0 := fun h0 => hv.2 ((hrank_zero v hv.1).mp h0)
    have hcond : v ∈ attr G S pl T ∧ rank v ≠ 0 ∧ G.owner v = pl := ⟨hv.1, hnz, ho⟩
    simp only [σ, dif_pos hcond]
    have hs := Classical.choose_spec (hstep_p v hv.1 hnz ho)
    exact ⟨hs.1, hs.2.1⟩
  · intro v hv ho u huS he
    rw [Finset.mem_sdiff] at hv
    have hnz : rank v ≠ 0 := fun h0 => hv.2 ((hrank_zero v hv.1).mp h0)
    exact (hstep_opp v hv.1 hnz ho u huS he).1
  · intro π h0 hc
    suffices ∀ r, ∀ k, π k ∈ attr G S pl T → rank (π k) ≤ r → ∃ j, π j ∈ T by
      exact this (rank (π 0)) 0 h0 le_rfl
    intro r
    induction r with
    | zero =>
      intro k hk hr
      exact ⟨k, (hrank_zero (π k) hk).mp (Nat.eq_zero_of_le_zero hr)⟩
    | succ r ih =>
      intro k hk hr
      by_cases h0r : rank (π k) = 0
      · exact ⟨k, (hrank_zero (π k) hk).mp h0r⟩
      · by_cases ho : G.owner (π k) = pl
        · have hcond : π k ∈ attr G S pl T ∧ rank (π k) ≠ 0 ∧ G.owner (π k) = pl := ⟨hk, h0r, ho⟩
          have hnext : π (k + 1) = Classical.choose (hstep_p (π k) hk h0r ho) := by
            rw [hc.2.2 k ho]; simp only [σ, dif_pos hcond]
          have hs := Classical.choose_spec (hstep_p (π k) hk h0r ho)
          rw [← hnext] at hs
          exact ih (k + 1) hs.1 (by omega)
        · have hs := hstep_opp (π k) hk h0r ho (π (k + 1)) (hc.1 (k + 1)) (hc.2.1 k)
          exact ih (k + 1) hs.1 (by omega)

theorem zielonka {n : ℕ} (G : PGame n) :
    ∀ S : Finset (Fin n), IsTotal G S →
      ∃ (W₀ W₁ : Finset (Fin n)) (σ₀ σ₁ : Fin n → Fin n),
        W₀ ∪ W₁ = S ∧ Wins G S false W₀ σ₀ ∧ Wins G S true W₁ σ₁ := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    intro htot
    by_cases hemp : S = ∅
    · subst hemp
      refine ⟨∅, ∅, id, id, by simp, ?_, ?_⟩
      · exact ⟨Finset.Subset.refl _, by simp, by simp, fun π h0 _ => by simp at h0⟩
      · exact ⟨Finset.Subset.refl _, by simp, by simp, fun π h0 _ => by simp at h0⟩
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let vals := S.image G.prio
      let c := vals.min' (hne.image G.prio)
      have hc_le : ∀ v ∈ S, c ≤ G.prio v :=
        fun v hv => Finset.min'_le vals _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      let pl : Bool := decide (Odd c)
      let opp : Bool := !pl
      have hpl_win : ∀ p : ℕ → ℕ, (∀ k, c ≤ p k) → (∀ N, ∃ k ≥ N, p k = c) → ParityWin pl p := by
        intro p hle hinf
        by_cases ho : Odd c
        · have hpl : pl = true := by simp [pl, ho]
          rw [hpl]; exact ⟨c, ho, hinf, 0, fun k _ => hle k⟩
        · have hpl : pl = false := by simp [pl, ho]
          have hev : Even c := by
            rcases Nat.mod_two_eq_zero_or_one c with hm | hm
            · exact ⟨c / 2, by omega⟩
            · exact absurd ⟨c / 2, by omega⟩ ho
          rw [hpl]; exact ⟨c, hev, hinf, 0, fun k _ => hle k⟩
      let Vc := S.filter (fun v => G.prio v = c)
      have hVc_sub : Vc ⊆ S := Finset.filter_subset _ S
      have hVc_ne : Vc.Nonempty := by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem vals (hne.image G.prio))
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hveq⟩⟩
      let A := attr G S pl Vc
      have hA_sub : A ⊆ S := attrIter_subset_S G S pl Vc S.card
      have hVc_A : Vc ⊆ A :=
        Finset.Subset.trans (Finset.subset_inter (Finset.Subset.refl _) hVc_sub)
          (attrIter_mono G S pl Vc (Nat.zero_le _))
      have hA_ne : A.Nonempty := hVc_ne.mono hVc_A
      let S' := S \ A
      have hS'_card : S'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
            obtain ⟨v, hv⟩ := hA_ne
            have : v ∈ S' := heq ▸ hA_sub hv
            exact (Finset.mem_sdiff.mp this).2 hv⟩)
      have hS'_tot : IsTotal G S' := attr_sub_total htot pl Vc
      obtain ⟨W'₀, W'₁, σ'₀, σ'₁, hpart', hw'₀, hw'₁⟩ := ih S'.card hS'_card S' rfl hS'_tot
      obtain ⟨σA, hσA_p, hσA_o, hσA_reach⟩ := exists_attr_strategy G S pl Vc hVc_sub
      -- Helper to unpack W'_p and W'_opp uniformly
      let W'_p := if pl = false then W'₀ else W'₁
      let W'_opp := if pl = false then W'₁ else W'₀
      let σ'_p := if pl = false then σ'₀ else σ'₁
      let σ'_opp := if pl = false then σ'₁ else σ'₀
      have hw'_p : Wins G S' pl W'_p σ'_p := by
        dsimp only [W'_p, σ'_p]
        by_cases hpl : pl = false
        · simp only [if_pos hpl]; exact hpl ▸ hw'₀
        · simp only [if_neg hpl]
          have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
          exact hpl1 ▸ hw'₁
      have hw'_opp : Wins G S' opp W'_opp σ'_opp := by
        dsimp only [W'_opp, σ'_opp, opp]
        by_cases hpl : pl = false
        · simp only [if_pos hpl, hpl]; exact hw'₁
        · simp only [if_neg hpl]
          have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
          simp only [hpl1]; exact hw'₀
      have hpart'_po : W'_p ∪ W'_opp = S' := by
        dsimp only [W'_p, W'_opp]
        by_cases hpl : pl = false
        · simp only [if_pos hpl]; exact hpart'
        · simp only [if_neg hpl]; rw [Finset.union_comm]; exact hpart'
      -- Helper to pack (W_p, W_opp) back into (W_0, W_1)
      have pack : ∀ (Wp Wopp : Finset (Fin n)) (σp σopp : Fin n → Fin n),
          Wp ∪ Wopp = S → Wins G S pl Wp σp → Wins G S opp Wopp σopp →
          ∃ (W₀ W₁ : Finset (Fin n)) (σ₀ σ₁ : Fin n → Fin n),
            W₀ ∪ W₁ = S ∧ Wins G S false W₀ σ₀ ∧ Wins G S true W₁ σ₁ := by
        intro Wp Wopp σp σopp hu hwp hwopp
        dsimp only [opp] at hwopp
        by_cases hpl : pl = false
        · rw [hpl] at hwp hwopp
          exact ⟨Wp, Wopp, σp, σopp, hu, hwp, hwopp⟩
        · have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
          rw [hpl1] at hwp hwopp
          exact ⟨Wopp, Wp, σopp, σp, by rw [Finset.union_comm]; exact hu, hwopp, hwp⟩
      by_cases hWopp_empty : W'_opp = ∅
      · -- Case 1: pl wins all of S
        have hWp_eq : W'_p = S' := by rw [← hpart'_po, hWopp_empty, Finset.union_empty]
        let σp : Fin n → Fin n := fun v =>
          if v ∈ S' then σ'_p v
          else if v ∈ A \ Vc then σA v
          else if hv : v ∈ S then Classical.choose (htot v hv) else v
        have hw_all : Wins G S pl S σp := by
          refine ⟨Finset.Subset.refl _, ?_, fun _ _ _ u hu _ => hu, ?_⟩
          · intro v hvS ho
            by_cases h1 : v ∈ S'
            · simp only [σp, if_pos h1]
              have hstep := hw'_p.2.1 v (hWp_eq ▸ h1) ho
              exact ⟨Finset.sdiff_subset (hw'_p.1 hstep.1), hstep.2⟩
            · simp only [σp, if_neg h1]
              by_cases h2 : v ∈ A \ Vc
              · simp only [if_pos h2]
                have hstep := hσA_p v h2 ho
                exact ⟨hA_sub hstep.1, hstep.2⟩
              · simp only [if_neg h2, dif_pos hvS]
                exact Classical.choose_spec (htot v hvS)
          · intro π _ hc
            by_cases hinf : ∀ N, ∃ k ≥ N, G.prio (π k) = c
            · exact hpl_win _ (fun k => hc_le (π k) (hc.1 k)) hinf
            · push_neg at hinf
              obtain ⟨N, hN⟩ := hinf
              have hstay : ∀ k ≥ N, π k ∈ S' := by
                intro k hk
                by_contra hnot
                have hkA : π k ∈ A := by
                  have := hc.1 k
                  simp only [S', Finset.mem_sdiff] at hnot
                  tauto
                -- Follow π shifted by k; while in A \ Vc it matches σA
                have hreach : ∃ j ≥ k, π j ∈ Vc := by
                  -- Construct a play from π k agreeing with σA until hitting Vc
                  by_contra hnoVc
                  push_neg at hnoVc
                  have hconA : Consistent G S pl σA (fun t => π (k + t)) := by
                    refine ⟨fun t => hc.1 (k + t), fun t => ?_, fun t ho => ?_⟩
                    · dsimp only; rw [show k + (t + 1) = k + t + 1 by omega]; exact hc.2.1 (k + t)
                    · have hmemA : ∀ r, π (k + r) ∈ A := by
                        intro r
                        induction r with
                        | zero => exact hkA
                        | succ s ihs =>
                          have hnotVc : π (k + s) ∉ Vc := hnoVc (k + s) (by omega)
                          have hsdiff : π (k + s) ∈ A \ Vc := Finset.mem_sdiff.mpr ⟨ihs, hnotVc⟩
                          have hnotS' : π (k + s) ∉ S' := fun h => (Finset.mem_sdiff.mp h).2 ihs
                          rw [show k + (s + 1) = k + s + 1 by omega]
                          by_cases hos : G.owner (π (k + s)) = pl
                          · rw [hc.2.2 (k + s) hos]
                            simp only [σp, if_neg hnotS', if_pos hsdiff]
                            exact (hσA_p _ hsdiff hos).1
                          · exact hσA_o _ hsdiff hos _ (hc.1 (k + s + 1)) (hc.2.1 (k + s))
                      have htA := hmemA t
                      have hnotS' : π (k + t) ∉ S' := fun h => (Finset.mem_sdiff.mp h).2 htA
                      have htdiff : π (k + t) ∈ A \ Vc :=
                        Finset.mem_sdiff.mpr ⟨htA, hnoVc (k + t) (by omega)⟩
                      dsimp only
                      rw [show k + (t + 1) = k + t + 1 by omega, hc.2.2 (k + t) ho]
                      simp only [σp, if_neg hnotS', if_pos htdiff]
                  obtain ⟨t, ht⟩ := hσA_reach (fun t => π (k + t)) hkA hconA
                  exact hnoVc (k + t) (by omega) ht
                obtain ⟨j, hj, hjVc⟩ := hreach
                exact hN j (by omega) (Finset.mem_filter.mp hjVc).2
              have hcon' : Consistent G S' pl σ'_p (fun t => π (t + N)) := by
                refine ⟨fun t => hstay (t + N) (by omega), fun t => ?_, fun t ho => ?_⟩
                · dsimp only; rw [show t + 1 + N = t + N + 1 by omega]; exact hc.2.1 (t + N)
                · dsimp only; rw [show t + 1 + N = t + N + 1 by omega, hc.2.2 (t + N) ho]
                  simp only [σp, if_pos (hstay (t + N) (by omega))]
              exact (parityWin_shift N).mp
                (hw'_p.2.2.2 (fun t => π (t + N)) (by simpa [hWp_eq] using hstay N le_rfl) hcon')
        exact pack S ∅ σp id (Finset.union_empty S) hw_all
          ⟨Finset.empty_subset S, by simp, by simp, fun _ h0 _ => by simp at h0⟩
      · -- Case 2: W'_opp is nonempty
        have hWopp_ne : W'_opp.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWopp_empty
        have hWopp_S : W'_opp ⊆ S := Finset.Subset.trans hw'_opp.1 Finset.sdiff_subset
        let B := attr G S opp W'_opp
        have hB_sub : B ⊆ S := attrIter_subset_S G S opp W'_opp S.card
        have hWopp_B : W'_opp ⊆ B :=
          Finset.Subset.trans (Finset.subset_inter (Finset.Subset.refl _) hWopp_S)
            (attrIter_mono G S opp W'_opp (Nat.zero_le _))
        obtain ⟨σB, hσB_p, hσB_o, hσB_reach⟩ := exists_attr_strategy G S opp W'_opp hWopp_S
        let σoppB : Fin n → Fin n := fun v => if v ∈ W'_opp then σ'_opp v else σB v
        have hWopp_closed_S : ∀ v ∈ W'_opp, G.owner v ≠ opp → ∀ u ∈ S, G.edge v u → u ∈ W'_opp := by
          intro v hv ho u huS he
          have ho_pl : G.owner v = pl := by
            dsimp only [opp] at ho; revert ho; generalize G.owner v = a; generalize pl = b; cases a <;> cases b <;> decide
          have huS' : u ∈ S' := attr_trap_other pl Vc (hw'_opp.1 hv) ho_pl huS he
          exact hw'_opp.2.2.1 v hv ho u huS' he
        have hw_B : Wins G S opp B σoppB := by
          refine ⟨hB_sub, ?_, ?_, ?_⟩
          · intro v hvB ho
            by_cases hw : v ∈ W'_opp
            · simp only [σoppB, if_pos hw]
              have hstep := hw'_opp.2.1 v hw ho
              exact ⟨hWopp_B hstep.1, hstep.2⟩
            · simp only [σoppB, if_neg hw]
              exact hσB_p v (Finset.mem_sdiff.mpr ⟨hvB, hw⟩) ho
          · intro v hvB ho u huS he
            by_cases hw : v ∈ W'_opp
            · exact hWopp_B (hWopp_closed_S v hw ho u huS he)
            · exact hσB_o v (Finset.mem_sdiff.mpr ⟨hvB, hw⟩) ho u huS he
          · intro π h0 hc
            -- Either π hits W'_opp at some k, or stays in B \ W'_opp (impossible by σB)
            have hhit : ∃ k, π k ∈ W'_opp := by
              by_contra hno
              push_neg at hno
              have hconB : Consistent G S opp σB π := by
                refine ⟨hc.1, hc.2.1, fun k ho => ?_⟩
                rw [hc.2.2 k ho]
                simp only [σoppB, if_neg (hno k)]
              obtain ⟨k, hk⟩ := hσB_reach π h0 hconB
              exact hno k hk
            obtain ⟨k, hk⟩ := hhit
            have hstayW : ∀ t, π (t + k) ∈ W'_opp := by
              intro t
              induction t with
              | zero => simpa using hk
              | succ r ihr =>
                have heq : r + 1 + k = (r + k) + 1 := by omega
                rw [heq]
                by_cases ho : G.owner (π (r + k)) = opp
                · rw [hc.2.2 (r + k) ho]
                  simp only [σoppB, if_pos ihr]
                  exact (hw'_opp.2.1 _ ihr ho).1
                · exact hWopp_closed_S _ ihr ho _ (hc.1 _) (hc.2.1 _)
            have hcon' : Consistent G S' opp σ'_opp (fun t => π (t + k)) := by
              refine ⟨fun t => hw'_opp.1 (hstayW t), fun t => ?_, fun t ho => ?_⟩
              · dsimp only; rw [show t + 1 + k = t + k + 1 by omega]; exact hc.2.1 (t + k)
              · dsimp only; rw [show t + 1 + k = t + k + 1 by omega, hc.2.2 (t + k) ho]
                simp only [σoppB, if_pos (hstayW t)]
            exact (parityWin_shift k).mp (hw'_opp.2.2.2 (fun t => π (t + k)) (by simpa using hk) hcon')
        let S'' := S \ B
        have hS''_card : S''.card < m := by
          rw [← hcard]
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
              obtain ⟨v, hv⟩ := hWopp_ne
              have : v ∈ S'' := heq ▸ hB_sub (hWopp_B hv)
              exact (Finset.mem_sdiff.mp this).2 (hWopp_B hv)⟩)
        have hS''_tot : IsTotal G S'' := attr_sub_total htot opp W'_opp
        obtain ⟨W''₀, W''₁, σ''₀, σ''₁, hpart'', hw''₀, hw''₁⟩ := ih S''.card hS''_card S'' rfl hS''_tot
        let W''_p := if pl = false then W''₀ else W''₁
        let W''_opp := if pl = false then W''₁ else W''₀
        let σ''_p := if pl = false then σ''₀ else σ''₁
        let σ''_opp := if pl = false then σ''₁ else σ''₀
        have hw''_p : Wins G S'' pl W''_p σ''_p := by
          dsimp only [W''_p, σ''_p]
          by_cases hpl : pl = false
          · simp only [if_pos hpl]; exact hpl ▸ hw''₀
          · simp only [if_neg hpl]
            have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
            exact hpl1 ▸ hw''₁
        have hw''_opp : Wins G S'' opp W''_opp σ''_opp := by
          dsimp only [W''_opp, σ''_opp, opp]
          by_cases hpl : pl = false
          · simp only [if_pos hpl, hpl]; exact hw''₁
          · simp only [if_neg hpl]
            have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
            simp only [hpl1]; exact hw''₀
        have hpart''_po : W''_p ∪ W''_opp = S'' := by
          dsimp only [W''_p, W''_opp]
          by_cases hpl : pl = false
          · simp only [if_pos hpl]; exact hpart''
          · simp only [if_neg hpl]; rw [Finset.union_comm]; exact hpart''
        have hw_p_full : Wins G S pl W''_p σ''_p := by
          refine ⟨Finset.Subset.trans hw''_p.1 Finset.sdiff_subset, hw''_p.2.1, ?_, ?_⟩
          · intro v hv ho u huS he
            have ho_opp : G.owner v = opp := by
              dsimp only [opp]; revert ho; generalize G.owner v = a; generalize pl = b; cases a <;> cases b <;> decide
            have huS'' : u ∈ S'' := attr_trap_other opp W'_opp (hw''_p.1 hv) ho_opp huS he
            exact hw''_p.2.2.1 v hv ho u huS'' he
          · intro π h0 hc
            have hstay : ∀ k, π k ∈ W''_p := by
              intro k
              induction k with
              | zero => exact h0
              | succ r ihr =>
                by_cases ho : G.owner (π r) = pl
                · rw [hc.2.2 r ho]; exact (hw''_p.2.1 _ ihr ho).1
                · have ho_opp : G.owner (π r) = opp := by
                    dsimp only [opp]; revert ho; generalize G.owner (π r) = a; generalize pl = b; cases a <;> cases b <;> decide
                  have huS'' : π (r + 1) ∈ S'' :=
                    attr_trap_other opp W'_opp (hw''_p.1 ihr) ho_opp (hc.1 _) (hc.2.1 _)
                  exact hw''_p.2.2.1 _ ihr ho _ huS'' (hc.2.1 _)
            exact hw''_p.2.2.2 π h0 ⟨fun k => hw''_p.1 (hstay k), hc.2.1, hc.2.2⟩
        let σopp_full : Fin n → Fin n := fun v => if v ∈ B then σoppB v else σ''_opp v
        have hw_opp_full : Wins G S opp (B ∪ W''_opp) σopp_full := by
          refine ⟨Finset.union_subset hB_sub (Finset.Subset.trans hw''_opp.1 Finset.sdiff_subset),
            ?_, ?_, ?_⟩
          · intro v hv ho
            by_cases hvB : v ∈ B
            · simp only [σopp_full, if_pos hvB]
              have hs := hw_B.2.1 v hvB ho
              exact ⟨Finset.mem_union_left _ hs.1, hs.2⟩
            · simp only [σopp_full, if_neg hvB]
              have hvW : v ∈ W''_opp := (Finset.mem_union.mp hv).resolve_left hvB
              have hs := hw''_opp.2.1 v hvW ho
              exact ⟨Finset.mem_union_right _ hs.1, hs.2⟩
          · intro v hv ho u huS he
            by_cases hvB : v ∈ B
            · exact Finset.mem_union_left _ (hw_B.2.2.1 v hvB ho u huS he)
            · have hvW : v ∈ W''_opp := (Finset.mem_union.mp hv).resolve_left hvB
              by_cases huB : u ∈ B
              · exact Finset.mem_union_left _ huB
              · exact Finset.mem_union_right _
                  (hw''_opp.2.2.1 v hvW ho u (Finset.mem_sdiff.mpr ⟨huS, huB⟩) he)
          · intro π h0 hc
            by_cases hhitB : ∃ k, π k ∈ B
            · obtain ⟨k, hk⟩ := hhitB
              have hstayB : ∀ t, π (t + k) ∈ B := by
                intro t
                induction t with
                | zero => simpa using hk
                | succ r ihr =>
                  have heq : r + 1 + k = (r + k) + 1 := by omega
                  rw [heq]
                  by_cases ho : G.owner (π (r + k)) = opp
                  · rw [hc.2.2 (r + k) ho]; simp only [σopp_full, if_pos ihr]
                    exact (hw_B.2.1 _ ihr ho).1
                  · exact hw_B.2.2.1 _ ihr ho _ (hc.1 _) (hc.2.1 _)
              have hconB : Consistent G S opp σoppB (fun t => π (t + k)) := by
                refine ⟨fun t => hc.1 (t + k), fun t => ?_, fun t ho => ?_⟩
                · dsimp only; rw [show t + 1 + k = t + k + 1 by omega]; exact hc.2.1 (t + k)
                · dsimp only; rw [show t + 1 + k = t + k + 1 by omega, hc.2.2 (t + k) ho]; simp only [σopp_full, if_pos (hstayB t)]
              exact (parityWin_shift k).mp (hw_B.2.2.2 (fun t => π (t + k)) (by simpa using hk) hconB)
            · push_neg at hhitB
              have h0W : π 0 ∈ W''_opp := (Finset.mem_union.mp h0).resolve_left (hhitB 0)
              have hcon'' : Consistent G S'' opp σ''_opp π := by
                refine ⟨fun k => Finset.mem_sdiff.mpr ⟨hc.1 k, hhitB k⟩, hc.2.1, fun k ho => ?_⟩
                rw [hc.2.2 k ho]; simp only [σopp_full, if_neg (hhitB k)]
              exact hw''_opp.2.2.2 π h0W hcon''
        have hunion : W''_p ∪ (B ∪ W''_opp) = S := by
          ext v
          simp only [Finset.mem_union]
          constructor
          · rintro (h | h | h)
            · exact Finset.sdiff_subset (hw''_p.1 h)
            · exact hB_sub h
            · exact Finset.sdiff_subset (hw''_opp.1 h)
          · intro hvS
            by_cases hvB : v ∈ B
            · exact Or.inr (Or.inl hvB)
            · have hvS'' : v ∈ W''_p ∪ W''_opp := hpart''_po.symm ▸ Finset.mem_sdiff.mpr ⟨hvS, hvB⟩
              rcases Finset.mem_union.mp hvS'' with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
        exact pack W''_p (B ∪ W''_opp) σ''_p σopp_full hunion hw_p_full hw_opp_full

end Attractor

/-! Part 3: Memoryless PTA emptiness characterization and Primrec decision procedure -/

def ptaEdges (A : PTA) : List (ℕ × ℕ × ℕ) :=
  (A.trans.filter (fun t =>
    decide (t.1 < A.states ∧ t.2.1 < 2 ^ A.arity ∧ t.2.2.1 < A.states ∧ t.2.2.2 < A.states))).map
    (fun t => (t.1, t.2.2.1, t.2.2.2))

def MemStrategyOK (A : PTA) (q₀ : ℕ) (σ : ℕ → ℕ × ℕ) : Prop :=
  q₀ ∈ A.init ∧ q₀ < A.states ∧
  (∀ q, q < A.states → (σ q).1 < A.states ∧ (σ q).2 < A.states) ∧
  let step := fun u v => u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)
  (∀ q, Relation.ReflTransGen step q₀ q → (q, (σ q).1, (σ q).2) ∈ ptaEdges A) ∧
  (∀ π : ℕ → ℕ, π 0 = q₀ → (∀ k, step (π k) (π (k + 1))) →
    ParityGood (fun k => A.prio.getD (π k) 0))

lemma pta_accepts_iff_memStrategy (A : PTA) :
    (∃ τ : List Bool → ℕ, (∀ w, τ w < 2 ^ A.arity) ∧ PTA.Accepts A τ) ↔
    ∃ q₀ σ, MemStrategyOK A q₀ σ := by
  classical
  constructor
  · rintro ⟨τ, hτlt, ρ, hinit, hlt, htr, hpar⟩
    let n := A.states
    let es := ptaEdges A
    let m := es.length
    let V := n + m + 1
    let sink : Fin V := ⟨n + m, by omega⟩
    let G : PGame V :=
      { owner := fun v => decide (n ≤ v.val ∧ v.val < n + m)
        prio := fun v =>
          if h1 : v.val < n then A.prio.getD v.val 0
          else if h2 : v.val < n + m then
            A.prio.getD (es[v.val - n]'(by omega)).1 0
          else 1
        edge := fun u v =>
          if h1 : u.val < n then
            (∃ (idx : ℕ) (hi : idx < m), v.val = n + idx ∧ (es[idx]'hi).1 = u.val) ∨
            ((∀ (idx : ℕ) (hi : idx < m), (es[idx]'hi).1 ≠ u.val) ∧ v = sink)
          else if h2 : u.val < n + m then
            v.val = (es[u.val - n]'(by omega)).2.1 ∨ v.val = (es[u.val - n]'(by omega)).2.2
          else v = sink }
    have htot : IsTotal G Finset.univ := by
      intro u _
      by_cases h1 : u.val < n
      · by_cases hex : ∃ (idx : ℕ) (hi : idx < m), (es[idx]'hi).1 = u.val
        · obtain ⟨idx, hi, hq⟩ := hex
          refine ⟨⟨n + idx, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [G, dif_pos h1]
          exact Or.inl ⟨idx, hi, rfl, hq⟩
        · push_neg at hex
          refine ⟨sink, Finset.mem_univ _, ?_⟩
          simp only [G, dif_pos h1]
          exact Or.inr ⟨hex, trivial⟩
      · by_cases h2 : u.val < n + m
        · have hmem : es[u.val - n]'(by omega) ∈ ptaEdges A := List.getElem_mem _
          simp only [ptaEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
          obtain ⟨t, ⟨_, _, _, hqL, _⟩, heq⟩ := hmem
          have hLlt : (es[u.val - n]'(by omega)).2.1 < n := by rw [← heq]; exact hqL
          refine ⟨⟨(es[u.val - n]'(by omega)).2.1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [G, dif_neg h1, dif_pos h2, true_or]
        · refine ⟨sink, Finset.mem_univ _, ?_⟩
          simp only [G, dif_neg h1, dif_neg h2]
    obtain ⟨W₀, W₁, σ₀, σ₁, hpart, hw₀, hw₁⟩ := zielonka G Finset.univ htot
    let q₀ : Fin V := ⟨ρ [], by have := hlt []; omega⟩
    have hq₀_not_W₁ : q₀ ∉ W₁ := by
      intro hq₁
      -- Simulate ρ against σ₁ to obtain a branch of ρ consistent with σ₁
      have hedge_w : ∀ w, ∃ (idx : ℕ) (hi : idx < m),
          es[idx]'hi = (ρ w, ρ (w ++ [false]), ρ (w ++ [true])) := by
        intro w
        have hmem : (ρ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ es := by
          simp only [es, ptaEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨(ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])),
            ⟨htr w, hlt w, hτlt w, hlt _, hlt _⟩, rfl⟩
        obtain ⟨idx, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨idx, hi, heq⟩
      let pickIdx : List Bool → { idx : ℕ // idx < m } := fun w =>
        ⟨Classical.choose (hedge_w w), Classical.choose (Classical.choose_spec (hedge_w w))⟩
      have hpick_spec : ∀ w, es[(pickIdx w).1]'(pickIdx w).2 =
          (ρ w, ρ (w ++ [false]), ρ (w ++ [true])) :=
        fun w => Classical.choose_spec (Classical.choose_spec (hedge_w w))
      -- Build infinite branch dir : ℕ → Bool driven by σ₁
      let recBuild : ℕ → List Bool :=
        Nat.rec [] (fun _ w =>
          let u : Fin V := ⟨n + (pickIdx w).1, by have := (pickIdx w).2; omega⟩
          let nxt := σ₁ u
          if nxt.val = ρ (w ++ [false]) then w ++ [false] else w ++ [true])
      let dir : ℕ → Bool := fun k =>
        let w := recBuild k
        let u : Fin V := ⟨n + (pickIdx w).1, by have := (pickIdx w).2; omega⟩
        if (σ₁ u).val = ρ (w ++ [false]) then false else true
      have hpath : ∀ k, treePath dir k = recBuild k := by
        intro k
        induction k with
        | zero => rfl
        | succ r ih =>
          dsimp [treePath, dir, recBuild]
          rw [ih]
          split_ifs <;> rfl
      -- Build the alternating play π : ℕ → Fin V
      let π : ℕ → Fin V := fun t =>
        if t % 2 = 0 then ⟨ρ (recBuild (t / 2)), by have := hlt (recBuild (t / 2)); omega⟩
        else ⟨n + (pickIdx (recBuild (t / 2))).1, by have := (pickIdx (recBuild (t / 2))).2; omega⟩
      have hπ0 : π 0 = q₀ := by simp [π, q₀, recBuild]
      -- Prove by induction that π t ∈ W₁ and steps are valid and consistent with σ₁
      have hvalid : ∀ t, π t ∈ W₁ ∧ G.edge (π t) (π (t + 1)) ∧
          (G.owner (π t) = true → π (t + 1) = σ₁ (π t)) := by
        intro t
        induction t with
        | zero =>
          have h0 : π 0 ∈ W₁ := hπ0 ▸ hq₁
          have hlt0 : (π 0).val < n := by simp [π]; exact hlt _
          have ho0 : G.owner (π 0) = false := by simp [G]; omega
          have he0 : G.edge (π 0) (π 1) := by
            simp only [G, dif_pos hlt0]
            left
            refine ⟨(pickIdx (recBuild 0)).1, (pickIdx _).2, by simp [π], ?_⟩
            simpa [π] using congrArg Prod.fst (hpick_spec (recBuild 0))
          exact ⟨h0, he0, fun h => by rw [ho0] at h; exact absurd h (by decide)⟩
        | succ t iht =>
          have hmem : π (t + 1) ∈ W₁ := by
            by_cases ho : G.owner (π t) = true
            · rw [iht.2.2 ho]; exact (hw₁.2.1 _ iht.1 ho).1
            · exact hw₁.2.2.1 _ iht.1 ho _ (Finset.mem_univ _) iht.2.1
          by_cases hev : (t + 1) % 2 = 0
          · have hlt1 : (π (t + 1)).val < n := by simp [π, hev]; exact hlt _
            have ho1 : G.owner (π (t + 1)) = false := by simp [G]; omega
            have hdiv : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
            have hodd : (t + 1 + 1) % 2 ≠ 0 := by omega
            have he1 : G.edge (π (t + 1)) (π (t + 1 + 1)) := by
              simp only [G, dif_pos hlt1]
              left
              refine ⟨(pickIdx (recBuild ((t + 1) / 2))).1, (pickIdx _).2,
                by simp [π, hodd, hdiv], ?_⟩
              simpa [π, hev] using congrArg Prod.fst (hpick_spec (recBuild ((t + 1) / 2)))
            exact ⟨hmem, he1, fun h => by rw [ho1] at h; exact absurd h (by decide)⟩
          · have hge1 : n ≤ (π (t + 1)).val := by simp [π, hev]
            have hlt1 : (π (t + 1)).val < n + m := by
              simp [π, hev]; exact (pickIdx _).2
            have ho1 : G.owner (π (t + 1)) = true := by
              simp [G, hge1, hlt1]
            have hσstep := hw₁.2.1 _ hmem ho1
            have hσedge := hσstep.2
            have hnotlt : ¬ (π (t + 1)).val < n := by omega
            simp only [G, dif_neg hnotlt, dif_pos hlt1] at hσedge
            have hsub : (π (t + 1)).val - n = (pickIdx (recBuild ((t + 1) / 2))).1 := by
              simp [π, hev]
            have hsp := hpick_spec (recBuild ((t + 1) / 2))
            have hσeq : (σ₁ (π (t + 1))).val = ρ (recBuild ((t + 1) / 2) ++ [false]) ∨
                (σ₁ (π (t + 1))).val = ρ (recBuild ((t + 1) / 2) ++ [true]) := by
              rcases hσedge with hL | hR
              · left; rw [hL]; simpa [hsub] using congrArg (fun x => x.2.1) hsp
              · right; rw [hR]; simpa [hsub] using congrArg (fun x => x.2.2) hsp
            have hev2 : (t + 1 + 1) % 2 = 0 := by omega
            have hdiv2 : (t + 1 + 1) / 2 = (t + 1) / 2 + 1 := by omega
            have hnext_eq : π (t + 1 + 1) = σ₁ (π (t + 1)) := by
              apply Fin.ext
              have hlhs : (π (t + 1 + 1)).val = ρ (recBuild ((t + 1) / 2 + 1)) := by
                simp only [π, if_pos hev2, hdiv2]
              rw [hlhs]
              have hrec : recBuild ((t + 1) / 2 + 1) =
                  if (σ₁ (π (t + 1))).val = ρ (recBuild ((t + 1) / 2) ++ [false])
                  then recBuild ((t + 1) / 2) ++ [false]
                  else recBuild ((t + 1) / 2) ++ [true] := by
                have hu_eq : (⟨n + (pickIdx (recBuild ((t + 1) / 2))).1, by
                    have := (pickIdx (recBuild ((t + 1) / 2))).2; omega⟩ : Fin V) = π (t + 1) := by
                  apply Fin.ext; simp [π, hev]
                dsimp only [recBuild]
                rw [hu_eq]
              rw [hrec]
              rcases hσeq with hL | hR
              · simp [hL]
              · split_ifs with hL'
                · exact hL'.symm
                · exact hR.symm
            exact ⟨hmem, hnext_eq ▸ hσstep.2, fun _ => hnext_eq⟩
      have hcon : Consistent G Finset.univ true σ₁ π :=
        ⟨fun _ => Finset.mem_univ _, fun t => (hvalid t).2.1, fun t => (hvalid t).2.2⟩
      have hodd : ParityOdd (fun t => G.prio (π t)) := hw₁.2.2.2 π (hπ0 ▸ hq₁) hcon
      have hgood : ParityGood (fun k => A.prio.getD (ρ (treePath dir k)) 0) := hpar dir
      -- Note G.prio (π t) = A.prio.getD (ρ (treePath dir (t / 2))) 0
      have hprio_eq : ∀ t, G.prio (π t) = A.prio.getD (ρ (treePath dir (t / 2))) 0 := by
        intro t
        rw [hpath]
        by_cases hev : t % 2 = 0
        · simp only [G, π, if_pos hev]
          exact dif_pos (hlt _)
        · have hge_t : ¬ (π t).val < n := by simp [π, hev]
          have hlt_t : (π t).val < n + m := by simp [π, hev]; exact (pickIdx _).2
          simp only [G, dif_neg hge_t, dif_pos hlt_t]
          have hsub : (π t).val - n = (pickIdx (recBuild (t / 2))).1 := by simp [π, hev]
          have hsp := congrArg Prod.fst (hpick_spec (recBuild (t / 2)))
          simpa [hsub] using congrArg (fun x => A.prio.getD x 0) hsp
      have hgood2 : ParityGood (fun t => G.prio (π t)) := by
        obtain ⟨c, he, hinf, N, hge⟩ := hgood
        refine ⟨c, he, fun M => ?_, 2 * N, fun t ht => ?_⟩
        · obtain ⟨k, hk, heq⟩ := hinf M
          exact ⟨2 * k, by omega, by dsimp only; rw [hprio_eq (2 * k), show 2 * k / 2 = k by omega]; exact heq⟩
        · dsimp only; rw [hprio_eq t]; exact hge (t / 2) (by omega)
      exact parityWin_not_both hgood2 hodd
    have hq₀_W₀ : q₀ ∈ W₀ := by
      have : q₀ ∈ W₀ ∪ W₁ := hpart.symm ▸ Finset.mem_univ q₀
      exact (Finset.mem_union.mp this).resolve_right hq₀_not_W₁
    have hsink_not_W₀ : sink ∉ W₀ := by
      intro hs
      have ho : G.owner sink = false := by simp [G, sink]
      have hcon : Consistent G Finset.univ false σ₀ (fun _ => sink) := by
        refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_, fun _ _ => ?_⟩
        · simp [G, sink]
        · have hst := (hw₀.2.1 sink hs ho).2
          simp [G, sink] at hst
          exact hst.symm
      have hg := hw₀.2.2.2 (fun _ => sink) hs hcon
      have hp : G.prio sink = 1 := by simp [G, sink]
      obtain ⟨c, he, hinf, _⟩ := hg
      obtain ⟨k, _, hck⟩ := hinf 0
      rw [hp] at hck
      rw [← hck] at he
      exact (by decide : ¬ Even 1) he
    -- Extract memoryless strategy σ : ℕ → ℕ × ℕ from σ₀ on W₀
    have hW₀_edge : ∀ (v : Fin V), v ∈ W₀ → v.val < n →
        ∃ (idx : ℕ) (hi : idx < m), (σ₀ v).val = n + idx ∧ (es[idx]'hi).1 = v.val ∧
          ∃ (hL : (es[idx]'hi).2.1 < n) (hR : (es[idx]'hi).2.2 < n),
          (⟨(es[idx]'hi).2.1, by omega⟩ : Fin V) ∈ W₀ ∧
          (⟨(es[idx]'hi).2.2, by omega⟩ : Fin V) ∈ W₀ := by
      intro v hv hltv
      have ho : G.owner v = false := by simp [G]; omega
      have hst := hw₀.2.1 v hv ho
      have hedge := hst.2
      simp only [G, dif_pos hltv] at hedge
      rcases hedge with ⟨idx, hi, hσeq, hqeq⟩ | ⟨_, hsink⟩
      · have hmem : es[idx]'hi ∈ es := List.getElem_mem hi
        simp only [es, ptaEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
        obtain ⟨t, ⟨_, _, _, hL, hR⟩, hteq⟩ := hmem
        have hteq' : es[idx]'hi = (t.1, t.2.2.1, t.2.2.2) := hteq.symm
        have hL' : (es[idx]'hi).2.1 < n := by rw [hteq']; exact hL
        have hR' : (es[idx]'hi).2.2 < n := by rw [hteq']; exact hR
        have ho_mid : G.owner (σ₀ v) ≠ false := by
          simp only [G]; rw [hσeq]; simp [hi]
        have hnotlt : ¬ (σ₀ v).val < n := by omega
        have hltmid : (σ₀ v).val < n + m := by omega
        have hsub : (σ₀ v).val - n = idx := by omega
        have hL_in : (⟨(es[idx]'hi).2.1, by omega⟩ : Fin V) ∈ W₀ := by
          refine hw₀.2.2.1 (σ₀ v) hst.1 ho_mid _ (Finset.mem_univ _) ?_
          simp only [G, dif_neg hnotlt, dif_pos hltmid, hsub, true_or]
        have hR_in : (⟨(es[idx]'hi).2.2, by omega⟩ : Fin V) ∈ W₀ := by
          refine hw₀.2.2.1 (σ₀ v) hst.1 ho_mid _ (Finset.mem_univ _) ?_
          simp only [G, dif_neg hnotlt, dif_pos hltmid, hsub, or_true]
        exact ⟨idx, hi, hσeq, hqeq, hL', hR', hL_in, hR_in⟩
      · exact absurd (hsink ▸ hst.1) hsink_not_W₀
    let σ : ℕ → ℕ × ℕ := fun q =>
      if h : ∃ (hq : q < n), (⟨q, by omega⟩ : Fin V) ∈ W₀ then
        let idx := Classical.choose (hW₀_edge ⟨q, by have := h.1; omega⟩ h.2 h.1)
        let hi := Classical.choose (Classical.choose_spec (hW₀_edge ⟨q, by have := h.1; omega⟩ h.2 h.1))
        ((es[idx]'hi).2.1, (es[idx]'hi).2.2)
      else (0, 0)
    have hσ_spec : ∀ (q : ℕ) (hq : q < n) (hw : (⟨q, by omega⟩ : Fin V) ∈ W₀),
        (q, (σ q).1, (σ q).2) ∈ es ∧
        ∃ (h1 : (σ q).1 < n) (h2 : (σ q).2 < n),
        (⟨(σ q).1, by omega⟩ : Fin V) ∈ W₀ ∧
        (⟨(σ q).2, by omega⟩ : Fin V) ∈ W₀ ∧
        ∃ (idx : ℕ) (hi : idx < m), (σ₀ ⟨q, by omega⟩).val = n + idx ∧
          es[idx]'hi = (q, (σ q).1, (σ q).2) := by
      intro q hq hw
      have hcond : ∃ (hq : q < n), (⟨q, by omega⟩ : Fin V) ∈ W₀ := ⟨hq, hw⟩
      have hspec := Classical.choose_spec (Classical.choose_spec (hW₀_edge ⟨q, by omega⟩ hw hq))
      let idx := Classical.choose (hW₀_edge ⟨q, by omega⟩ hw hq)
      let hi := Classical.choose (Classical.choose_spec (hW₀_edge ⟨q, by omega⟩ hw hq))
      obtain ⟨hσ0_eq, hq_eq, hL_lt, hR_lt, hL_W, hR_W⟩ := hspec
      have hσeq : σ q = ((es[idx]'hi).2.1, (es[idx]'hi).2.2) := dif_pos hcond
      have hσ1 : (σ q).1 = (es[idx]'hi).2.1 := congrArg Prod.fst hσeq
      have hσ2 : (σ q).2 = (es[idx]'hi).2.2 := congrArg Prod.snd hσeq
      have htri : es[idx]'hi = (q, (es[idx]'hi).2.1, (es[idx]'hi).2.2) :=
        Prod.ext hq_eq rfl
      refine ⟨by rw [hσ1, hσ2]; exact htri ▸ List.getElem_mem hi,
        hσ1.symm ▸ hL_lt, hσ2.symm ▸ hR_lt,
        by convert hL_W using 1; exact Fin.ext hσ1,
        by convert hR_W using 1; exact Fin.ext hσ2,
        idx, hi, hσ0_eq, by rw [hσ1, hσ2]; exact htri⟩
    refine ⟨ρ [], σ, hinit, hlt [], ?_, ?_, ?_⟩
    · intro q hq
      by_cases hw : (⟨q, by omega⟩ : Fin V) ∈ W₀
      · obtain ⟨_, h1, h2, _⟩ := hσ_spec q hq hw; exact ⟨h1, h2⟩
      · have hnc : ¬ ∃ (hq' : q < n), (⟨q, by omega⟩ : Fin V) ∈ W₀ := by
          rintro ⟨hq', h⟩; exact hw h
        simp only [σ, dif_neg hnc]; exact ⟨by omega, by omega⟩
    · intro q hreach
      have hq_in : ∃ hq : q < n, (⟨q, by omega⟩ : Fin V) ∈ W₀ := by
        induction hreach with
        | refl => exact ⟨hlt [], hq₀_W₀⟩
        | tail _ hstep ih =>
          obtain ⟨hq', hw'⟩ := ih
          obtain ⟨_, h1, h2, hW1, hW2, _⟩ := hσ_spec _ hq' hw'
          rcases hstep.2 with rfl | rfl
          · exact ⟨h1, hW1⟩
          · exact ⟨h2, hW2⟩
      exact (hσ_spec q hq_in.1 hq_in.2).1
    · intro π hπ0 hsteps
      have hπ_in : ∀ k, ∃ hlt_k : π k < n, (⟨π k, by omega⟩ : Fin V) ∈ W₀ := by
        intro k
        induction k with
        | zero => exact ⟨hπ0 ▸ hlt [], by convert hq₀_W₀ using 1; exact Fin.ext hπ0⟩
        | succ r ihr =>
          obtain ⟨hr_lt, hr_W⟩ := ihr
          obtain ⟨_, h1, h2, hW1, hW2, _⟩ := hσ_spec _ hr_lt hr_W
          rcases (hsteps r).2 with heq | heq
          · exact ⟨heq ▸ h1, by convert hW1 using 1; exact Fin.ext heq⟩
          · exact ⟨heq ▸ h2, by convert hW2 using 1; exact Fin.ext heq⟩
      let ψ : ℕ → Fin V := fun t =>
        if t % 2 = 0 then ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩
        else σ₀ ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩
      have hψ0 : ψ 0 = q₀ := by apply Fin.ext; simp [ψ, q₀, hπ0]
      have hcon : Consistent G Finset.univ false σ₀ ψ := by
        refine ⟨fun _ => Finset.mem_univ _, fun t => ?_, fun t ho => ?_⟩
        · by_cases hev : t % 2 = 0
          · have hodd : (t + 1) % 2 ≠ 0 := by omega
            have hdiv : (t + 1) / 2 = t / 2 := by omega
            simp only [ψ, if_pos hev, if_neg hodd, hdiv]
            have ho : G.owner ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩ = false := by
              simp [G]; have := (hπ_in (t / 2)).1; omega
            exact (hw₀.2.1 _ (hπ_in (t / 2)).2 ho).2
          · have hev2 : (t + 1) % 2 = 0 := by omega
            have hdiv2 : (t + 1) / 2 = t / 2 + 1 := by omega
            simp only [ψ, if_neg hev, if_pos hev2, hdiv2]
            obtain ⟨_, _, _, _, _, idx, hi, hσeq, htri⟩ :=
              hσ_spec _ (hπ_in (t / 2)).1 (hπ_in (t / 2)).2
            have hnotlt : ¬ (σ₀ ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩).val < n := by omega
            have hltm : (σ₀ ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩).val < n + m := by omega
            have hsub : (σ₀ ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩).val - n = idx := by omega
            simp only [G, dif_neg hnotlt, dif_pos hltm, hsub, htri]
            exact (hsteps (t / 2)).2
        · by_cases hev : t % 2 = 0
          · have hodd : (t + 1) % 2 ≠ 0 := by omega
            have hdiv : (t + 1) / 2 = t / 2 := by omega
            simp only [ψ, if_pos hev, if_neg hodd, hdiv]
          · obtain ⟨_, _, _, _, _, idx, hi, hσeq, _⟩ :=
              hσ_spec _ (hπ_in (t / 2)).1 (hπ_in (t / 2)).2
            simp only [ψ, if_neg hev, G] at ho
            rw [hσeq] at ho
            simp [hi] at ho
      have hg := hw₀.2.2.2 ψ (hψ0 ▸ hq₀_W₀) hcon
      have hprio_eq : ∀ t, G.prio (ψ t) = A.prio.getD (π (t / 2)) 0 := by
        intro t
        by_cases hev : t % 2 = 0
        · simp only [G, ψ, if_pos hev]
          exact dif_pos (hπ_in (t / 2)).1
        · obtain ⟨_, _, _, _, _, idx, hi, hσeq, htri⟩ :=
            hσ_spec _ (hπ_in (t / 2)).1 (hπ_in (t / 2)).2
          have hnotlt : ¬ (ψ t).val < n := by simp only [ψ, if_neg hev]; omega
          have hltm : (ψ t).val < n + m := by simp only [ψ, if_neg hev]; omega
          have hsub : (ψ t).val - n = idx := by simp only [ψ, if_neg hev]; omega
          simp only [G, dif_neg hnotlt, dif_pos hltm, hsub, htri]
      obtain ⟨c, he, hinf, N, hge⟩ := hg
      refine ⟨c, he, fun M => ?_, N, fun k hk => ?_⟩
      · obtain ⟨t, ht, htq⟩ := hinf (2 * M)
        dsimp only at htq
        rw [hprio_eq t] at htq
        exact ⟨t / 2, by omega, htq⟩
      · have h := hge (2 * k) (by omega)
        dsimp only at h ⊢
        rw [hprio_eq (2 * k), show 2 * k / 2 = k by omega] at h
        exact h
  · rintro ⟨q₀, σ, hinit, hlt0, hσlt, hreach, hpar⟩
    let ρ : List Bool → ℕ := fun w =>
      w.foldl (fun q b => if b = false then (σ q).1 else (σ q).2) q₀
    have hρ0 : ρ [] = q₀ := rfl
    have hρL : ∀ w, ρ (w ++ [false]) = (σ (ρ w)).1 := fun w => by simp [ρ]
    have hρR : ∀ w, ρ (w ++ [true]) = (σ (ρ w)).2 := fun w => by simp [ρ]
    let step := fun u v => u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)
    have hρ_reach : ∀ w, ρ w < A.states ∧ Relation.ReflTransGen step q₀ (ρ w) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => exact ⟨hlt0, Relation.ReflTransGen.refl⟩
      | append_singleton u b ih =>
        cases b
        · rw [hρL u]
          exact ⟨(hσlt _ ih.1).1, ih.2.tail ⟨ih.1, Or.inl rfl⟩⟩
        · rw [hρR u]
          exact ⟨(hσlt _ ih.1).2, ih.2.tail ⟨ih.1, Or.inr rfl⟩⟩
    have hex_a : ∀ w, ∃ a < 2 ^ A.arity,
        (ρ w, a, (σ (ρ w)).1, (σ (ρ w)).2) ∈ A.trans := by
      intro w
      have hmem := hreach (ρ w) (hρ_reach w).2
      simp only [ptaEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨⟨q, a, qL, qR⟩, ⟨ht, _, ha, _, _⟩, heq⟩ := hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨a, ha, ht⟩
    choose τ hτ using hex_a
    refine ⟨τ, fun w => (hτ w).1, ρ, hρ0 ▸ hinit, fun w => (hρ_reach w).1, fun w => ?_, fun dir => ?_⟩
    · rw [hρL w, hρR w]; exact (hτ w).2
    · refine hpar (fun k => ρ (treePath dir k)) rfl (fun k => ?_)
      refine ⟨(hρ_reach _).1, ?_⟩
      dsimp [treePath]
      cases dir k
      · rw [hρL]; exact Or.inl rfl
      · rw [hρR]; exact Or.inr rfl

/-! Part 4: Finite cycle check and Primrec emptiness test -/

-- Bake < n into adj and use a direct step-bounded reachability predicate.
def reachLe (n : ℕ) (adj : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
    reachLe n adj k u v ||
      (List.range n).any (fun w => reachLe n adj k u w && adj w v)

lemma reachLe_iff_exists_path (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v, adj u v = true → u < n ∧ v < n) (k u v : ℕ) :
    reachLe n adj k u v = true ↔
      ∃ m ≤ k, ∃ p : ℕ → ℕ, p 0 = u ∧ p m = v ∧ ∀ i < m, adj (p i) (p (i + 1)) = true := by
  induction k generalizing v with
  | zero =>
    simp only [reachLe, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, fun _ => u, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · rintro ⟨m, hm, p, h0, hm', _⟩
      have : m = 0 := Nat.eq_zero_of_le_zero hm
      subst this; rw [← h0, hm']
  | succ k ih =>
    simp only [reachLe, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (h | ⟨w, _, hr, ha⟩)
      · obtain ⟨m, hm, p, h0, hv, hp⟩ := (ih v).mp h
        exact ⟨m, by omega, p, h0, hv, hp⟩
      · obtain ⟨m, hm, p, h0, hw, hp⟩ := (ih w).mp hr
        refine ⟨m + 1, by omega, fun i => if i ≤ m then p i else v, by simp [h0], by simp, fun i hi => ?_⟩
        by_cases hlt : i < m
        · have h1 : i ≤ m := by omega
          have h2 : i + 1 ≤ m := by omega
          simp only [if_pos h1, if_pos h2]; exact hp i hlt
        · have him : i = m := by omega
          rw [him]
          simp only [le_refl, ite_true, show ¬ (m + 1 ≤ m) by omega, ite_false, hw]
          exact ha
    · rintro ⟨m, hm, p, h0, hv, hp⟩
      by_cases hle : m ≤ k
      · left; exact (ih v).mpr ⟨m, hle, p, h0, hv, hp⟩
      · have hmk : m = k + 1 := by omega
        subst hmk
        right
        have hstep := hp k (Nat.lt_succ_self k)
        rw [hv] at hstep
        refine ⟨p k, (hadj _ _ hstep).1, (ih (p k)).mpr ⟨k, le_rfl, p, h0, rfl, fun i hi => hp i (by omega)⟩, hstep⟩

lemma short_path_of_path {n : ℕ} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v, adj u v = true → u < n ∧ v < n)
    {u v : ℕ} {m : ℕ} {p : ℕ → ℕ}
    (h0 : p 0 = u) (hm : p m = v) (hp : ∀ i < m, adj (p i) (p (i + 1)) = true) :
    ∃ m' ≤ n, (m > 0 → m' > 0) ∧ ∃ p' : ℕ → ℕ,
      p' 0 = u ∧ p' m' = v ∧ ∀ i < m', adj (p' i) (p' (i + 1)) = true := by
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hle : m ≤ n
    · exact ⟨m, hle, id, p, h0, hm, hp⟩
    · -- Since m > n, the n+1 values p 0, ..., p n are all < n, so by pigeonhole two coincide
      have hlt : ∀ i : Fin (n + 1), p i.val < n := fun i => (hadj _ _ (hp i.val (by omega))).1
      let f : Fin (n + 1) → Fin n := fun i => ⟨p i.val, hlt i⟩
      have hnotinj : ¬ Function.Injective f := by
        intro hinj
        have := Fintype.card_le_of_injective f hinj
        simp at this
      rw [Function.Injective] at hnotinj
      push_neg at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hij_val : p i.val = p j.val := congrArg Fin.val hij_eq
      wlog hlt_ij : i.val < j.val generalizing i j
      · exact this j i hij_eq.symm hij_ne.symm hij_val.symm (by
          have : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
          omega)
      let d := j.val - i.val
      have hd : 0 < d := by omega
      let q : ℕ → ℕ := fun t => if t ≤ i.val then p t else p (t + d)
      have hq0 : q 0 = u := by simp [q, h0]
      have hqm : q (m - d) = v := by
        simp only [q]
        have hgt : ¬ (m - d ≤ i.val) := by omega
        rw [if_neg hgt, show m - d + d = m by omega, hm]
      have hqp : ∀ t < m - d, adj (q t) (q (t + 1)) = true := by
        intro t ht
        simp only [q]
        by_cases h1 : t < i.val
        · simp only [show t ≤ i.val by omega, ite_true, show t + 1 ≤ i.val by omega]
          exact hp t (by omega)
        · by_cases h2 : t = i.val
          · subst h2
            simp only [le_refl, ite_true, show ¬ (i.val + 1 ≤ i.val) by omega, ite_false]
            rw [hij_val, show i.val + 1 + d = j.val + 1 by omega]
            exact hp j.val (by omega)
          · simp only [show ¬ (t ≤ i.val) by omega, ite_false, show ¬ (t + 1 ≤ i.val) by omega]
            rw [show t + 1 + d = (t + d) + 1 by omega]
            exact hp (t + d) (by omega)
      have hmd_pos : 0 < m - d := by omega
      obtain ⟨m', hm', hpos, p', hp0, hpm', hpp⟩ := ih (m - d) (by omega) hq0 hqm hqp
      exact ⟨m', hm', fun _ => hpos hmd_pos, p', hp0, hpm', hpp⟩

def posReach (n : ℕ) (adj : ℕ → ℕ → Bool) (u v : ℕ) : Bool :=
  (List.range n).any (fun w => adj u w && reachLe n adj n w v)

lemma posReach_iff (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v, adj u v = true → u < n ∧ v < n) (u v : ℕ) :
    posReach n adj u v = true ↔
      ∃ m > 0, ∃ p : ℕ → ℕ, p 0 = u ∧ p m = v ∧ ∀ i < m, adj (p i) (p (i + 1)) = true := by
  simp only [posReach, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    reachLe_iff_exists_path n adj hadj]
  constructor
  · rintro ⟨w, _, ha, m, _, p, h0, hv, hp⟩
    refine ⟨m + 1, Nat.succ_pos m, fun i => match i with | 0 => u | k + 1 => p k,
      rfl, hv, fun i hi => ?_⟩
    cases i with
    | zero => simpa [h0] using ha
    | succ k => exact hp k (by omega)
  · rintro ⟨m, hm, p, h0, hv, hp⟩
    obtain ⟨m', hm'le, hm'pos, p', hp0, hpv, hpp⟩ := short_path_of_path hadj h0 hv hp
    have h1 := hpp 0 (hm'pos hm)
    rw [hp0] at h1
    refine ⟨p' 1, (hadj _ _ h1).2, h1, m' - 1, by omega, fun i => p' (i + 1), rfl, ?_, fun i hi => ?_⟩
    · dsimp only
      have : m' - 1 + 1 = m' := by omega
      rw [this]; exact hpv
    · exact hpp (i + 1) (by omega)

def decodeStrat (n code q : ℕ) : ℕ × ℕ :=
  let b := n * n
  let cell := if b = 0 then 0 else (code / b ^ q) % b
  (if n = 0 then 0 else cell / n, if n = 0 then 0 else cell % n)

def stratAdj (n code : ℕ) (u v : ℕ) : Bool :=
  decide (u < n ∧ v < n ∧ (v = (decodeStrat n code u).1 ∨ v = (decodeStrat n code u).2))

def stratAdjGe (n : ℕ) (prio : List ℕ) (code c : ℕ) (u v : ℕ) : Bool :=
  stratAdj n code u v && decide (c ≤ prio.getD u 0 ∧ c ≤ prio.getD v 0)

def checkStrat (A : PTA) (q₀ code : ℕ) : Bool :=
  let n := A.states
  let es := ptaEdges A
  let adj := stratAdj n code
  decide (q₀ < n) &&
  (List.range n).all (fun q =>
    if reachLe n adj n q₀ q then
      let s := decodeStrat n code q
      decide ((q, s.1, s.2) ∈ es) &&
      (if A.prio.getD q 0 % 2 = 1 then
        !posReach n (stratAdjGe n A.prio code (A.prio.getD q 0)) q q
      else true)
    else true)

def ptaEmptyBool (A : PTA) : Bool :=
  let n := A.states
  let bound := (n * n) ^ n
  A.init.any (fun q₀ => (List.range bound).any (fun code => checkStrat A q₀ code))

lemma exists_code_of_strat {n : ℕ} (hn : 0 < n) (σ : ℕ → ℕ × ℕ)
    (hσ : ∀ q < n, (σ q).1 < n ∧ (σ q).2 < n) :
    ∃ code < (n * n) ^ n, ∀ q < n, decodeStrat n code q = σ q := by
  let b := n * n
  have hb : 0 < b := Nat.mul_pos hn hn
  suffices ∀ m ≤ n, ∃ code < b ^ m, ∀ q < m, (code / b ^ q) % b = (σ q).1 * n + (σ q).2 by
    obtain ⟨code, hcode, hdig⟩ := this n le_rfl
    refine ⟨code, hcode, fun q hq => ?_⟩
    have hd := hdig q hq
    have hlt := hσ q hq
    have hdiv : ((σ q).1 * n + (σ q).2) / n = (σ q).1 := by
      rw [Nat.mul_comm (σ q).1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt.2, Nat.add_zero]
    have hmod : ((σ q).1 * n + (σ q).2) % n = (σ q).2 := by
      rw [Nat.mul_comm (σ q).1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt.2]
    unfold decodeStrat
    have hbn' : n * n ≠ 0 := by omega
    have hnn : n ≠ 0 := by omega
    simp only [if_neg hbn', if_neg hnn]
    change (((code / b ^ q) % b) / n, ((code / b ^ q) % b) % n) = σ q
    rw [hd, hdiv, hmod]
  intro m hm
  induction m with
  | zero => exact ⟨0, by simp, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨c, hc, hdig⟩ := ih (by omega)
    let digit := (σ m).1 * n + (σ m).2
    have hltm := hσ m (by omega)
    have hdigit_lt : digit < b := by
      dsimp [digit, b]
      have : (σ m).1 * n + (σ m).2 < (σ m).1 * n + n := Nat.add_lt_add_left hltm.2 _
      have : ((σ m).1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hltm.1
      nlinarith
    let c' := c + digit * b ^ m
    have hc' : c' < b ^ (m + 1) := by
      dsimp [c']
      rw [pow_succ']
      have : digit * b ^ m + b ^ m = (digit + 1) * b ^ m := by ring
      have : (digit + 1) * b ^ m ≤ b * b ^ m := Nat.mul_le_mul_right _ hdigit_lt
      omega
    refine ⟨c', hc', fun q hq => ?_⟩
    by_cases hqm : q < m
    · have hpow : b ^ m = b ^ q * b ^ (m - q) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : c' / b ^ q = c / b ^ q + digit * b ^ (m - q) := by
        dsimp [c']
        rw [hpow, ← mul_assoc, mul_comm digit (b ^ q), mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.pow_pos hb)]
      rw [hdiv]
      have hge1 : 1 ≤ m - q := by omega
      have hbm : b ∣ b ^ (m - q) := by
        rw [show m - q = (m - q - 1) + 1 by omega, pow_succ]
        exact dvd_mul_left b _
      obtain ⟨k, hk⟩ := hbm
      rw [hk, ← mul_assoc, mul_comm digit b, mul_assoc, Nat.add_mul_mod_self_left]
      exact hdig q hqm
    · have hqe : q = m := by omega
      subst hqe
      dsimp [c']
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt hc, Nat.zero_add,
        Nat.mod_eq_of_lt hdigit_lt]

lemma checkStrat_iff (A : PTA) (q₀ code : ℕ) (hinit : q₀ ∈ A.init) :
    checkStrat A q₀ code = true ↔ MemStrategyOK A q₀ (decodeStrat A.states code) := by
  let n := A.states
  let σ := decodeStrat n code
  let adj := stratAdj n code
  have hadj_lt : ∀ u v, adj u v = true → u < n ∧ v < n := by
    intro u v h
    simp only [adj, stratAdj, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  have hσ_lt : ∀ q < n, (σ q).1 < n ∧ (σ q).2 < n := by
    intro q hq
    have hn : 0 < n := by omega
    have hnn : n ≠ 0 := by omega
    have hbn : n * n ≠ 0 := by positivity
    simp only [σ, decodeStrat, if_neg hbn, if_neg hnn]
    refine ⟨?_, Nat.mod_lt _ hn⟩
    exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hn hn))
  let step := fun u v => u < n ∧ (v = (σ u).1 ∨ v = (σ u).2)
  have hstep_iff : ∀ u v, step u v ↔ adj u v = true := by
    intro u v
    simp only [step, adj, stratAdj, decide_eq_true_eq]
    constructor
    · rintro ⟨hu, h | h⟩
      · exact ⟨hu, h ▸ (hσ_lt u hu).1, Or.inl h⟩
      · exact ⟨hu, h ▸ (hσ_lt u hu).2, Or.inr h⟩
    · rintro ⟨hu, _, h⟩; exact ⟨hu, h⟩
  have hreach_iff : ∀ q, reachLe n adj n q₀ q = true ↔ Relation.ReflTransGen step q₀ q := by
    intro q
    rw [reachLe_iff_exists_path n adj hadj_lt]
    constructor
    · rintro ⟨m, hm, p, h0, hq, hp⟩
      clear hm
      subst h0; subst hq
      induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        exact (ih (fun i hi => hp i (by omega))).tail ((hstep_iff _ _).mpr (hp k (Nat.lt_succ_self k)))
    · intro hrt
      have hex : ∃ m, ∃ p : ℕ → ℕ, p 0 = q₀ ∧ p m = q ∧ ∀ i < m, adj (p i) (p (i + 1)) = true := by
        induction hrt with
        | refl => exact ⟨0, fun _ => q₀, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
        | @tail b c _ hbc ih =>
          obtain ⟨m, p, h0, hb, hp⟩ := ih
          refine ⟨m + 1, fun i => if i ≤ m then p i else c, by simp [h0], by simp, fun i hi => ?_⟩
          by_cases hlt : i < m
          · simp only [show i ≤ m by omega, ite_true, show i + 1 ≤ m by omega]; exact hp i hlt
          · have him : i = m := by omega
            rw [him]
            simp only [le_refl, ite_true, show ¬ (m + 1 ≤ m) by omega, ite_false, hb]
            exact (hstep_iff _ _).mp hbc
      obtain ⟨m, p, h0, hq, hp⟩ := hex
      obtain ⟨m', hm', _, p', hp0, hpq, hpp⟩ := short_path_of_path hadj_lt h0 hq hp
      exact ⟨m', hm', p', hp0, hpq, hpp⟩
  constructor
  · intro hchk
    simp only [checkStrat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hchk
    obtain ⟨hq₀, hall⟩ := hchk
    refine ⟨hinit, hq₀, hσ_lt, ?_, ?_⟩
    · intro q hrt
      have hqlt : q < n := by
        cases hrt with
        | refl => exact hq₀
        | tail _ hst => exact (hadj_lt _ _ ((hstep_iff _ _).mp hst)).2
      have hq := hall q hqlt
      have hr : reachLe n adj n q₀ q = true := (hreach_iff q).mpr hrt
      dsimp only [n, adj] at hr
      simp only [hr, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hq
      exact hq.1
    · intro π hπ0 hsteps
      have hπlt : ∀ k, π k < n := fun k => (hsteps k).1
      let seq : ℕ → Fin n := fun k => ⟨π k, hπlt k⟩
      let pf : Fin n → ℕ := fun v => A.prio.getD v.val 0
      rw [show (fun k => A.prio.getD (π k) 0) = fun k => pf (seq k) from rfl,
        parityGood_iff_not_parityOdd pf seq]
      rintro ⟨c, hodd, hinf, N, hge⟩
      -- Pick a vertex q with pf q = c visited at least twice after N
      have hfin_v : ∃ i ≥ N, ∃ j > i, π i = π j ∧ A.prio.getD (π i) 0 = c := by
        -- Infinitely many k ≥ N have A.prio.getD (π k) 0 = c; values π k < n so two repeat
        have hstep_ex : ∀ r, ∃ k ≥ r, A.prio.getD (π k) 0 = c := hinf
        let g : ℕ → ℕ := Nat.rec (Classical.choose (hstep_ex N))
          (fun _ prev => Classical.choose (hstep_ex (prev + 1)))
        have hg_ge : ∀ r, N ≤ g r ∧ A.prio.getD (π (g r)) 0 = c := by
          intro r
          induction r with
          | zero => exact Classical.choose_spec (hstep_ex N)
          | succ s ih =>
            have hs := Classical.choose_spec (hstep_ex (g s + 1))
            have hgs : g (s + 1) = Classical.choose (hstep_ex (g s + 1)) := rfl
            rw [hgs]
            exact ⟨by omega, hs.2⟩
        have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun s => by
          have hs := Classical.choose_spec (hstep_ex (g s + 1))
          have hgs : g (s + 1) = Classical.choose (hstep_ex (g s + 1)) := rfl
          rw [hgs]
          omega
        let f : Fin (n + 1) → Fin n := fun r => ⟨π (g r.val), hπlt _⟩
        have hni : ¬ Function.Injective f := by
          intro hi; have := Fintype.card_le_of_injective f hi; simp at this
        rw [Function.Injective] at hni; push_neg at hni
        obtain ⟨a, b, hab, hne⟩ := hni
        have hval : π (g a.val) = π (g b.val) := congrArg Fin.val hab
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact ⟨g a.val, (hg_ge a.val).1, g b.val, hg_mono hlt, hval, (hg_ge a.val).2⟩
        · exact ⟨g b.val, (hg_ge b.val).1, g a.val, hg_mono hgt, hval.symm, (hg_ge b.val).2⟩
      obtain ⟨i, hiN, j, hij, hπeq, hpc⟩ := hfin_v
      have hreach_i : Relation.ReflTransGen step q₀ (π i) := by
        rw [← hπ0]
        clear hiN hij hπeq hpc
        induction i with
        | zero => exact Relation.ReflTransGen.refl
        | succ k ih => exact ih.tail (hsteps k)
      have hq := hall (π i) (hπlt i)
      have hr : reachLe n adj n q₀ (π i) = true := (hreach_iff (π i)).mpr hreach_i
      have hmod : A.prio.getD (π i) 0 % 2 = 1 := by rw [hpc]; exact Nat.odd_iff.mp hodd
      dsimp only [n, adj] at hr
      simp only [hr, ite_true, hmod, Bool.and_eq_true, Bool.not_eq_true'] at hq
      have hge_lt : ∀ u v, stratAdjGe n A.prio code c u v = true → u < n ∧ v < n := by
        intro u v h
        simp only [stratAdjGe, Bool.and_eq_true] at h
        exact hadj_lt u v h.1
      have hpos : posReach n (stratAdjGe n A.prio code c) (π i) (π i) = true := by
        rw [posReach_iff n _ hge_lt]
        refine ⟨j - i, by omega, fun t => π (i + t), by simp, by dsimp only; rw [Nat.add_sub_of_le (by omega), hπeq],
          fun t ht => ?_⟩
        simp only [stratAdjGe, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(hstep_iff _ _).mp (hsteps (i + t)), hge (i + t) (by omega), hge (i + t + 1) (by omega)⟩
      rw [hpc] at hq
      exact absurd hpos (by rw [hq.2]; decide)
  · rintro ⟨_, hq₀, _, hreach, hpar⟩
    simp only [checkStrat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨hq₀, fun q hqlt => ?_⟩
    by_cases hr : reachLe n adj n q₀ q = true
    · have hr' : reachLe A.states (stratAdj A.states code) A.states q₀ q = true := hr
      simp only [hr', ite_true, Bool.and_eq_true, decide_eq_true_eq]
      have hrt : Relation.ReflTransGen step q₀ q := (hreach_iff q).mp hr
      refine ⟨hreach q hrt, ?_⟩
      by_cases hmod : A.prio.getD q 0 % 2 = 1
      · simp only [hmod, ite_true, Bool.not_eq_true']
        by_contra hpos
        simp only [Bool.not_eq_false] at hpos
        let c := A.prio.getD q 0
        have hge_lt : ∀ u v, stratAdjGe n A.prio code c u v = true → u < n ∧ v < n := by
          intro u v h; simp only [stratAdjGe, Bool.and_eq_true] at h; exact hadj_lt u v h.1
        obtain ⟨m, hm, p, hp0, hpm, hpp⟩ := (posReach_iff n _ hge_lt q q).mp hpos
        -- Prepend path from q₀ to q, then loop p
        obtain ⟨k, _, pre, hpre0, hpreq, hprep⟩ := (reachLe_iff_exists_path n adj hadj_lt n q₀ q).mp hr
        let π : ℕ → ℕ := fun t => if t ≤ k then pre t else p ((t - k) % m)
        have hπ0 : π 0 = q₀ := by simp [π, hpre0]
        have hπsteps : ∀ t, step (π t) (π (t + 1)) := by
          intro t
          apply (hstep_iff _ _).mpr
          simp only [π]
          by_cases h1 : t < k
          · simp only [show t ≤ k by omega, ite_true, show t + 1 ≤ k by omega]
            exact hprep t h1
          · by_cases h2 : t = k
            · rw [h2]
              simp only [le_refl, ite_true, show ¬ (k + 1 ≤ k) by omega, ite_false, hpreq]
              have h1m : (k + 1 - k) % m = 1 % m := by congr 1; omega
              rw [h1m]
              have h0step := hpp 0 hm
              simp only [stratAdjGe, Bool.and_eq_true] at h0step
              by_cases hm1 : m = 1
              · subst hm1; simpa [hp0, hpm] using h0step.1
              · rw [Nat.mod_eq_of_lt (by omega)]; simpa [hp0] using h0step.1
            · simp only [show ¬ (t ≤ k) by omega, ite_false, show ¬ (t + 1 ≤ k) by omega]
              let r := (t - k) % m
              have hr_lt : r < m := Nat.mod_lt _ hm
              have hrstep := hpp r hr_lt
              simp only [stratAdjGe, Bool.and_eq_true] at hrstep
              have hnext : (t + 1 - k) % m = (r + 1) % m := by
                rw [show t + 1 - k = (t - k) + 1 by omega, Nat.add_mod (t - k) 1, Nat.add_mod r 1,
                  show r % m = (t - k) % m from Nat.mod_mod _ _]
              rw [hnext]
              by_cases hlast : r + 1 = m
              · have hnext0 : (r + 1) % m = 0 := by rw [hlast, Nat.mod_self]
                rw [hnext0, hp0, ← hpm]
                have hstep' : stratAdj n code (p r) (p m) = true := hlast ▸ hrstep.1
                exact hstep'
              · rw [show (r + 1) % m = r + 1 from Nat.mod_eq_of_lt (by omega)]
                exact hrstep.1
        have hg := hpar π hπ0 hπsteps
        have hodd_c : Odd c := Nat.odd_iff.mpr hmod
        have ho : ParityOdd (fun t => A.prio.getD (π t) 0) := by
          refine ⟨c, hodd_c, fun N => ?_, k + 1, fun t ht => ?_⟩
          · let j := (N + 1) * m + k
            refine ⟨j, by dsimp only [j]; nlinarith, ?_⟩
            have hnotle : ¬ (j ≤ k) := by dsimp only [j]; nlinarith
            simp only [π, if_neg hnotle]
            rw [show j - k = (N + 1) * m by dsimp only [j]; omega, Nat.mul_mod_left, hp0]
          · have hnotle : ¬ (t ≤ k) := by omega
            simp only [π, if_neg hnotle]
            have hr_lt : (t - k) % m < m := Nat.mod_lt _ hm
            have hs := hpp ((t - k) % m) hr_lt
            simp only [stratAdjGe, Bool.and_eq_true, decide_eq_true_eq] at hs
            exact hs.2.1
        exact parityWin_not_both hg ho
      · simp only [hmod, ite_false]
    · have hr' : ¬ reachLe A.states (stratAdj A.states code) A.states q₀ q = true := hr
      simp [hr']

lemma ptaEmptyBool_iff (A : PTA) :
    ptaEmptyBool A = true ↔
      ∃ τ : List Bool → ℕ, (∀ w, τ w < 2 ^ A.arity) ∧ PTA.Accepts A τ := by
  rw [pta_accepts_iff_memStrategy]
  simp only [ptaEmptyBool, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨q₀, hinit, code, _, hchk⟩
    exact ⟨q₀, decodeStrat A.states code, (checkStrat_iff A q₀ code hinit).mp hchk⟩
  · rintro ⟨q₀, σ, hok⟩
    have hn : 0 < A.states := by have := hok.2.1; omega
    obtain ⟨code, hcode, heq⟩ := exists_code_of_strat hn σ hok.2.2.1
    refine ⟨q₀, hok.1, code, hcode, (checkStrat_iff A q₀ code hok.1).mpr ?_⟩
    obtain ⟨hinit, hlt0, hσlt, hreach, hpar⟩ := hok
    have hstep_eq : ∀ u v, (u < A.states ∧ (v = (decodeStrat A.states code u).1 ∨
        v = (decodeStrat A.states code u).2)) ↔
        (u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)) := by
      intro u v
      constructor <;> rintro ⟨hu, h⟩ <;> [rw [heq u hu] at h; rw [← heq u hu] at h] <;> exact ⟨hu, h⟩
    have hrt_eq : ∀ q,
        Relation.ReflTransGen (fun u v => u < A.states ∧ (v = (decodeStrat A.states code u).1 ∨
          v = (decodeStrat A.states code u).2)) q₀ q ↔
        Relation.ReflTransGen (fun u v => u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)) q₀ q := by
      intro q
      have : (fun u v => u < A.states ∧ (v = (decodeStrat A.states code u).1 ∨
          v = (decodeStrat A.states code u).2)) =
          (fun u v => u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)) := by
        funext u v; exact propext (hstep_eq u v)
      rw [this]
    refine ⟨hinit, hlt0, fun q hq => by rw [heq q hq]; exact hσlt q hq, ?_, ?_⟩
    · intro q hrt
      have hrt' := (hrt_eq q).mp hrt
      have hqlt : q < A.states := by
        cases hrt' with
        | refl => exact hlt0
        | tail _ h => rcases h.2 with rfl | rfl; exact (hσlt _ h.1).1; exact (hσlt _ h.1).2
      rw [heq q hqlt]
      exact hreach q hrt'
    · intro π hπ0 hsteps
      exact hpar π hπ0 (fun k => (hstep_eq _ _).mp (hsteps k))

/-! Part 5: Primrec proof for ptaEmptyBool -/

private lemma primrec_pow : Primrec₂ (fun a n : ℕ => a ^ n) := by
  have h : (fun p : ℕ × ℕ => p.1 ^ p.2) = fun p => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v * p.1) p.2 := by
    funext ⟨a, n⟩
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih]
  rw [show (fun a n : ℕ => a ^ n) = fun a n => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v * a) n from
    funext fun a => funext fun n => congrFun h (a, n)]
  exact Primrec.to₂ (Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))))

private lemma primrec_list_range : Primrec List.range := by
  have h : List.range = fun n => (Nat.rec (motive := fun _ => List ℕ) [] (fun m acc => m :: acc) n).reverse := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => simp only [List.range_succ, ih, List.reverse_cons]
  rw [h]
  exact Primrec.list_reverse.comp
    (Primrec.nat_rec' Primrec.id (Primrec.const ([] : List ℕ))
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

private lemma primrec_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have h : (fun a => (f a).any (p a)) =
      fun a => List.rec (motive := fun _ => Bool) false (fun x _ acc => p a x || acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const false)
    (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const true)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have h : (fun a => (f a).all (p a)) =
      fun a => List.rec (motive := fun _ => Bool) true (fun x _ acc => bif p a x then acc else false) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => cases hpx : p a x <;> simp [hpx, ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const true)
    (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const false)))

private lemma primrec_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h : (fun a => (f a).filter (p a)) =
      fun a => List.rec (motive := fun _ => List β) [] (fun x _ acc => bif p a x then x :: acc else acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [List.filter_cons, ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const [])
    (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_list_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → γ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).map (g a)) := by
  have h : (fun a => (f a).map (g a)) =
      fun a => List.rec (motive := fun _ => List γ) [] (fun x _ acc => g a x :: acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const [])
    (Primrec.to₂ (Primrec.list_cons.comp
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_lt_b : Primrec₂ (fun a b : ℕ => decide (a < b)) :=
  Primrec.to₂ (PrimrecPred.decide Primrec.nat_lt)

private lemma primrec_le_b : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) :=
  Primrec.to₂ (PrimrecPred.decide Primrec.nat_le)

private lemma primrec_eq_b {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => decide (a = b)) :=
  Primrec.to₂ (PrimrecPred.decide Primrec.eq)

private lemma primrec_and_b : Primrec₂ (fun a b : Bool => a && b) := by
  change Primrec (fun p : Bool × Bool => p.1 && p.2)
  refine Primrec.of_eq (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)) ?_
  rintro ⟨a, b⟩; cases a <;> rfl

private lemma primrec_or_b : Primrec₂ (fun a b : Bool => a || b) := by
  change Primrec (fun p : Bool × Bool => p.1 || p.2)
  refine Primrec.of_eq (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd) ?_
  rintro ⟨a, b⟩; cases a <;> rfl

private lemma primrec_not_b : Primrec (fun a : Bool => !a) := by
  refine Primrec.of_eq (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)) ?_
  intro a; cases a <;> rfl

private lemma primrec_getD0 : Primrec₂ (fun l : List ℕ => fun q : ℕ => l.getD q 0) := by
  change Primrec (fun p : List ℕ × ℕ => p.1.getD p.2 0)
  refine Primrec.of_eq
    (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const 0) (Primrec.to₂ Primrec.snd)) ?_
  rintro ⟨l, q⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases l[q]? <;> rfl

private lemma primrec_pta_arity : Primrec PTA.arity := Primrec.fst.comp Primrec.of_equiv
private lemma primrec_pta_states : Primrec PTA.states := (Primrec.fst.comp Primrec.snd).comp Primrec.of_equiv
private lemma primrec_pta_init : Primrec PTA.init := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.of_equiv
private lemma primrec_pta_prio : Primrec PTA.prio :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.of_equiv
private lemma primrec_pta_trans : Primrec PTA.trans :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.of_equiv

private lemma primrec_ptaEdges : Primrec ptaEdges := by
  unfold ptaEdges
  refine primrec_list_map ?_
    ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine primrec_list_filter primrec_pta_trans ?_
  have hs : Primrec (fun p : PTA × (ℕ × ℕ × ℕ × ℕ) => p.1.states) := primrec_pta_states.comp Primrec.fst
  have ha : Primrec (fun p : PTA × (ℕ × ℕ × ℕ × ℕ) => 2 ^ p.1.arity) :=
    primrec_pow.comp (Primrec.const 2) (primrec_pta_arity.comp Primrec.fst)
  have c1 := primrec_lt_b.comp (Primrec.fst.comp Primrec.snd) hs
  have c2 := primrec_lt_b.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) ha
  have c3 := primrec_lt_b.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hs
  have c4 := primrec_lt_b.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hs
  exact Primrec.of_eq
    (primrec_and_b.comp c1 (primrec_and_b.comp c2 (primrec_and_b.comp c3 c4)))
    (fun ⟨A, t⟩ => by
      by_cases h1 : t.1 < A.states <;> by_cases h2 : t.2.1 < 2 ^ A.arity <;>
        by_cases h3 : t.2.2.1 < A.states <;> by_cases h4 : t.2.2.2 < A.states <;>
        simp [h1, h2, h3, h4])

private lemma primrec_decodeStrat : Primrec (fun p : (ℕ × ℕ) × ℕ => decodeStrat p.1.1 p.1.2 p.2) := by
  unfold decodeStrat
  have hn : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hcode : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hq : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
  have hb := Primrec.nat_mul.comp hn hn
  have hcell : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      if p.1.1 * p.1.1 = 0 then 0 else (p.1.2 / (p.1.1 * p.1.1) ^ p.2) % (p.1.1 * p.1.1)) :=
    Primrec.of_eq
      (Primrec.cond (primrec_eq_b.comp hb (Primrec.const 0))
        (Primrec.const 0)
        (Primrec.nat_mod.comp (Primrec.nat_div.comp hcode (primrec_pow.comp hb hq)) hb))
      (fun p => by by_cases h : p.1.1 * p.1.1 = 0 <;> simp [h])
  refine Primrec.pair ?_ ?_
  · exact Primrec.of_eq
      (Primrec.cond (primrec_eq_b.comp hn (Primrec.const 0))
        (Primrec.const 0) (Primrec.nat_div.comp hcell hn))
      (fun p => by by_cases h : p.1.1 = 0 <;> simp [h])
  · exact Primrec.of_eq
      (Primrec.cond (primrec_eq_b.comp hn (Primrec.const 0))
        (Primrec.const 0) (Primrec.nat_mod.comp hcell hn))
      (fun p => by by_cases h : p.1.1 = 0 <;> simp [h])

private lemma primrec_stratAdj : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => stratAdj p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hn : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have hcode : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have hu : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hdec := primrec_decodeStrat.comp ((hn.pair hcode).pair hu)
  have c1 := primrec_lt_b.comp hu hn
  have c2 := primrec_lt_b.comp hv hn
  have c3 := primrec_or_b.comp (primrec_eq_b.comp hv (Primrec.fst.comp hdec))
    (primrec_eq_b.comp hv (Primrec.snd.comp hdec))
  exact Primrec.of_eq (primrec_and_b.comp c1 (primrec_and_b.comp c2 c3))
    (fun ⟨⟨n, code⟩, ⟨u, v⟩⟩ => by
      simp only [stratAdj]
      by_cases h1 : u < n <;> by_cases h2 : v < n <;>
        by_cases h3 : v = (decodeStrat n code u).1 <;>
        by_cases h4 : v = (decodeStrat n code u).2 <;> simp [h1, h2, h3, h4])

private lemma primrec_stratAdjGe :
    Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      stratAdjGe p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  have hn : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hprio : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hcode : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hu : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hbase := primrec_stratAdj.comp ((hn.pair hcode).pair (hu.pair hv))
  have c1 := primrec_le_b.comp hc (primrec_getD0.comp hprio hu)
  have c2 := primrec_le_b.comp hc (primrec_getD0.comp hprio hv)
  exact Primrec.of_eq (primrec_and_b.comp hbase (primrec_and_b.comp c1 c2))
    (fun ⟨⟨⟨n, prio⟩, ⟨code, c⟩⟩, ⟨u, v⟩⟩ => by
      simp only [stratAdjGe]
      by_cases h1 : c ≤ prio.getD u 0 <;> by_cases h2 : c ≤ prio.getD v 0 <;> simp [h1, h2])

-- Reachability via a flat Boolean list representing the n × n matrix
private def reachList (n : ℕ) (adj : ℕ → ℕ → Bool) : ℕ → List Bool
  | 0 => (List.range (n * n)).map (fun idx => decide (idx / n = idx % n))
  | k + 1 =>
    let prev := reachList n adj k
    (List.range (n * n)).map (fun idx =>
      let u := idx / n
      let v := idx % n
      prev.getD idx false ||
        (List.range n).any (fun w => prev.getD (u * n + w) false && adj w v))

private lemma reachList_len (n : ℕ) (adj : ℕ → ℕ → Bool) (k : ℕ) :
    (reachList n adj k).length = n * n := by
  cases k <;> simp [reachList]

private lemma reachList_getD (n : ℕ) (adj : ℕ → ℕ → Bool) (k u v : ℕ) (hu : u < n) (hv : v < n) :
    (reachList n adj k).getD (u * n + v) false = reachLe n adj k u v := by
  have hn : 0 < n := by omega
  induction k generalizing u v with
  | zero =>
    have hidx : u * n + v < n * n := by
      have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
      nlinarith
    have hdiv : (u * n + v) / n = u := by
      rw [Nat.mul_comm u n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
    have hmod : (u * n + v) % n = v := by
      rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    simp only [reachList, reachLe, List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, List.getElem?_range hidx]
    simp [hdiv, hmod]
  | succ k ih =>
    have hidx : u * n + v < n * n := by
      have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
      nlinarith
    have hdiv : (u * n + v) / n = u := by
      rw [Nat.mul_comm u n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
    have hmod : (u * n + v) % n = v := by
      rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    simp only [reachList, reachLe, List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, List.getElem?_range hidx]
    simp only [Option.map_some, Option.getD_some, hdiv, hmod]
    have h1 := ih u v hu hv
    simp only [List.getD_eq_getElem?_getD] at h1
    rw [h1]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    refine exists_congr fun w => and_congr_right fun hwlt => ?_
    have h2 := ih u w hu hwlt
    simp only [List.getD_eq_getElem?_getD] at h2
    rw [h2]

private lemma primrec_getD_false : Primrec₂ (fun l : List Bool => fun idx : ℕ => l.getD idx false) := by
  change Primrec (fun p : List Bool × ℕ => p.1.getD p.2 false)
  refine Primrec.of_eq
    (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const false) (Primrec.to₂ Primrec.snd)) ?_
  rintro ⟨l, q⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases l[q]? <;> rfl

private lemma primrec_reachList {α : Type} [Primcodable α]
    {fn : α → ℕ} {fadj : α → ℕ × ℕ → Bool}
    (hfn : Primrec fn) (hfadj : Primrec₂ fadj) :
    Primrec (fun a => reachList (fn a) (fun u v => fadj a (u, v)) (fn a)) := by
  have hbase : Primrec (fun a =>
      (List.range (fn a * fn a)).map (fun idx => decide (idx / fn a = idx % fn a))) :=
    primrec_list_map (primrec_list_range.comp (Primrec.nat_mul.comp hfn hfn))
      (primrec_eq_b.comp
        (Primrec.nat_div.comp Primrec.snd (hfn.comp Primrec.fst))
        (Primrec.nat_mod.comp Primrec.snd (hfn.comp Primrec.fst)))
  have hstep : Primrec₂ (fun a : α => fun p : ℕ × List Bool =>
      (List.range (fn a * fn a)).map (fun idx =>
        p.2.getD idx false ||
          (List.range (fn a)).any (fun w =>
            p.2.getD ((idx / fn a) * fn a + w) false && fadj a (w, idx % fn a)))) := by
    refine primrec_list_map
      (primrec_list_range.comp (Primrec.nat_mul.comp (hfn.comp Primrec.fst) (hfn.comp Primrec.fst))) ?_
    have ha : Primrec (fun q : (α × (ℕ × List Bool)) × ℕ => q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hprev : Primrec (fun q : (α × (ℕ × List Bool)) × ℕ => q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hidx : Primrec (fun q : (α × (ℕ × List Bool)) × ℕ => q.2) := Primrec.snd
    refine primrec_or_b.comp (primrec_getD_false.comp hprev hidx) ?_
    refine primrec_list_any (primrec_list_range.comp (hfn.comp ha)) ?_
    have ha' : Primrec (fun r : ((α × (ℕ × List Bool)) × ℕ) × ℕ => r.1.1.1) := ha.comp Primrec.fst
    have hprev' : Primrec (fun r : ((α × (ℕ × List Bool)) × ℕ) × ℕ => r.1.1.2.2) := hprev.comp Primrec.fst
    have hidx' : Primrec (fun r : ((α × (ℕ × List Bool)) × ℕ) × ℕ => r.1.2) := hidx.comp Primrec.fst
    have hw : Primrec (fun r : ((α × (ℕ × List Bool)) × ℕ) × ℕ => r.2) := Primrec.snd
    have hn' := hfn.comp ha'
    have hu' := Primrec.nat_div.comp hidx' hn'
    have hv' := Primrec.nat_mod.comp hidx' hn'
    exact primrec_and_b.comp
      (primrec_getD_false.comp hprev' (Primrec.nat_add.comp (Primrec.nat_mul.comp hu' hn') hw))
      (hfadj.comp ha' (hw.pair hv'))
  have hrec := Primrec.nat_rec' hfn hbase hstep
  refine Primrec.of_eq hrec fun a => ?_
  suffices ∀ k, Nat.rec
      ((List.range (fn a * fn a)).map (fun idx => decide (idx / fn a = idx % fn a)))
      (fun _ prev => (List.range (fn a * fn a)).map (fun idx =>
        prev.getD idx false ||
          (List.range (fn a)).any (fun w =>
            prev.getD ((idx / fn a) * fn a + w) false && fadj a (w, idx % fn a)))) k =
      reachList (fn a) (fun u v => fadj a (u, v)) k from this (fn a)
  intro k
  induction k with
  | zero => rfl
  | succ m ih => simp only [reachList, ← ih]

private lemma primrec_reachLe_n {α : Type} [Primcodable α]
    {fn : α → ℕ} {fadj : α → ℕ × ℕ → Bool} {fu fv : α → ℕ}
    (hfn : Primrec fn) (hfadj : Primrec₂ fadj) (hfu : Primrec fu) (hfv : Primrec fv)
    (hbd : ∀ a, fu a < fn a ∧ fv a < fn a) :
    Primrec (fun a => reachLe (fn a) (fun u v => fadj a (u, v)) (fn a) (fu a) (fv a)) := by
  have hr := primrec_reachList hfn hfadj
  exact Primrec.of_eq
    (primrec_getD_false.comp hr (Primrec.nat_add.comp (Primrec.nat_mul.comp hfu hfn) hfv))
    (fun a => reachList_getD (fn a) (fun u v => fadj a (u, v)) (fn a) (fu a) (fv a)
      (hbd a).1 (hbd a).2)

private lemma primrec_mem_list {α β : Type} [Primcodable α] [Primcodable β] [DecidableEq β]
    {fl : α → List β} {fx : α → β} (hfl : Primrec fl) (hfx : Primrec fx) :
    Primrec (fun a => decide (fx a ∈ fl a)) := by
  have h : (fun a => decide (fx a ∈ fl a)) = fun a => (fl a).any (fun y => decide (fx a = y)) := by
    funext a
    by_cases hm : fx a ∈ fl a
    · simp only [hm, decide_true]; exact (List.any_eq_true.mpr ⟨fx a, hm, by simp⟩).symm
    · simp only [hm, decide_false]
      cases h2 : (fl a).any (fun y => decide (fx a = y))
      · rfl
      · obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h2
        simp only [decide_eq_true_eq] at heq
        exact absurd (heq ▸ hy) hm
  rw [h]
  exact primrec_list_any hfl (primrec_eq_b.comp (hfx.comp Primrec.fst) Primrec.snd)

private lemma primrec_rl_main_nat :
    Primrec (fun p : ℕ × ℕ => reachList p.1 (stratAdj p.1 p.2) p.1) :=
  primrec_reachList (fn := fun p : ℕ × ℕ => p.1)
    (fadj := fun p uv => stratAdj p.1 p.2 uv.1 uv.2)
    Primrec.fst primrec_stratAdj

private lemma primrec_rl_ge_nat :
    Primrec (fun p : (ℕ × List ℕ) × (ℕ × ℕ) =>
      reachList p.1.1 (stratAdjGe p.1.1 p.1.2 p.2.1 p.2.2) p.1.1) :=
  primrec_reachList (fn := fun p : (ℕ × List ℕ) × (ℕ × ℕ) => p.1.1)
    (fadj := fun p uv => stratAdjGe p.1.1 p.1.2 p.2.1 p.2.2 uv.1 uv.2)
    (Primrec.fst.comp Primrec.fst) primrec_stratAdjGe

private lemma primrec_pos_ge_nat :
    Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ =>
      (List.range r.1.1.1).any (fun w =>
        stratAdjGe r.1.1.1 r.1.1.2 r.1.2 (r.1.1.2.getD r.2 0) r.2 w &&
        (reachList r.1.1.1
          (stratAdjGe r.1.1.1 r.1.1.2 r.1.2 (r.1.1.2.getD r.2 0))
          r.1.1.1).getD (w * r.1.1.1 + r.2) false)) := by
  have hn : Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hprio : Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hcode : Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.2) := Primrec.snd.comp Primrec.fst
  have hq : Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.2) := Primrec.snd
  have hprio_q := primrec_getD0.comp hprio hq
  have hrl_ge := primrec_rl_ge_nat.comp ((hn.pair hprio).pair (hcode.pair hprio_q))
  refine primrec_list_any (primrec_list_range.comp hn) ?_
  have hr' : Primrec (fun s : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.1) := Primrec.fst
  have hw : Primrec (fun s : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.2) := Primrec.snd
  exact primrec_and_b.comp
    (primrec_stratAdjGe.comp
      ((((hn.comp hr').pair (hprio.comp hr')).pair ((hcode.comp hr').pair (hprio_q.comp hr'))).pair
        ((hq.comp hr').pair hw)))
    (primrec_getD_false.comp (hrl_ge.comp hr')
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hw (hn.comp hr')) (hq.comp hr')))

private lemma primrec_checkStrat_row_nat :
    Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
      if (reachList r.1.1.1.1 (stratAdj r.1.1.1.1 r.1.2.2) r.1.1.1.1).getD
          (r.1.2.1 * r.1.1.1.1 + r.2) false then
        let s := decodeStrat r.1.1.1.1 r.1.2.2 r.2
        decide ((r.2, s.1, s.2) ∈ r.1.1.2) &&
        (if r.1.1.1.2.getD r.2 0 % 2 = 1 then
          !((List.range r.1.1.1.1).any (fun w =>
            stratAdjGe r.1.1.1.1 r.1.1.1.2 r.1.2.2 (r.1.1.1.2.getD r.2 0) r.2 w &&
            (reachList r.1.1.1.1
              (stratAdjGe r.1.1.1.1 r.1.1.1.2 r.1.2.2 (r.1.1.1.2.getD r.2 0))
              r.1.1.1.1).getD (w * r.1.1.1.1 + r.2) false))
        else true)
      else true) := by
  have hn : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hprio : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hedges : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hq0 : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcode : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.2) :=
    Primrec.snd
  have hcond1 := primrec_getD_false.comp (primrec_rl_main_nat.comp (hn.pair hcode))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hq0 hn) hq)
  have hdec := primrec_decodeStrat.comp ((hn.pair hcode).pair hq)
  have hmem := primrec_mem_list hedges (hq.pair hdec)
  have hprio_q := primrec_getD0.comp hprio hq
  have hodd := primrec_eq_b.comp (Primrec.nat_mod.comp hprio_q (Primrec.const 2)) (Primrec.const 1)
  have hpos_ge := primrec_pos_ge_nat.comp (((hn.pair hprio).pair hcode).pair hq)
  have hodd_part : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
      if r.1.1.1.2.getD r.2 0 % 2 = 1 then
        !((List.range r.1.1.1.1).any (fun w =>
          stratAdjGe r.1.1.1.1 r.1.1.1.2 r.1.2.2 (r.1.1.1.2.getD r.2 0) r.2 w &&
          (reachList r.1.1.1.1
            (stratAdjGe r.1.1.1.1 r.1.1.1.2 r.1.2.2 (r.1.1.1.2.getD r.2 0))
            r.1.1.1.1).getD (w * r.1.1.1.1 + r.2) false))
      else true) :=
    Primrec.of_eq (Primrec.cond hodd (primrec_not_b.comp hpos_ge) (Primrec.const true))
      (fun r => by by_cases h : r.1.1.1.2.getD r.2 0 % 2 = 1 <;> simp [h])
  have hbody := primrec_and_b.comp hmem hodd_part
  refine Primrec.of_eq (Primrec.cond hcond1 hbody (Primrec.const true)) ?_
  intro r
  dsimp only
  cases (reachList r.1.1.1.1 (stratAdj r.1.1.1.1 r.1.2.2) r.1.1.1.1).getD
      (r.1.2.1 * r.1.1.1.1 + r.2) false
  · simp only [cond_false, ite_false, Bool.false_eq_true]
  · simp only [cond_true, ite_true, Prod.mk.eta]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private lemma primrec_checkStrat_nat :
    Primrec (fun p : ((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (p.2.1 < p.1.1.1) &&
      (List.range p.1.1.1).all (fun q =>
        if (reachList p.1.1.1 (stratAdj p.1.1.1 p.2.2) p.1.1.1).getD (p.2.1 * p.1.1.1 + q) false then
          let s := decodeStrat p.1.1.1 p.2.2 q
          decide ((q, s.1, s.2) ∈ p.1.2) &&
          (if p.1.1.2.getD q 0 % 2 = 1 then
            !((List.range p.1.1.1).any (fun w =>
              stratAdjGe p.1.1.1 p.1.1.2 p.2.2 (p.1.1.2.getD q 0) q w &&
              (reachList p.1.1.1
                (stratAdjGe p.1.1.1 p.1.1.2 p.2.2 (p.1.1.2.getD q 0))
                p.1.1.1).getD (w * p.1.1.1 + q) false))
          else true)
        else true)) := by
  have hn : Primrec (fun p : ((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hq0 : Primrec (fun p : ((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  exact primrec_and_b.comp (primrec_lt_b.comp hq0 hn)
    (primrec_list_all (primrec_list_range.comp hn) primrec_checkStrat_row_nat)

private lemma primrec_checkStrat :
    Primrec (fun p : (PTA × ℕ) × ℕ => checkStrat p.1.1 p.1.2 p.2) := by
  have hA : Primrec (fun p : (PTA × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hq0 : Primrec (fun p : (PTA × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hcode : Primrec (fun p : (PTA × ℕ) × ℕ => p.2) := Primrec.snd
  have hcomp := primrec_checkStrat_nat.comp
    ((((primrec_pta_states.comp hA).pair (primrec_pta_prio.comp hA)).pair (primrec_ptaEdges.comp hA)).pair
      (hq0.pair hcode))
  refine Primrec.of_eq hcomp ?_
  rintro ⟨⟨A, q₀⟩, code⟩
  dsimp only
  unfold checkStrat
  by_cases hq : q₀ < A.states
  · simp only [hq, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    refine forall_congr' fun q => imp_congr_right fun hqlt => ?_
    rw [reachList_getD A.states (stratAdj A.states code) A.states q₀ q hq hqlt]
    cases reachLe A.states (stratAdj A.states code) A.states q₀ q with
    | false => simp
    | true =>
      simp only [ite_true]
      by_cases hodd : A.prio.getD q 0 % 2 = 1
      · simp only [hodd, ite_true]
        have hpos : ((List.range A.states).any (fun w =>
            stratAdjGe A.states A.prio code (A.prio.getD q 0) q w &&
            (reachList A.states (stratAdjGe A.states A.prio code (A.prio.getD q 0)) A.states).getD (w * A.states + q) false)) =
            posReach A.states (stratAdjGe A.states A.prio code (A.prio.getD q 0)) q q := by
          unfold posReach
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range]
          refine exists_congr fun w => and_congr_right fun hwlt => ?_
          rw [reachList_getD A.states _ A.states w q hwlt hqlt]
        rw [hpos]
      · simp only [hodd, ite_false]
  · simp [hq]

private lemma primrec_ptaEmptyBool : Primrec ptaEmptyBool := by
  unfold ptaEmptyBool
  refine primrec_list_any primrec_pta_init ?_
  have hA : Primrec (fun p : PTA × ℕ => p.1) := Primrec.fst
  have hn := primrec_pta_states.comp hA
  have hbound := primrec_pow.comp (Primrec.nat_mul.comp hn hn) hn
  exact primrec_list_any (primrec_list_range.comp hbound) primrec_checkStrat

theorem primrec_ptaEmptyTuple :
    Primrec (fun t : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ) => ptaEmptyBool (PTA.ofTuple t)) :=
  primrec_ptaEmptyBool.comp Primrec.of_equiv_symm

theorem ptaEmptyTuple_iff (A : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) :
    ptaEmptyBool (PTA.ofTuple A) = true ↔
      ∃ (τ : List Bool → ℕ) (ρ : List Bool → ℕ),
        (∀ w, τ w < 2 ^ A.1) ∧
        ρ [] ∈ A.2.2.1 ∧ (∀ w, ρ w < A.2.1) ∧
        (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.2.2.2.2) ∧
        ∀ dir : ℕ → Bool,
          ParityGood (fun n => A.2.2.2.1.getD (ρ (List.ofFn (fun i : Fin n => dir i.val))) 0) := by
  rw [ptaEmptyBool_iff (PTA.ofTuple A)]
  simp only [PTA.ofTuple, PTA.Accepts, treePath_eq_ofFn]
  constructor
  · rintro ⟨τ, hlt, ρ, h1, h2, h3, h4⟩
    exact ⟨τ, ρ, hlt, h1, h2, h3, h4⟩
  · rintro ⟨τ, ρ, hlt, h1, h2, h3, h4⟩
    exact ⟨τ, hlt, ρ, h1, h2, h3, h4⟩

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2

theorem OMA.solution : OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.H2 :=
  ⟨fun t => OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2.ptaEmptyBool
      (OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2.PTA.ofTuple t),
   OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2.primrec_ptaEmptyTuple.to_comp,
   OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2.ptaEmptyTuple_iff⟩
