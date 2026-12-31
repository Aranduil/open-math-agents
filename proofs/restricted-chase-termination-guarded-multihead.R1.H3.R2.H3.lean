import OMAReductions.R_restricted_chase_termination_guarded_multihead_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy
-- Rabin complementation: positional determinacy of parity games, then a merging
-- determinisation of the word language of refuted branches, then primitive recursive tables.

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H3

def Good (p : ℕ → ℕ) : Prop :=
  ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)

lemma good_tail (p : ℕ → ℕ) (k : ℕ) : Good (fun n => p (n + k)) ↔ Good p := by
  constructor
  · rintro ⟨c, ec, h1, N, h2⟩
    refine ⟨c, ec, fun M => ?_, N + k, fun n hn => ?_⟩
    · obtain ⟨n, hn, e⟩ := h1 M
      exact ⟨n + k, by omega, e⟩
    · have := h2 (n - k) (by omega)
      simpa [Nat.sub_add_cancel (show k ≤ n by omega)] using this
  · rintro ⟨c, ec, h1, N, h2⟩
    refine ⟨c, ec, fun M => ?_, N, fun n hn => h2 _ (by omega)⟩
    obtain ⟨n, hn, e⟩ := h1 (M + k)
    exact ⟨n - k, by omega, by simpa [Nat.sub_add_cancel (show k ≤ n by omega)] using e⟩

section Game
variable {V : Type}

structure Reg (E : V → V → Prop) (own : V → Bool) (O : (ℕ → V) → Prop) (b : Bool)
    (U X Z : Set V) (σ : V → V) : Prop where
  sub : Z ⊆ U
  dis : ∀ v ∈ Z, v ∉ X
  me : ∀ v ∈ Z, own v = b → E v (σ v) ∧ (σ v ∈ Z ∨ σ v ∈ X)
  opp : ∀ v ∈ Z, own v ≠ b → ∀ v' ∈ U, E v v' → v' ∈ Z ∨ v' ∈ X
  play : ∀ π : ℕ → V, (∀ n, π n ∈ Z) → (∀ n, E (π n) (π (n+1))) →
    (∀ n, own (π n) = b → π (n+1) = σ (π n)) → O π

variable {E : V → V → Prop} {own : V → Bool} {O : (ℕ → V) → Prop} {b : Bool} {U X : Set V}

lemma reg_max (hO : ∀ π k, O (fun n => π (n + k)) → O π) :
    ∃ Z σ, Reg E own O b U X Z σ ∧ ∀ Z' σ', Reg E own O b U X Z' σ' → Z' ⊆ Z := by
  classical
  let I := {p : Set V × (V → V) // Reg E own O b U X p.1 p.2}
  obtain ⟨_, _⟩ := exists_wellOrder I
  let Z : Set V := {v | ∃ i : I, v ∈ i.1.1}
  have key : ∀ v, v ∈ Z → ∃ i : I, v ∈ i.1.1 ∧ ∀ j : I, v ∈ j.1.1 → i ≤ j := by
    rintro v ⟨i, hi⟩
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I)) {i : I | v ∈ i.1.1} ⟨i, hi⟩
    exact ⟨m, hm, fun j hj => not_lt.mp (hmin j hj)⟩
  choose m hm hmin using key
  have disj : ∀ v ∈ Z, v ∉ X := fun v ⟨i, hi⟩ => i.2.dis v hi
  have subU : Z ⊆ U := fun v ⟨i, hi⟩ => i.2.sub hi
  refine ⟨Z, fun v => if h : v ∈ Z then (m v h).1.2 v else v, ⟨subU, disj, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv ov
    simp only [hv, dif_pos]
    obtain ⟨e, h⟩ := (m v hv).2.me v (hm v hv) ov
    exact ⟨e, h.imp (fun h => ⟨_, h⟩) id⟩
  · intro v hv ov v' hv' e
    exact ((m v hv).2.opp v (hm v hv) ov v' hv' e).imp (fun h => ⟨_, h⟩) id
  · intro π hπ hE hσ
    let i := fun n => m (π n) (hπ n)
    have stay : ∀ n, ∀ j : I, π n ∈ j.1.1 → j = i n → π (n+1) ∈ j.1.1 := by
      rintro n j hj rfl
      by_cases ov : own (π n) = b
      · have e := hσ n ov
        simp only [hπ n, dif_pos] at e
        rcases ((i n).2.me (π n) hj ov).2 with h | h
        · rw [e]; exact h
        · rw [← e] at h
          exact absurd h (disj _ (hπ _))
      · exact ((i n).2.opp (π n) hj ov _ (subU (hπ _)) (hE n)).resolve_right (disj _ (hπ _))
    have anti : Antitone i := antitone_nat_of_succ_le fun n =>
      hmin _ _ _ (stay n (i n) (hm _ _) rfl)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := WellFounded.has_min (wellFounded_lt (α := I)) (Set.range i) ⟨_, 0, rfl⟩
    have const : ∀ n, i (n + k) = i k := fun n =>
      le_antisymm (anti (by omega)) (not_lt.mp (hk _ ⟨_, rfl⟩))
    apply hO π k
    refine (i k).2.play _ (fun n => ?_) (fun n => ?_) (fun n ov => ?_)
    · rw [← const n]; exact hm _ _
    · have := hE (n + k)
      simpa [Nat.add_right_comm] using this
    · have := hσ (n + k) ov
      simp only [hπ (n+k), dif_pos] at this
      rw [← const n]
      simpa [Nat.add_right_comm] using this
  · intro Z' σ' h v hv
    exact ⟨⟨(Z', σ'), h⟩, hv⟩

open Classical in
lemma reg_ext (hO : ∀ π k, O (fun n => π (n + k)) → O π) {Z Z' : Set V} {σ σ' : V → V}
    (h : Reg E own O b U X Z σ) (h' : Reg E own O b U (X ∪ Z) Z' σ') :
    Reg E own O b U X (Z ∪ Z') (fun v => if v ∈ Z then σ v else σ' v) := by
  have nZ : ∀ v ∈ Z', v ∉ Z := fun v hv hz => h'.dis v hv (Or.inr hz)
  have disj : ∀ v ∈ Z ∪ Z', v ∉ X := by
    rintro v (hv | hv)
    · exact h.dis v hv
    · exact fun hx => h'.dis v hv (Or.inl hx)
  refine ⟨Set.union_subset h.sub h'.sub, disj, ?_, ?_, ?_⟩
  · rintro v hv ov
    by_cases z : v ∈ Z
    · simp only [z, if_true]
      obtain ⟨e, g⟩ := h.me v z ov
      exact ⟨e, g.imp Or.inl id⟩
    · simp only [z, if_false]
      obtain ⟨e, g⟩ := h'.me v (hv.resolve_left z) ov
      refine ⟨e, ?_⟩
      rcases g with g | g | g
      exacts [Or.inl (Or.inr g), Or.inr g, Or.inl (Or.inl g)]
  · rintro v (hv | hv) ov v' hv' e
    · exact (h.opp v hv ov v' hv' e).imp Or.inl id
    · rcases h'.opp v hv ov v' hv' e with g | g | g
      exacts [Or.inl (Or.inr g), Or.inr g, Or.inl (Or.inl g)]
  · intro π hπ hE hσ
    by_cases ex : ∃ k, π k ∈ Z
    · obtain ⟨k, hk⟩ := ex
      have all : ∀ n, π (n + k) ∈ Z := by
        intro n
        induction n with
        | zero => simpa using hk
        | succ n ih =>
          have e : n + 1 + k = n + k + 1 := by omega
          rw [e]
          by_cases ov : own (π (n+k)) = b
          · have q := hσ (n+k) ov
            simp only [ih, if_true] at q
            have g := (h.me _ ih ov).2
            rw [← q] at g
            exact g.resolve_right (disj _ (hπ _))
          · refine (h.opp _ ih ov _ ?_ (hE _)).resolve_right (disj _ (hπ _))
            exact (Set.union_subset h.sub h'.sub) (hπ _)
      apply hO π k
      refine h.play _ all (fun n => ?_) (fun n ov => ?_)
      · simpa [Nat.add_right_comm] using hE (n+k)
      · have := hσ (n+k) ov
        simp only [all n, if_true] at this
        simpa [Nat.add_right_comm] using this
    · push Not at ex
      refine h'.play π (fun n => (hπ n).resolve_left (ex n)) hE (fun n ov => ?_)
      have := hσ n ov
      simpa only [ex n, if_false] using this

lemma reg_closed (hO : ∀ π k, O (fun n => π (n + k)) → O π) {Z : Set V} {σ : V → V}
    (h : Reg E own O b U X Z σ) (mx : ∀ Z' σ', Reg E own O b U X Z' σ' → Z' ⊆ Z)
    {v : V} (hv : v ∈ U) (hx : v ∉ X)
    (c : (own v = b ∧ ∃ v', (v' ∈ Z ∨ v' ∈ X) ∧ E v v') ∨
      (own v ≠ b ∧ ∀ v' ∈ U, E v v' → v' ∈ Z ∨ v' ∈ X)) : v ∈ Z := by
  classical
  by_contra hz
  have hxz : v ∉ X ∪ Z := by rintro (g | g) <;> contradiction
  have : ∃ τ, Reg E own O b U (X ∪ Z) {v} τ := by
    rcases c with ⟨ov, v', m, e⟩ | ⟨ov, all⟩
    · refine ⟨fun _ => v', by simpa using hv, by simpa using hxz, ?_, ?_, ?_⟩
      · rintro w rfl _
        exact ⟨e, Or.inr (m.elim Or.inr Or.inl)⟩
      · rintro w rfl g; exact absurd ov g
      · intro π hπ _ hσ
        exfalso
        have h0 : π 0 = v := hπ 0
        have h1 : π 1 = v := hπ 1
        have := hσ 0 (by rw [h0]; exact ov)
        simp only [zero_add, h1] at this
        rw [← this] at m
        exact m.elim hz hx
    · refine ⟨fun _ => v, by simpa using hv, by simpa using hxz, ?_, ?_, ?_⟩
      · rintro w rfl g; exact absurd g ov
      · rintro w rfl _ v' hv' e
        exact Or.inr ((all v' hv' e).elim Or.inr Or.inl)
      · intro π hπ hE _
        exfalso
        have h0 : π 0 = v := hπ 0
        have h1 : π 1 = v := hπ 1
        have := hE 0
        simp only [zero_add, h1, h0] at this
        exact (all v hv this).elim hz hx
  obtain ⟨τ, hτ⟩ := this
  exact hz (mx _ _ (reg_ext hO h hτ) (Or.inr rfl))

lemma reg_empty (σ : V → V) : Reg E own O b U X ∅ σ :=
  ⟨by simp, by simp, by simp, by simp, fun π h => (h 0).elim⟩

def Wn (pr : V → ℕ) (b : Bool) (π : ℕ → V) : Prop := Good (fun n => pr (π n)) ↔ b = true

lemma wn_tail (pr : V → ℕ) (b : Bool) (π : ℕ → V) (k : ℕ)
    (h : Wn pr b (fun n => π (n + k))) : Wn pr b π := by
  unfold Wn at *
  rwa [good_tail (fun n => pr (π n)) k] at h

theorem determined (E : V → V → Prop) (own : V → Bool) (pr : V → ℕ) : ∀ (k c : ℕ) (U : Set V),
    (∀ v ∈ U, ∃ v' ∈ U, E v v') → (∀ v ∈ U, c ≤ pr v ∧ pr v < c + k) →
    ∃ (Z : Bool → Set V) (σ : Bool → V → V),
      (∀ b, Reg E own (Wn pr b) b U ∅ (Z b) (σ b)) ∧ ∀ v ∈ U, ∃ b, v ∈ Z b := by
  classical
  intro k
  induction k with
  | zero =>
    intro c U _ hp
    exact ⟨fun _ => ∅, fun _ => id, fun b => reg_empty _, fun v hv => by have := hp v hv; omega⟩
  | succ k ih =>
    intro c U tot hp
    obtain ⟨b, hb⟩ : ∃ b : Bool, (Even c ↔ b = true) := ⟨decide (Even c), by simp⟩
    obtain ⟨X, σX, rX, mX⟩ := reg_max (E := E) (own := own) (b := !b) (U := U) (X := ∅)
      (O := Wn pr (!b)) (wn_tail pr (!b))
    have notb : ∀ v, own v ≠ b → own v = !b := fun v h => by
      cases b <;> cases h' : own v <;> simp_all
    have notb' : ∀ v, own v = b → own v ≠ !b := fun v h => by rw [h]; cases b <;> simp
    let U1 := U \ X
    have opU1 : ∀ v ∈ U1, own v ≠ b → ∀ v' ∈ U, E v v' → v' ∈ U1 := by
      intro v hv ov v' hv' e
      refine ⟨hv', fun hx => hv.2 ?_⟩
      exact reg_closed (wn_tail pr (!b)) rX mX hv.1 (by simp) (Or.inl ⟨notb v ov, v', Or.inl hx, e⟩)
    have totU1 : ∀ v ∈ U1, ∃ v' ∈ U1, E v v' := by
      intro v hv
      by_cases ov : own v = b
      · by_contra g
        push Not at g
        refine hv.2 (reg_closed (wn_tail pr (!b)) rX mX hv.1 (by simp) (Or.inr ⟨notb' v ov, ?_⟩))
        intro v' hv' e
        by_contra g'
        exact g v' ⟨hv', fun hx => g' (Or.inl hx)⟩ e
      · obtain ⟨v', hv', e⟩ := tot v hv.1
        exact ⟨v', opU1 v hv ov v' hv' e, e⟩
    let N : Set V := {v | v ∈ U1 ∧ pr v = c}
    have hF : ∀ (π : ℕ → V) (k : ℕ), (fun _ : ℕ → V => False) (fun n => π (n+k)) →
      (fun _ : ℕ → V => False) π := fun _ _ h => h
    obtain ⟨Y, σY, rY, mY⟩ := reg_max (E := E) (own := own) (b := b) (U := U1) (X := N)
      (O := fun _ => False) hF
    let U2 : Set V := {v | v ∈ U1 ∧ v ∉ N ∧ v ∉ Y}
    have bU2 : ∀ v ∈ U2, own v = b → ∀ v' ∈ U1, E v v' → v' ∈ U2 := by
      intro v hv ov v' hv' e
      by_contra g
      apply hv.2.2
      refine reg_closed hF rY mY hv.1 hv.2.1 (Or.inl ⟨ov, v', ?_, e⟩)
      by_contra g'
      push Not at g'
      exact g ⟨hv', g'.2, g'.1⟩
    have totU2 : ∀ v ∈ U2, ∃ v' ∈ U2, E v v' := by
      intro v hv
      by_cases ov : own v = b
      · obtain ⟨v', hv', e⟩ := totU1 v hv.1
        exact ⟨v', bU2 v hv ov v' hv' e, e⟩
      · by_contra g
        push Not at g
        apply hv.2.2
        refine reg_closed hF rY mY hv.1 hv.2.1 (Or.inr ⟨ov, fun v' hv' e => ?_⟩)
        by_contra g'
        push Not at g'
        exact g v' ⟨hv', g'.2, g'.1⟩ e
    obtain ⟨Z, σ, rZ, cov⟩ := ih (c+1) U2 totU2 (fun v hv => by
      have h1 := hp v hv.1.1
      have h2 : pr v ≠ c := fun e => hv.2.1 ⟨hv.1, e⟩
      omega)
    have r' : Reg E own (Wn pr (!b)) (!b) U (∅ ∪ X) (Z (!b)) (σ (!b)) := by
      have r := rZ (!b)
      refine ⟨fun v hv => (r.sub hv).1.1, fun v hv => ?_, fun v hv ov => ?_, fun v hv ov v' hv' e => ?_, r.play⟩
      · rw [Set.empty_union]; exact (r.sub hv).1.2
      · obtain ⟨e, g⟩ := r.me v hv ov
        exact ⟨e, Or.inl (g.resolve_right (by simp))⟩
      · rw [Set.empty_union]
        by_cases hx : v' ∈ X
        · exact Or.inr hx
        · have ov' : own v = b := by
            by_contra g; exact ov (notb v g)
          have := bU2 v (r.sub hv) ov' v' ⟨hv', hx⟩ e
          exact Or.inl ((r.opp v hv ov v' this e).resolve_right (by simp))
    have empt : ∀ v ∈ U2, v ∈ Z b := by
      intro v hv
      obtain ⟨b', hb'⟩ := cov v hv
      by_cases h : b' = b
      · rwa [h] at hb'
      · have : b' = !b := by cases b <;> cases b' <;> simp_all
        rw [this] at hb'
        exact absurd (mX _ _ (reg_ext (wn_tail pr (!b)) rX r') (Or.inr hb')) hv.1.2
    choose! nx hnx using totU1
    let s : V → V := fun v => if v ∈ Y then σY v else if v ∈ U2 then σ b v else nx v
    have rU1 : Reg E own (Wn pr b) b U ∅ U1 s := by
      refine ⟨fun v hv => hv.1, by simp, fun v hv ov => ?_, fun v hv ov v' hv' e =>
        Or.inl (opU1 v hv ov v' hv' e), ?_⟩
      · by_cases hy : v ∈ Y
        · obtain ⟨e, g⟩ := rY.me v hy ov
          simp only [s, hy, if_true]
          exact ⟨e, Or.inl (g.elim (fun g => rY.sub g) (fun g => g.1))⟩
        · by_cases h2 : v ∈ U2
          · obtain ⟨e, g⟩ := (rZ b).me v (empt v h2) ov
            simp only [s, hy, h2, if_true, if_false]
            exact ⟨e, Or.inl ((rZ b).sub (g.resolve_right (by simp))).1⟩
          · simp only [s, hy, h2, if_false]
            exact ⟨(hnx v hv).2, Or.inl (hnx v hv).1⟩
      · intro π hπ hE hσ
        by_cases inf : ∀ M, ∃ n ≥ M, π n ∈ N
        · have ge : ∀ n, c ≤ pr (π n) := fun n => (hp _ (hπ n).1).1
          have io : ∀ M, ∃ n ≥ M, pr (π n) = c := fun M => by
            obtain ⟨n, hn, g⟩ := inf M
            exact ⟨n, hn, g.2⟩
          unfold Wn
          rw [← hb]
          constructor
          · rintro ⟨c', ec, h1, M, h2⟩
            obtain ⟨n, hn, g⟩ := io M
            obtain ⟨n', _, g'⟩ := h1 0
            have a1 := h2 n hn
            have a2 := ge n'
            dsimp only at a1 g'
            have : c' = c := by omega
            rwa [this] at ec
          · intro ec
            exact ⟨c, ec, io, 0, fun n _ => ge n⟩
        · push Not at inf
          obtain ⟨M, hM⟩ := inf
          have hY : ∀ n ≥ M, π n ∉ Y := by
            intro n hn hy
            have all : ∀ j, π (j + n) ∈ Y := by
              intro j
              induction j with
              | zero => simpa using hy
              | succ j ihj =>
                have e : j + 1 + n = j + n + 1 := by omega
                rw [e]
                have nN := hM (j+n+1) (by omega)
                by_cases ov : own (π (j+n)) = b
                · have q := hσ (j+n) ov
                  simp only [s, ihj, if_true] at q
                  have g := (rY.me _ ihj ov).2
                  rw [← q] at g
                  exact g.resolve_right nN
                · exact (rY.opp _ ihj ov _ (hπ _) (hE _)).resolve_right nN
            refine rY.play (fun j => π (j+n)) all (fun j => ?_) (fun j ov => ?_)
            · simpa [Nat.add_right_comm] using hE (j+n)
            · have := hσ (j+n) ov
              simp only [s, all j, if_true] at this
              simpa [Nat.add_right_comm] using this
          have h2 : ∀ n, π (n + M) ∈ U2 := fun n =>
            ⟨hπ _, hM _ (by omega), hY _ (by omega)⟩
          apply wn_tail pr b π M
          refine (rZ b).play _ (fun n => empt _ (h2 n)) (fun n => ?_) (fun n ov => ?_)
          · simpa [Nat.add_right_comm] using hE (n+M)
          · have := hσ (n+M) ov
            simp only [s, h2 n, hY (n+M) (by omega), if_true, if_false] at this
            simpa [Nat.add_right_comm] using this
    refine ⟨fun b' => if b' = b then U1 else X, fun b' => if b' = b then s else σX, ?_, ?_⟩
    · intro b'
      by_cases h : b' = b
      · subst h; simpa using rU1
      · have : b' = !b := by cases b <;> cases b' <;> simp_all
        subst this
        simpa using rX
    · intro v hv
      by_cases hx : v ∈ X
      · exact ⟨!b, by simpa using hx⟩
      · exact ⟨b, by simpa using ⟨hv, hx⟩⟩

end Game

section DPA
variable {S : Type} [DecidableEq S] (one : S) (acc : S → S → Bool)

def cnd (f : S → S) (L : List (S × List S)) : List (S × List S) :=
  L.map (fun x => (f x.1, x.2)) ++ [(one, L.map (fun x => f x.1))]
def slot (C : List (S × List S)) (j : ℕ) : ℕ :=
  (C.map Prod.fst).idxOf (C.getD j (one, [])).1
def kp (C : List (S × List S)) : List (S × List S) :=
  ((List.range C.length).filter (fun j => decide (slot one C j = j))).map
    (fun j => C.getD j (one, []))
def ev (C : List (S × List S)) : List ℕ :=
  (List.range C.length).flatMap fun j => if slot one C j = j then [] else
    (2*j+1) :: if acc ((C.getD j (one, [])).2.getD 0 one)
      ((C.getD j (one, [])).2.getD (slot one C j) one) = true then [2 * slot one C j + 2] else []
def prj (C : List (S × List S)) : ℕ := (ev one acc C).foldr min (2 * C.length + 1)
def dstep (f : S → S) (d : ℕ × List (S × List S)) : ℕ × List (S × List S) :=
  (prj one acc (cnd one f d.2), kp one (cnd one f d.2))
def dinit : ℕ × List (S × List S) := (1, [(one, [])])

variable (f : ℕ → S → S)

def vv (p : ℕ) : ℕ → S
  | 0 => one
  | n+1 => if n + 1 ≤ p then one else f n (vv p n)

def DD : ℕ → ℕ × List (S × List S)
  | 0 => dinit one
  | n+1 => dstep one acc (f n) (DD n)

lemma vv_le {p n : ℕ} (h : n ≤ p) : vv one f p n = one := by
  cases n with
  | zero => rfl
  | succ n => simp [vv, h]

lemma vv_succ {p n : ℕ} (h : p ≤ n) : vv one f p (n+1) = f n (vv one f p n) := by
  simp [vv, show ¬ n + 1 ≤ p by omega]

lemma vv_persist {p q m : ℕ} (hp : p ≤ m) (hq : q ≤ m) (h : vv one f p m = vv one f q m) :
    ∀ n ≥ m, vv one f p n = vv one f q n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => rw [vv_succ one f (by omega), vv_succ one f (by omega), ih]

def act (n p : ℕ) : Prop := ∀ p' < p, vv one f p' n ≠ vv one f p n

lemma act_anti {p m n : ℕ} (hp : p ≤ m) (hm : m ≤ n) (h : act one f n p) : act one f m p :=
  fun p' hp' e => h p' hp' (vv_persist one f (by omega) hp e n hm)

lemma act_rep (n p : ℕ) : ∃ r ≤ p, act one f n r ∧ vv one f r n = vv one f p n := by
  classical
  have ex : ∃ r, vv one f r n = vv one f p n := ⟨p, rfl⟩
  refine ⟨Nat.find ex, Nat.find_min' ex rfl, fun p' hp' e => ?_, Nat.find_spec ex⟩
  exact Nat.find_min ex hp' (e.trans (Nat.find_spec ex))

open Classical in
noncomputable def PL (n : ℕ) : List ℕ := (List.range (n+1)).filter (fun p => decide (act one f n p))

noncomputable def QQ (n : ℕ) : List ℕ := PL one f n ++ [n+1]

noncomputable def sn : ℕ → List S
  | 0 => []
  | q+1 => (PL one f q).map (fun p => vv one f p (q+1))

lemma mem_PL {n p : ℕ} : p ∈ PL one f n ↔ p ≤ n ∧ act one f n p := by
  simp [PL, Nat.lt_succ_iff]

lemma mem_QQ {n p : ℕ} : p ∈ QQ one f n ↔ (p ≤ n ∧ act one f n p) ∨ p = n + 1 := by
  simp [QQ, mem_PL]

open Classical in
lemma PL_succ (n : ℕ) :
    PL one f (n+1) = (QQ one f n).filter (fun p => decide (act one f (n+1) p)) := by
  unfold QQ PL
  rw [List.range_succ (n := n+1), List.filter_append, List.filter_append, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  have hp' : p ≤ n := by simpa [Nat.lt_succ_iff] using hp
  have := act_anti one f hp' (Nat.le_succ n)
  by_cases h : act one f (n+1) p
  · simp [h, this h]
  · simp [h]

lemma QQ_sorted (n : ℕ) : (QQ one f n).Pairwise (· < ·) := by
  unfold QQ
  rw [List.pairwise_append]
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, by simp, fun a ha b hb => ?_⟩
  have := (mem_PL one f).1 ha
  simp at hb
  omega

lemma QQ_lt {n i j a b : ℕ} (hi : (QQ one f n)[i]? = some a) (hj : (QQ one f n)[j]? = some b)
    (h : i < j) : a < b := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact List.pairwise_iff_getElem.1 (QQ_sorted one f n) i j hi' hj' h

noncomputable def gg (n p : ℕ) : S × List S := (vv one f p (n+1), sn one f p)

lemma list_range_eq (Q : List ℕ) : Q = (List.range Q.length).map (fun j => Q.getD j 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h1]

lemma slot_eq {n i j r q : ℕ} (hi : (QQ one f n)[i]? = some r) (ar : act one f (n+1) r)
    (hj : (QQ one f n)[j]? = some q) (e : vv one f r (n+1) = vv one f q (n+1)) :
    slot one ((QQ one f n).map (gg one f n)) j = i := by
  have h1 : slot one ((QQ one f n).map (gg one f n)) j =
      ((QQ one f n).map (fun p => vv one f p (n+1))).idxOf (vv one f q (n+1)) := by
    unfold slot
    simp [List.getD_eq_getElem?_getD, hj, gg, Function.comp_def]
  rw [h1]
  set l := (QQ one f n).map (fun p => vv one f p (n+1)) with hl
  have hil : l[i]? = some (vv one f q (n+1)) := by simp [hl, hi, e]
  obtain ⟨hi', hie⟩ := List.getElem?_eq_some_iff.1 hil
  have mem : vv one f q (n+1) ∈ l := hie ▸ List.getElem_mem hi'
  have lt := List.idxOf_lt_length_of_mem mem
  have ge := List.getElem_idxOf lt
  apply le_antisymm
  · by_contra g
    push Not at g
    have := List.not_of_lt_findIdx (p := (· == vv one f q (n+1))) (xs := l) (i := i) g
    simp [hie] at this
  · by_contra g
    push Not at g
    have lt' : l.idxOf (vv one f q (n+1)) < (QQ one f n).length := by simpa [hl] using lt
    have h2 := QQ_lt one f (List.getElem?_eq_getElem lt') hi g
    refine ar _ h2 ?_
    rw [e]
    simp only [hl, List.getElem_map] at ge
    exact ge

lemma QQ_rep {n j q : ℕ} (hj : (QQ one f n)[j]? = some q) :
    ∃ i r : ℕ, (QQ one f n)[i]? = some r ∧ act one f (n+1) r ∧
      vv one f r (n+1) = vv one f q (n+1) := by
  classical
  obtain ⟨r, hr, ar, e⟩ := act_rep one f (n+1) q
  have hq : q ≤ n + 1 := by
    have := (mem_QQ one f).1 (List.mem_of_getElem? hj)
    omega
  have : r ∈ PL one f (n+1) := (mem_PL one f).2 ⟨by omega, ar⟩
  rw [PL_succ] at this
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_filter this)
  exact ⟨i, r, hi, ar, e⟩

lemma slot_self {n j q : ℕ} (hj : (QQ one f n)[j]? = some q) :
    slot one ((QQ one f n).map (gg one f n)) j = j ↔ act one f (n+1) q := by
  constructor
  · intro h
    obtain ⟨i, r, hi, ar, e⟩ := QQ_rep one f hj
    rw [slot_eq one f hi ar hj e] at h
    subst h
    rw [hi] at hj
    cases hj
    exact ar
  · intro h
    exact slot_eq one f hj h hj rfl

lemma kp_eq (n : ℕ) : kp one ((QQ one f n).map (gg one f n)) =
    (PL one f (n+1)).map (gg one f n) := by
  classical
  rw [PL_succ]
  conv_rhs => rw [list_range_eq (QQ one f n), List.filter_map, List.map_map]
  unfold kp
  rw [List.length_map]
  have : (List.range (QQ one f n).length).filter
      (fun j => decide (slot one ((QQ one f n).map (gg one f n)) j = j)) =
      (List.range (QQ one f n).length).filter
      ((fun p => decide (act one f (n+1) p)) ∘ fun j => (QQ one f n).getD j 0) := by
    apply List.filter_congr
    intro j hj
    have hj' : j < (QQ one f n).length := by simpa using hj
    have := slot_self one f (List.getElem?_eq_getElem hj')
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
      Option.getD_some, decide_eq_decide]
    exact this
  rw [this]
  apply List.map_congr_left
  intro j hj
  have hj' : j < (QQ one f n).length := by
    simpa using List.mem_of_mem_filter hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']

lemma cnd_eq {n : ℕ} (h : (DD one acc f n).2 = (PL one f n).map (fun p => (vv one f p n, sn one f p))) :
    cnd one (f n) (DD one acc f n).2 = (QQ one f n).map (gg one f n) := by
  rw [h]
  unfold cnd QQ
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p hp
    have := ((mem_PL one f).1 hp).1
    simp [gg, vv_succ one f this]
  · simp only [List.map_cons, List.map_nil, gg, vv_le one f (le_refl (n+1)), sn]
    congr 2
    apply List.map_congr_left
    intro p hp
    have := ((mem_PL one f).1 hp).1
    simp [vv_succ one f this]

lemma DD_inv (n : ℕ) :
    (DD one acc f n).2 = (PL one f n).map (fun p => (vv one f p n, sn one f p)) := by
  induction n with
  | zero => simp [DD, dinit, PL, act, vv, sn]
  | succ n ih =>
    change kp one (cnd one (f n) (DD one acc f n).2) = _
    rw [cnd_eq one acc f ih, kp_eq]
    rfl

lemma DD_pr (n : ℕ) :
    (DD one acc f (n+1)).1 = prj one acc ((QQ one f n).map (gg one f n)) := by
  change prj one acc (cnd one (f n) (DD one acc f n).2) = _
  rw [cnd_eq one acc f (DD_inv one acc f n)]

lemma foldr_min_spec (l : List ℕ) (b : ℕ) :
    (∀ x ∈ l, l.foldr min b ≤ x) ∧ (l.foldr min b = b ∨ l.foldr min b ∈ l) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (h1 x hx)
    · simp only [List.foldr_cons]
      rcases min_choice a (t.foldr min b) with h | h
      · right; rw [h]; simp
      · rw [h]
        rcases h2 with h2 | h2
        · left; exact h2
        · right; exact List.mem_cons_of_mem _ h2

lemma mem_ev (C : List (S × List S)) (x : ℕ) : x ∈ ev one acc C ↔ ∃ j < C.length,
    slot one C j ≠ j ∧ (x = 2*j+1 ∨ (acc ((C.getD j (one, [])).2.getD 0 one)
      ((C.getD j (one, [])).2.getD (slot one C j) one) = true ∧ x = 2 * slot one C j + 2)) := by
  unfold ev
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, h⟩
    refine ⟨j, by simpa using hj, ?_⟩
    split_ifs at h with h1 h2
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact ⟨h1, h.imp id fun h => ⟨h2, h⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact ⟨h1, Or.inl h⟩
  · rintro ⟨j, hj, h1, h⟩
    refine ⟨j, by simpa using hj, ?_⟩
    rw [if_neg h1]
    rcases h with h | ⟨h2, h⟩
    · simp [h]
    · rw [if_pos h2]; simp [h]

lemma gg_getD {n j q : ℕ} (hj : (QQ one f n)[j]? = some q) :
    (((QQ one f n).map (gg one f n)).getD j (one, [])).2 = sn one f q := by
  simp [List.getD_eq_getElem?_getD, hj, gg]

lemma E1 {n j q : ℕ} (hj : (QQ one f n)[j]? = some q) (h : ¬ act one f (n+1) q) :
    (DD one acc f (n+1)).1 ≤ 2*j+1 := by
  rw [DD_pr]
  apply (foldr_min_spec _ _).1
  rw [mem_ev]
  refine ⟨j, ?_, fun e => h ((slot_self one f hj).1 e), Or.inl rfl⟩
  simpa using (List.getElem?_eq_some_iff.1 hj).1

lemma E2 {n i j q r : ℕ} (hj : (QQ one f n)[j]? = some q) (h : ¬ act one f (n+1) q)
    (hi : (QQ one f n)[i]? = some r) (ar : act one f (n+1) r)
    (e : vv one f r (n+1) = vv one f q (n+1))
    (ha : acc ((sn one f q).getD 0 one) ((sn one f q).getD i one) = true) :
    (DD one acc f (n+1)).1 ≤ 2*i+2 := by
  rw [DD_pr]
  apply (foldr_min_spec _ _).1
  rw [mem_ev]
  refine ⟨j, ?_, fun e => h ((slot_self one f hj).1 e), Or.inr ?_⟩
  · simpa using (List.getElem?_eq_some_iff.1 hj).1
  · rw [slot_eq one f hi ar hj e, gg_getD one f hj]
    exact ⟨ha, rfl⟩

lemma E3 (n : ℕ) : (DD one acc f (n+1)).1 = 2*(QQ one f n).length+1 ∨
    ∃ j q : ℕ, (QQ one f n)[j]? = some q ∧ ¬ act one f (n+1) q ∧
      ((DD one acc f (n+1)).1 = 2*j+1 ∨ ∃ i r : ℕ, (QQ one f n)[i]? = some r ∧ act one f (n+1) r ∧
        vv one f r (n+1) = vv one f q (n+1) ∧
        acc ((sn one f q).getD 0 one) ((sn one f q).getD i one) = true ∧
        (DD one acc f (n+1)).1 = 2*i+2) := by
  rw [DD_pr]
  rcases (foldr_min_spec (ev one acc ((QQ one f n).map (gg one f n)))
    (2*((QQ one f n).map (gg one f n)).length+1)).2 with h | h
  · left; unfold prj; rw [h]; simp
  · right
    rw [mem_ev] at h
    obtain ⟨j, hj, h1, h⟩ := h
    have hj' : j < (QQ one f n).length := by simpa using hj
    have hq := List.getElem?_eq_getElem hj'
    refine ⟨j, _, hq, fun a => h1 ((slot_self one f hq).2 a), ?_⟩
    refine h.imp id ?_
    rintro ⟨ha, h⟩
    obtain ⟨i, r, hi, ar, e⟩ := QQ_rep one f hq
    rw [slot_eq one f hi ar hq e] at ha h
    rw [gg_getD one f hq] at ha
    exact ⟨i, r, hi, ar, e, ha, h⟩

lemma filt (P : ℕ → Bool) (p : ℕ) (hp : P p = true) : ∀ (l : List ℕ) (k : ℕ), l[k]? = some p →
    ∃ k' ≤ k, (l.filter P)[k']? = some p ∧
      ((∀ j < k, ∀ x, l[j]? = some x → P x = true) → k' = k) ∧
      ((∃ j < k, ∃ x, l[j]? = some x ∧ ¬ P x = true) → k' < k) := by
  intro l
  induction l with
  | nil => intro k h; simp at h
  | cons a t ih =>
    intro k h
    cases k with
    | zero =>
      simp at h
      subst h
      exact ⟨0, le_rfl, by simp [hp], fun _ => rfl, by rintro ⟨j, hj, _⟩; omega⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨k', hk, h1, h2, h3⟩ := ih k h
      by_cases ha : P a = true
      · refine ⟨k'+1, by omega, by simp [ha, h1], fun g => ?_, ?_⟩
        · rw [h2 fun j hj x hx => g (j+1) (by omega) x (by simpa using hx)]
        · rintro ⟨j, hj, x, hx, nx⟩
          cases j with
          | zero => simp at hx; subst hx; exact absurd ha nx
          | succ j =>
            have := h3 ⟨j, by omega, x, by simpa using hx, nx⟩
            omega
      · refine ⟨k', by omega, by simp [ha, h1], fun g => ?_, fun _ => by omega⟩
        exact absurd (g 0 (by omega) a (by simp)) ha

lemma QQ_next {n k p : ℕ} (h : (QQ one f n)[k]? = some p) (ap : act one f (n+1) p) :
    ∃ k' ≤ k, (QQ one f (n+1))[k']? = some p ∧
      ((∀ j < k, ∀ x, (QQ one f n)[j]? = some x → act one f (n+1) x) → k' = k) ∧
      ((∃ j < k, ∃ x, (QQ one f n)[j]? = some x ∧ ¬ act one f (n+1) x) → k' < k) := by
  classical
  obtain ⟨k', hk, h1, h2, h3⟩ := filt (fun p => decide (act one f (n+1) p)) p (by simpa using ap) _ k h
  refine ⟨k', hk, ?_, by simpa using h2, by simpa using h3⟩
  rw [← PL_succ] at h1
  unfold QQ
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]
  exact h1

lemma snap {m i p : ℕ} (h : (QQ one f m)[i]? = some p) (hp : p ≤ m) :
    (sn one f (m+1)).getD i one = vv one f p (m+1) := by
  have : (PL one f m)[i]? = some p := by
    unfold QQ at h
    by_cases l : i < (PL one f m).length
    · rwa [List.getElem?_append_left l] at h
    · rw [List.getElem?_append_right (by omega)] at h
      have := List.mem_of_getElem? h
      simp at this
      omega
  simp [sn, List.getD_eq_getElem?_getD, this]

lemma snap0 (m : ℕ) : (sn one f (m+1)).getD 0 one = vv one f 0 (m+1) := by
  have : (PL one f m)[0]? = some 0 := by
    unfold PL
    rw [List.range_succ_eq_map, List.filter_cons_of_pos (by simp [act])]
    rfl
  simp [sn, List.getD_eq_getElem?_getD, this]

lemma pigeon {α : Type} {F : Set α} (hF : F.Finite) (T : ℕ → Prop) (g : ℕ → α) (hg : ∀ q, g q ∈ F)
    (h : ∀ M, ∃ q ≥ M, T q) : ∃ a, ∀ M, ∃ q ≥ M, T q ∧ g q = a := by
  by_contra c
  push Not at c
  choose M hM using c
  obtain ⟨B, hB⟩ := (hF.image M).bddAbove
  obtain ⟨q, hq, tq⟩ := h B
  exact hM (g q) q (le_trans (hB ⟨_, hg q, rfl⟩) hq) tq rfl

lemma goodOf (x : ℕ → ℕ) (K : ℕ) (h1 : ∀ M, ∃ n ≥ M, x n ≤ 2*K+2)
    (h2 : ∃ N, ∀ n ≥ N, ∀ j ≤ K, x n ≠ 2*j+1) : Good x := by
  classical
  have ex : ∃ c, ∀ M, ∃ n ≥ M, x n = c := by
    obtain ⟨a, ha⟩ := pigeon (Set.finite_Iic (2*K+2)) (fun n => x n ≤ 2*K+2)
      (fun n => min (x n) (2*K+2)) (fun n => Set.mem_Iic.2 (min_le_right _ _)) h1
    refine ⟨a, fun M => ?_⟩
    obtain ⟨n, hn, l, e⟩ := ha M
    exact ⟨n, hn, by omega⟩
  have hc := Nat.find_spec ex
  have hm := fun c' => Nat.find_min ex (m := c')
  set c := Nat.find ex
  have evt : ∀ c' ≤ c, ∃ N, ∀ n ≥ N, c' ≤ x n := by
    intro c'
    induction c' with
    | zero => exact fun _ => ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ c' ih =>
      intro h
      obtain ⟨N, hN⟩ := ih (by omega)
      have := hm c' (by omega)
      push Not at this
      obtain ⟨M, hM⟩ := this
      refine ⟨max N M, fun n hn => ?_⟩
      have a1 := hN n (le_trans (le_max_left _ _) hn)
      have a2 := hM n (le_trans (le_max_right _ _) hn)
      omega
  refine ⟨c, ?_, hc, evt c le_rfl⟩
  obtain ⟨N, hN⟩ := h2
  obtain ⟨N', hN'⟩ := evt c le_rfl
  obtain ⟨n1, hn1, e1⟩ := h1 N'
  have := hN' n1 hn1
  by_contra odd
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 odd
  obtain ⟨n, hn, e⟩ := hc N
  exact hN n hn j (by omega) (by omega)

/-- old positions stop moving -/
lemma F2 (M : ℕ) : ∃ T, ∀ n ≥ T, ∀ q < M, q ∈ QQ one f n → act one f (n+1) q := by
  induction M with
  | zero => exact ⟨0, fun _ _ q hq => by omega⟩
  | succ M ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases h : ∀ n ≥ M, act one f n M
    · refine ⟨max T M, fun n hn q hq m => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · exact hT n (le_trans (le_max_left _ _) hn) q hq m
      · exact h _ (by have := le_trans (le_max_right T q) hn; omega)
    · push Not at h
      obtain ⟨m0, hm0, nm⟩ := h
      refine ⟨max T m0, fun n hn q hq m => ?_⟩
      have h1 := le_trans (le_max_left _ _) hn
      have h2 := le_trans (le_max_right _ _) hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · exact hT n h1 q hq m
      · rcases (mem_QQ one f).1 m with g | g
        · exact absurd (act_anti one f hm0 h2 g.2) nm
        · omega

lemma ramsey {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) {P : Prop}
    (H : ∀ s e, (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, vv one f 0 (n i) = s) ∧
      ∀ i j, i < j → vv one f (n i) (n j) = e) → (acc s e = true ↔ P))
    (p : ℕ) (G : ℕ → Prop) (hG : ∀ M, ∃ q ≥ M, G q)
    (mg : ∀ q, G q → p < q ∧ ∃ m ≥ q, vv one f p m = vv one f q m) :
    ∃ s e, (acc s e = true ↔ P) ∧ ∀ M, ∃ q ≥ M, G q ∧ vv one f 0 q = s ∧ vv one f p q = e := by
  obtain ⟨⟨s, e⟩, h⟩ := pigeon (hF.prod hF) G (fun q => (vv one f 0 q, vv one f p q))
    (fun q => ⟨hv _ _, hv _ _⟩) hG
  have h' : ∀ M, ∃ q ≥ M, G q ∧ vv one f 0 q = s ∧ vv one f p q = e := fun M => by
    obtain ⟨q, hq, g, e⟩ := h M
    simp only [Prod.mk.injEq] at e
    exact ⟨q, hq, g, e⟩
  refine ⟨s, e, H s e ?_, h'⟩
  let T := {q // G q ∧ vv one f 0 q = s ∧ vv one f p q = e}
  have nx : ∀ q : T, ∃ q' : T, q.1 < q'.1 ∧ vv one f p q'.1 = vv one f q.1 q'.1 := by
    rintro ⟨q, g, _⟩
    obtain ⟨hpq, m, hm, em⟩ := mg q g
    obtain ⟨q', hq', g'⟩ := h' (max m (q+1))
    have l1 := le_trans (le_max_left _ _) hq'
    have l2 := le_trans (le_max_right _ _) hq'
    exact ⟨⟨q', g'⟩, l2, vv_persist one f (by omega) hm em q' l1⟩
  choose nxt hn1 hn2 using nx
  obtain ⟨q0, _, g0⟩ := h' 0
  let n : ℕ → T := fun i => nxt^[i] ⟨q0, g0⟩
  have ns : ∀ i, n (i+1) = nxt (n i) := fun i => Function.iterate_succ_apply' _ _ _
  have mono : StrictMono (fun i => (n i).1) := strictMono_nat_of_lt_succ fun i => by
    rw [ns]; exact hn1 _
  refine ⟨fun i => (n i).1, mono, fun i => (n i).2.2.1, fun i j hij => ?_⟩
  have h1 := hn2 (n i)
  rw [← ns] at h1
  have l1 := mono (Nat.lt_succ_self i)
  have := vv_persist one f (le_of_lt (lt_trans (mg _ (n i).2.1).1 l1)) (le_of_lt l1) h1 (n j).1
    (mono.monotone hij)
  rw [← this]
  exact (n j).2.2.2

lemma dpa_mp {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) {P : Prop}
    (H : ∀ s e, (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, vv one f 0 (n i) = s) ∧
      ∀ i j, i < j → vv one f (n i) (n j) = e) → (acc s e = true ↔ P))
    (g : Good (fun n => (DD one acc f (n+1)).1)) : P := by
  obtain ⟨c, ec, h1, N0, h2⟩ := g
  dsimp only at h1 h2
  have form : ∀ n, (DD one acc f (n+1)).1 = c → ∃ i j q r : ℕ, (QQ one f n)[j]? = some q ∧
      ¬ act one f (n+1) q ∧ (QQ one f n)[i]? = some r ∧ act one f (n+1) r ∧
      vv one f r (n+1) = vv one f q (n+1) ∧
      acc ((sn one f q).getD 0 one) ((sn one f q).getD i one) = true ∧ c = 2*i+2 := by
    intro n e
    obtain ⟨c', hc'⟩ := ec
    rcases E3 one acc f n with h | ⟨j, q, hj, nq, h | ⟨i, r, hi, ar, ev, ha, h⟩⟩
    · omega
    · omega
    · exact ⟨i, j, q, r, hj, nq, hi, ar, ev, ha, by omega⟩
  obtain ⟨n1, hn1, e1⟩ := h1 N0
  obtain ⟨K, _, _, p, _, _, hp, ap, _, _, cK⟩ := form n1 e1
  have keep : ∀ n ≥ N0, ∀ j ≤ K, ∀ x, (QQ one f n)[j]? = some x → act one f (n+1) x := by
    intro n hn j hj x hx
    by_contra na
    have := E1 one acc f hx na
    have := h2 n hn
    omega
  have st : ∀ n ≥ n1, (QQ one f n)[K]? = some p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hp
    | succ n hn ih =>
      obtain ⟨k', _, h, h', _⟩ := QQ_next one f ih (keep n (by omega) K le_rfl p ih)
      rwa [h' fun j hj x hx => keep n (by omega) j (by omega) x hx] at h
  have pn1 : p ≤ n1 + 1 := by
    have := (mem_QQ one f).1 (List.mem_of_getElem? hp)
    omega
  let G : ℕ → Prop := fun q => n1 + 2 < q ∧ (∃ m ≥ q, vv one f p m = vv one f q m) ∧
    acc (vv one f 0 q) (vv one f p q) = true
  obtain ⟨s, e, ha, hs⟩ := ramsey one acc f hF hv H p G (by
    intro M
    obtain ⟨T, hT⟩ := F2 one f (max M (n1+3))
    obtain ⟨n, hn, en⟩ := h1 (max T n1)
    have l1 := le_trans (le_max_left _ _) hn
    have l2 := le_trans (le_max_right _ _) hn
    obtain ⟨i, j, q, r, hj, nq, hi, ar, ev, ac, ci⟩ := form n en
    have : i = K := by omega
    subst this
    rw [st n l2] at hi
    cases hi
    have hq : max M (n1+3) ≤ q := by
      by_contra g
      exact nq (hT n l1 q (by omega) (List.mem_of_getElem? hj))
    have q1 := le_trans (le_max_left _ _) hq
    have q2 := le_trans (le_max_right _ _) hq
    have qn : q ≤ n + 1 := by
      have := (mem_QQ one f).1 (List.mem_of_getElem? hj)
      omega
    refine ⟨q, q1, by omega, ⟨n+1, qn, ev⟩, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rwa [snap0, snap one f (st m (by omega)) (by omega)] at ac) (fun q hq => ⟨by have := hq.1; omega, hq.2.1⟩)
  obtain ⟨q, _, hq, rfl, rfl⟩ := hs 0
  exact ha.1 hq.2.2

lemma alw_finite {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) :
    {p | ∀ m ≥ p, act one f m p}.Finite := by
  classical
  by_contra inf
  obtain ⟨t, ht, tc⟩ := Set.Infinite.exists_subset_card_eq inf (hF.toFinset.card + 1)
  have inj : Set.InjOn (fun p => vv one f p (t.sup id)) t := by
    intro p hp q hq e
    have l1 : p ≤ t.sup id := Finset.le_sup (f := id) hp
    have l2 : q ≤ t.sup id := Finset.le_sup (f := id) hq
    rcases lt_trichotomy p q with h | h | h
    · exact absurd e (ht hq _ l2 p h)
    · exact h
    · exact absurd e.symm (ht hp _ l1 q h)
  have := Finset.card_le_card_of_injOn (s := t) (t := hF.toFinset) _
    (fun p _ => by simpa using hv p (t.sup id)) inj
  omega

lemma limit_rep (n : ℕ) : ∃ p ≤ n, (∀ m ≥ p, act one f m p) ∧ ∃ m ≥ n, vv one f p m = vv one f n m := by
  classical
  have ex : ∃ p, p ≤ n ∧ ∃ m ≥ n, vv one f p m = vv one f n m := ⟨n, le_rfl, n, le_rfl, rfl⟩
  obtain ⟨hp, m, hm, e⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, hp, fun t ht p' hp' e' => ?_, m, hm, e⟩
  refine Nat.find_min ex hp' ⟨by omega, max t m, by omega, ?_⟩
  rw [vv_persist one f (by omega) ht e' _ (le_max_left _ _)]
  exact vv_persist one f (by omega) hm e _ (le_max_right _ _)

lemma dpa_mpr {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) {P : Prop}
    (H : ∀ s e, (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, vv one f 0 (n i) = s) ∧
      ∀ i j, i < j → vv one f (n i) (n j) = e) → (acc s e = true ↔ P))
    (hP : P) : Good (fun n => (DD one acc f (n+1)).1) := by
  classical
  choose rep hr1 hr2 hr3 using limit_rep one f
  obtain ⟨p, hp⟩ := pigeon (alw_finite one f hF hv) (fun _ => True) rep hr2 (fun M => ⟨M, le_rfl, trivial⟩)
  have ap : ∀ m ≥ p, act one f m p := by
    obtain ⟨q, _, _, rfl⟩ := hp 0
    exact hr2 q
  have inQ : ∀ n ≥ p, ∃ k : ℕ, (QQ one f n)[k]? = some p := fun n hn =>
    List.mem_iff_getElem?.1 ((mem_QQ one f).2 (Or.inl ⟨hn, ap n hn⟩))
  have exK : ∃ k : ℕ, ∃ n ≥ p, (QQ one f n)[k]? = some p := by
    obtain ⟨k, hk⟩ := inQ p le_rfl
    exact ⟨k, p, le_rfl, hk⟩
  obtain ⟨n0, hn0, hK⟩ := Nat.find_spec exK
  have minK := fun k => Nat.find_min' exK (m := k)
  set K := Nat.find exK
  have st : ∀ n ≥ n0, (QQ one f n)[K]? = some p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hK
    | succ n hn ih =>
      obtain ⟨k', hk, h, _⟩ := QQ_next one f ih (ap _ (by omega))
      have := minK k' ⟨n+1, by omega, h⟩
      rwa [show k' = K by omega] at h
  have keep : ∀ n ≥ n0, ∀ j ≤ K, ∀ x, (QQ one f n)[j]? = some x → act one f (n+1) x := by
    intro n hn j hj x hx
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · by_contra na
      obtain ⟨k', _, h, _, h'⟩ := QQ_next one f (st n hn) (ap (n+1) (by omega))
      have := h' ⟨j, hj, x, hx, na⟩
      have := minK k' ⟨n+1, by omega, h⟩
      omega
    · rw [st n hn] at hx
      cases hx
      exact ap _ (by omega)
  let G : ℕ → Prop := fun q => p < q ∧ ∃ n, n0 ≤ n ∧ q ≤ n + 1 ∧ q ∈ QQ one f n ∧
    ¬ act one f (n+1) q ∧ vv one f p (n+1) = vv one f q (n+1)
  obtain ⟨s, e, ha, hs⟩ := ramsey one acc f hF hv H p G (by
    intro M
    obtain ⟨T, hT⟩ := F2 one f M
    obtain ⟨n, hn, _, rn⟩ := hp (T + M + p + n0 + 2)
    have ex : ∃ t, n ≤ t ∧ vv one f p t = vv one f n t := by
      obtain ⟨m, hm, e⟩ := hr3 n
      rw [rn] at e
      exact ⟨m, hm, e⟩
    obtain ⟨ht, et⟩ := Nat.find_spec ex
    have mt := fun k => Nat.find_min ex (m := k)
    set t := Nat.find ex
    obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hu] at ht et
    rcases Nat.lt_or_ge u n with h | h
    · have : n = u + 1 := by omega
      subst this
      refine ⟨u+1, by omega, by omega, u, by omega, le_rfl, (mem_QQ one f).2 (Or.inr rfl), ?_, et⟩
      exact fun a => a p (by omega) et
    · obtain ⟨q, hq, aq, eq⟩ := act_rep one f u n
      have ne : vv one f p u ≠ vv one f n u := fun e => mt u (by omega) ⟨h, e⟩
      have eq' := vv_persist one f (by omega) h eq (u+1) (by omega)
      have e2 : vv one f p (u+1) = vv one f q (u+1) := et.trans eq'.symm
      have pq : p < q := by
        rcases lt_trichotomy p q with g | g | g
        · exact g
        · subst g; exact absurd eq ne
        · exact absurd e2.symm (ap (u+1) (by omega) q g)
      have na : ¬ act one f (u+1) q := fun a => a p pq e2
      have qm : q ∈ QQ one f u := (mem_QQ one f).2 (Or.inl ⟨by omega, aq⟩)
      refine ⟨q, ?_, pq, u, by omega, by omega, qm, na, e2⟩
      by_contra g
      exact na (hT u (by omega) q (by omega) qm)) (by
    rintro q ⟨h, n, _, h1, _, _, h2⟩
    exact ⟨h, n+1, h1, h2⟩)
  have hac := ha.2 hP
  apply goodOf _ K
  · intro M
    obtain ⟨q, hq, ⟨pq, n, hn, qn, qm, na, e2⟩, h0, h1⟩ := hs (M + n0 + 2)
    refine ⟨n, by omega, ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 qm
    refine E2 one acc f hj na (st n hn) (ap _ (by omega)) e2 ?_
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rw [snap0, snap one f (st m (by omega)) (by omega), h0, h1]
    exact hac
  · refine ⟨n0, fun n hn j hj e => ?_⟩
    have lK := (List.getElem?_eq_some_iff.1 (st n hn)).1
    rcases E3 one acc f n with h | ⟨j', q, hj', nq, h | ⟨i, r, _, _, _, _, h⟩⟩
    · omega
    · exact nq (keep n hn j' (by omega) q hj')
    · omega

theorem dpa {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) {P : Prop}
    (H : ∀ s e, (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, vv one f 0 (n i) = s) ∧
      ∀ i j, i < j → vv one f (n i) (n j) = e) → (acc s e = true ↔ P)) :
    Good (fun n => (DD one acc f n).1) ↔ P := by
  rw [← good_tail _ 1]
  exact ⟨dpa_mp one acc f hF hv H, dpa_mpr one acc f hF hv H⟩

end DPA

abbrev PT := ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)
abbrev Pf := List (ℕ × ℕ × ℕ)

def prA (A : PT) (q : ℕ) : ℕ := A.2.2.2.1.getD q 0
def cap (A : PT) : ℕ := A.2.2.2.1.foldr max 0
def tgt (d : Bool) (t : ℕ × ℕ × ℕ × ℕ) : ℕ := if d = true then t.2.2.2 else t.2.2.1
def tra (A : PT) (i : ℕ) : ℕ × ℕ × ℕ × ℕ := A.2.2.2.2.getD i (0,0,0,0)
def Stp (A : PT) (a s : ℕ) (d : Bool) (q q' : ℕ) : Prop :=
  ∃ i < A.2.2.2.2.length, (tra A i).1 = q ∧ (tra A i).2.1 = a ∧ q < A.2.1 ∧
    (tra A i).2.2.1 < A.2.1 ∧ (tra A i).2.2.2 < A.2.1 ∧ s.testBit i = d ∧ tgt d (tra A i) = q'

instance (A : PT) (a s : ℕ) (d : Bool) (q q' : ℕ) : Decidable (Stp A a s d q q') := by
  unfold Stp; infer_instance

lemma Stp.lt1 {A : PT} {a s : ℕ} {d : Bool} {q q' : ℕ} (h : Stp A a s d q q') : q < A.2.1 := by
  obtain ⟨i, _, _, _, h, _⟩ := h; exact h

lemma Stp.lt2 {A : PT} {a s : ℕ} {d : Bool} {q q' : ℕ} (h : Stp A a s d q q') : q' < A.2.1 := by
  obtain ⟨i, _, _, _, _, h1, h2, _, rfl⟩ := h
  cases d <;> simp [tgt, h1, h2]

def uni (A : PT) : Pf := (List.range A.2.1).flatMap fun q => (List.range (cap A + 1)).flatMap fun c =>
  (List.range A.2.1).map fun q' => (q, c, q')
def oneA (A : PT) : Pf := (uni A).filter fun x => decide (x.2.2 = x.1 ∧ x.2.1 = cap A)
def stA (A : PT) (a s : ℕ) (d : Bool) (v : Pf) : Pf := (uni A).filter fun x =>
  decide (∃ y ∈ v, y.1 = x.1 ∧ Stp A a s d y.2.2 x.2.2 ∧ x.2.1 = min y.2.1 (prA A x.2.2))
def accA (A : PT) (s e : Pf) : Bool :=
  decide (¬ ∃ y ∈ s, y.1 ∈ A.2.2.1 ∧ ∃ z ∈ e, y.2.2 = z.1 ∧ z.2.2 = z.1 ∧ z.2.1 % 2 = 0)

lemma mem_uni (A : PT) (q c q' : ℕ) : (q, c, q') ∈ uni A ↔ q < A.2.1 ∧ c ≤ cap A ∧ q' < A.2.1 := by
  simp [uni, Nat.lt_succ_iff]

lemma prA_le (A : PT) (q : ℕ) : prA A q ≤ cap A := by
  have key : ∀ (l : List ℕ) (q : ℕ), l.getD q 0 ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro q
      cases q with
      | zero => simp
      | succ q => simpa using Or.inr (ih q)
  exact key _ _

def mn (B : ℕ) (g : ℕ → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => B
  | n+1 => if n + 1 ≤ p then B else min (mn B g p n) (g (n+1))

lemma mn_self (B : ℕ) (g : ℕ → ℕ) (p : ℕ) : mn B g p p = B := by
  cases p <;> simp [mn]

lemma mn_le (B : ℕ) (g : ℕ → ℕ) (p n : ℕ) : mn B g p n ≤ B := by
  induction n with
  | zero => simp [mn]
  | succ n ih => unfold mn; split_ifs; exacts [le_rfl, le_trans (min_le_left _ _) ih]

lemma mn_le' (B : ℕ) (g : ℕ → ℕ) (p n : ℕ) : ∀ m, p < m → m ≤ n → mn B g p n ≤ g m := by
  induction n with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    intro m h1 h2
    unfold mn
    rw [if_neg (by omega)]
    rcases Nat.lt_or_eq_of_le h2 with h | rfl
    · exact le_trans (min_le_left _ _) (ih m h1 (by omega))
    · exact min_le_right _ _

lemma mn_att (B : ℕ) (g : ℕ → ℕ) (hg : ∀ m, g m ≤ B) (p n : ℕ) (h : p < n) :
    ∃ m, p < m ∧ m ≤ n ∧ g m = mn B g p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold mn
    rw [if_neg (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h | rfl
    · obtain ⟨m, h1, h2, h3⟩ := ih h
      rcases min_choice (mn B g p n) (g (n+1)) with e | e
      · exact ⟨m, h1, by omega, by rw [e, h3]⟩
      · exact ⟨n+1, by omega, le_rfl, e.symm⟩
    · refine ⟨p+1, by omega, le_rfl, ?_⟩
      rw [mn_self]
      exact (min_eq_right (hg _)).symm

lemma mn_congr (B : ℕ) (g g' : ℕ → ℕ) (p n : ℕ) (h : ∀ m, m ≤ n → g m = g' m) :
    mn B g p n = mn B g' p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mn
    rw [ih fun m hm => h m (by omega), h (n+1) le_rfl]

section Trace
variable (A : PT) (a s : ℕ → ℕ) (d : ℕ → Bool)

abbrev fA : ℕ → Pf → Pf := fun n => stA A (a n) (s n) (d n)

lemma mem_vv (p n : ℕ) (hpn : p ≤ n) : ∀ q c q', (q, c, q') ∈ vv (oneA A) (fA A a s d) p n ↔
    q < A.2.1 ∧ q' < A.2.1 ∧ ∃ x : ℕ → ℕ, x p = q ∧ x n = q' ∧
      (∀ m, p ≤ m → m < n → Stp A (a m) (s m) (d m) (x m) (x (m+1))) ∧
      c = mn (cap A) (fun m => prA A (x m)) p n := by
  induction n, hpn using Nat.le_induction with
  | base =>
    intro q c q'
    rw [vv_le _ _ le_rfl]
    simp only [oneA, List.mem_filter, mem_uni, decide_eq_true_eq, mn_self]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, rfl, h5⟩
      exact ⟨h1, h1, fun _ => q', rfl, rfl, fun m h h' => by omega, h5⟩
    · rintro ⟨h1, h2, x, rfl, rfl, _, rfl⟩
      exact ⟨⟨h1, le_rfl, h1⟩, rfl, rfl⟩
  | succ n hn ih =>
    intro q c q'
    rw [vv_succ _ _ hn]
    simp only [fA, stA, List.mem_filter, mem_uni, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, ⟨q1, c1, r⟩, hy, rfl, st, hc⟩
      obtain ⟨_, _, x, hx1, hx2, hx3, hx4⟩ := (ih _ _ _).1 hy
      refine ⟨h1, h3, fun m => if m ≤ n then x m else q', by simp [hn, hx1], by simp, ?_, ?_⟩
      · intro m hm hm'
        by_cases e : m = n
        · subst e; simp only [le_refl, if_true, hx2]; simpa using st
        · simp only [show m ≤ n by omega, show m + 1 ≤ n by omega, if_true]
          exact hx3 m hm (by omega)
      · unfold mn
        rw [if_neg (by omega)]
        simp only at hc
        rw [hc, hx4]
        congr 1
        · apply mn_congr
          intro m hm; simp [hm]
        · simp
    · rintro ⟨h1, h2, x, rfl, rfl, hx, hc⟩
      refine ⟨⟨h1, hc ▸ mn_le _ _ _ _, h2⟩, (x p, mn (cap A) (fun m => prA A (x m)) p n, x n), ?_, rfl,
        hx n hn (by omega), ?_⟩
      · exact (ih _ _ _).2 ⟨h1, (hx n hn (by omega)).lt1, x, rfl, rfl,
          fun m h h' => hx m h (by omega), rfl⟩
      · rw [hc]
        conv_lhs => unfold mn
        rw [if_neg (by omega)]

lemma glue (N : ℕ → ℕ) (hN : StrictMono N) (h0 : N 0 = 0) (R : ℕ → ℕ → ℕ → Prop) (w : ℕ → ℕ → ℕ)
    (steps : ∀ i m, N i ≤ m → m < N (i+1) → R m (w i m) (w i (m+1)))
    (join : ∀ i, w i (N (i+1)) = w (i+1) (N (i+1))) :
    (∀ m, ∃ i, N i ≤ m ∧ m < N (i+1)) ∧
    ∃ x : ℕ → ℕ, (∀ m, R m (x m) (x (m+1))) ∧ ∀ i m, N i ≤ m → m ≤ N (i+1) → x m = w i m := by
  have ex : ∀ m, ∃ i, N i ≤ m ∧ m < N (i+1) := by
    intro m
    induction m with
    | zero => exact ⟨0, by omega, by have := hN (show 0 < 1 by omega); simpa using lt_of_le_of_lt (Nat.zero_le _) this⟩
    | succ m ih =>
      obtain ⟨i, h1, h2⟩ := ih
      by_cases h : m + 1 < N (i+1)
      · exact ⟨i, by omega, h⟩
      · exact ⟨i+1, by omega, by have := hN (Nat.lt_succ_self (i+1)); simp only [Nat.succ_eq_add_one] at this; omega⟩
  refine ⟨ex, ?_⟩
  choose I h1 h2 using ex
  have uq : ∀ i m, N i ≤ m → m < N (i+1) → I m = i := by
    intro i m l1 l2
    have a1 := hN.lt_iff_lt.1 (lt_of_le_of_lt (h1 m) l2)
    have a2 := hN.lt_iff_lt.1 (lt_of_le_of_lt l1 (h2 m))
    omega
  have val : ∀ i m, N i ≤ m → m ≤ N (i+1) → w (I m) m = w i m := by
    intro i m l1 l2
    rcases Nat.lt_or_eq_of_le l2 with l | rfl
    · rw [uq i m l1 l]
    · rw [uq (i+1) _ le_rfl (hN (Nat.lt_succ_self _)), join]
  refine ⟨fun m => w (I m) m, fun m => ?_, val⟩
  change R m (w (I m) m) (w (I (m+1)) (m+1))
  rw [val (I m) (m+1) (by have := h1 m; omega) (h2 m)]
  exact steps _ _ (h1 m) (h2 m)

def Bad : Prop := ∃ x : ℕ → ℕ, x 0 ∈ A.2.2.1 ∧ (∀ m, Stp A (a m) (s m) (d m) (x m) (x (m+1))) ∧
  Good (fun m => prA A (x m))

lemma acc_iff (σ e : Pf) (n : ℕ → ℕ) (hn : StrictMono n)
    (h0 : ∀ i, vv (oneA A) (fA A a s d) 0 (n i) = σ)
    (h1 : ∀ i j, i < j → vv (oneA A) (fA A a s d) (n i) (n j) = e) :
    accA A σ e = true ↔ ¬ Bad A a s d := by
  unfold accA
  rw [decide_eq_true_eq, not_iff_not]
  constructor
  · rintro ⟨⟨q0, c0, q⟩, hy, hi, ⟨q1, c, q2⟩, hz, e1, e2, ec⟩
    simp only at hi e1 e2 ec
    subst e1; subst e2
    rw [← h0 1] at hy
    obtain ⟨_, _, y, hy1, hy2, hy3, _⟩ := (mem_vv A a s d _ _ (Nat.zero_le _) _ _ _).1 hy
    have hz' : ∀ i, ∃ x : ℕ → ℕ, x (n (i+1)) = q2 ∧ x (n (i+2)) = q2 ∧
        (∀ m, n (i+1) ≤ m → m < n (i+2) → Stp A (a m) (s m) (d m) (x m) (x (m+1))) ∧
        c = mn (cap A) (fun m => prA A (x m)) (n (i+1)) (n (i+2)) := by
      intro i
      rw [← h1 (i+1) (i+2) (by omega)] at hz
      exact ((mem_vv A a s d _ _ (hn.monotone (by omega)) _ _ _).1 hz).2.2
    choose z z1 z2 z3 z4 using hz'
    let N : ℕ → ℕ := fun i => if i = 0 then 0 else n i
    have hN : StrictMono N := strictMono_nat_of_lt_succ fun i => by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have := hn (Nat.lt_succ_self 0)
        simp only [N]; simp; exact lt_of_le_of_lt (Nat.zero_le _) this
      · simp only [N, show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, if_false]
        exact hn (Nat.lt_succ_self i)
    obtain ⟨ex, x, hx1, hx2⟩ := glue N hN rfl (fun m u v => Stp A (a m) (s m) (d m) u v)
      (fun i => if i = 0 then y else z (i-1)) (by
        intro i m l1 l2
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact hy3 m (Nat.zero_le _) (by simpa [N] using l2)
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
          simp only [N, Nat.succ_ne_zero, if_false] at l1 l2 ⊢
          exact z3 j m l1 l2) (by
        intro i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp only [N]; simp [hy2, z1]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
          simp only [N, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          rw [z2 j]
          exact (z1 (j+1)).symm)
    have seg : ∀ i m, n (i+1) ≤ m → m ≤ n (i+2) → x m = z i m := by
      intro i m l1 l2
      have := hx2 (i+1) m (by simpa [N] using l1) (by simpa [N] using l2)
      simpa using this
    have segc : ∀ i, c = mn (cap A) (fun m => prA A (z i m)) (n (i+1)) (n (i+2)) := z4
    refine ⟨x, ?_, hx1, c, Nat.even_iff.2 ec, fun M => ?_, n 1 + 1, fun m hm => ?_⟩
    · have := hx2 0 0 (by simp [N]) (Nat.zero_le _)
      rw [this]; simpa [hy1] using hi
    · obtain ⟨m, g1, g2, g3⟩ := mn_att (cap A) (fun m => prA A (z M m)) (fun m => prA_le A _)
        (n (M+1)) (n (M+2)) (hn (by omega))
      have := hn.le_apply (x := M+1)
      refine ⟨m, by omega, ?_⟩
      dsimp only at g3 ⊢
      rw [seg M m (by omega) g2, g3, ← segc M]
    · obtain ⟨i, l1, l2⟩ := ex (m-1)
      have hi : i ≠ 0 := by
        rintro rfl
        simp [N] at l2
        omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
      simp only [N, Nat.succ_ne_zero, if_false] at l1 l2
      change m - 1 < n (j+2) at l2
      dsimp only
      rw [seg j m (by omega) (by omega), segc j]
      exact mn_le' _ (fun m => prA A (z j m)) _ _ m (by omega) (by omega)
  · rintro ⟨x, hx0, hx, c, ec, hc1, M, hc2⟩
    dsimp only at hc1 hc2
    obtain ⟨q, hq⟩ := pigeon (Set.finite_Iio A.2.1) (fun _ => True) (fun i => x (n i))
      (fun i => (hx _).lt1) (fun M => ⟨M, le_rfl, trivial⟩)
    obtain ⟨i, hi, _, xi⟩ := hq M
    obtain ⟨m, hm, em⟩ := hc1 (n i + 1)
    obtain ⟨j, hj, _, xj⟩ := hq (m + i + 1)
    have li := hn.le_apply (x := i)
    have lj := hn.le_apply (x := j)
    have hql : q < A.2.1 := xi ▸ (hx (n i)).lt1
    refine ⟨(x 0, mn (cap A) (fun m => prA A (x m)) 0 (n i), q), ?_, hx0, (q, c, q), ?_, rfl, rfl,
      Nat.even_iff.1 ec⟩
    · rw [← h0 i, mem_vv A a s d _ _ (Nat.zero_le _)]
      exact ⟨(hx 0).lt1, hql, x, rfl, xi, fun m _ _ => hx m, rfl⟩
    · rw [← h1 i j (by omega), mem_vv A a s d _ _ (hn.monotone (by omega))]
      refine ⟨hql, hql, x, xi, xj, fun m _ _ => hx m, ?_⟩
      apply le_antisymm
      · obtain ⟨m', g1, g2, g3⟩ := mn_att (cap A) (fun m => prA A (x m)) (fun m => prA_le A _)
          (n i) (n j) (hn (by omega))
        rw [← g3]
        exact hc2 m' (by omega)
      · rw [← em]
        exact mn_le' _ (fun m => prA A (x m)) _ _ m (by omega) (by omega)

lemma vv_sub (p n : ℕ) : vv (oneA A) (fA A a s d) p n ∈ {l | l ∈ (uni A).sublists} := by
  simp only [Set.mem_setOf_eq, List.mem_sublists]
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    unfold vv
    split_ifs
    · exact List.filter_sublist
    · exact List.filter_sublist

theorem word_iff : Good (fun n => (DD (oneA A) (accA A) (fA A a s d) n).1) ↔ ¬ Bad A a s d :=
  dpa (oneA A) (accA A) (fA A a s d) (List.finite_toSet _) (vv_sub A a s d)
    (fun σ e ⟨n, hn, h0, h1⟩ => acc_iff A a s d σ e n hn h0 h1)

end Trace

def pth (dir : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => dir i.val)

lemma pth_succ (dir : ℕ → Bool) (n : ℕ) : pth dir (n+1) = pth dir n ++ [dir n] := by
  unfold pth
  rw [List.ofFn_succ_last]
  simp

lemma good_half (p : ℕ → ℕ) : Good (fun n => p (n / 2)) ↔ Good p := by
  constructor
  · rintro ⟨c, ec, h1, N, h2⟩
    refine ⟨c, ec, fun M => ?_, N, fun n hn => ?_⟩
    · obtain ⟨n, hn, e⟩ := h1 (2*M)
      exact ⟨n/2, by omega, e⟩
    · have := h2 (2*n) (by omega)
      simpa using this
  · rintro ⟨c, ec, h1, N, h2⟩
    refine ⟨c, ec, fun M => ?_, 2*N, fun n hn => h2 _ (by omega)⟩
    obtain ⟨n, hn, e⟩ := h1 M
    exact ⟨2*n, by omega, by simpa using e⟩

inductive Vt where
  | st (w : List Bool) (q : ℕ)
  | tr (w : List Bool) (t : ℕ × ℕ × ℕ × ℕ)
  | sk

def ownT : Vt → Bool
  | .st _ _ => true
  | .tr _ _ => false
  | .sk => true

def prT (A : PT) : Vt → ℕ
  | .st _ q => prA A q
  | .tr _ t => prA A t.1
  | .sk => 1

def ET (A : PT) (τ : List Bool → ℕ) : Vt → Vt → Prop
  | .st w q, .tr w' t => w' = w ∧ t ∈ A.2.2.2.2 ∧ t.1 = q ∧ t.2.1 = τ w ∧ t.2.2.1 < A.2.1 ∧ t.2.2.2 < A.2.1
  | .st _ _, .sk => True
  | .tr w t, .st w' q => ∃ d : Bool, w' = w ++ [d] ∧ q = tgt d t
  | .sk, .sk => True
  | _, _ => False

def AccT (A : PT) (τ : List Bool → ℕ) : Prop := ∃ ρ : List Bool → ℕ,
  ρ [] ∈ A.2.2.1 ∧ (∀ w, ρ w < A.2.1) ∧
  (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.2.2.2.2) ∧
  ∀ dir : ℕ → Bool, Good (fun n => prA A (ρ (pth dir n)))

lemma run_of_region (A : PT) (τ : List Bool → ℕ) (Z : Set Vt) (f : Vt → Vt)
    (h : Reg (ET A τ) ownT (Wn (prT A) true) true Set.univ ∅ Z f) (q0 : ℕ) (h0 : q0 ∈ A.2.2.1)
    (hn : q0 < A.2.1) (hz : Vt.st [] q0 ∈ Z) : AccT A τ := by
  have nsk : Vt.sk ∉ Z := by
    intro hs
    have e := (h.me _ hs rfl).1
    have e' : f Vt.sk = Vt.sk := by
      cases hf : f Vt.sk <;> rw [hf] at e <;> simp [ET] at e ⊢
    have := h.play (fun _ => Vt.sk) (fun _ => hs) (fun _ => trivial) (fun _ _ => e'.symm)
    obtain ⟨c, ec, h1, _⟩ := this.2 rfl
    obtain ⟨n, _, e⟩ := h1 0
    simp only [prT] at e
    subst e
    exact absurd ec (by decide)
  have step : ∀ w q, Vt.st w q ∈ Z → ∃ t, f (Vt.st w q) = Vt.tr w t ∧ Vt.tr w t ∈ Z ∧
      (t ∈ A.2.2.2.2 ∧ t.1 = q ∧ t.2.1 = τ w ∧ t.2.2.1 < A.2.1 ∧ t.2.2.2 < A.2.1) ∧
      ∀ d, Vt.st (w ++ [d]) (tgt d t) ∈ Z := by
    intro w q hq
    obtain ⟨e, g'⟩ := h.me _ hq rfl
    have g : f (Vt.st w q) ∈ Z := g'.resolve_right (by simp)
    clear g'
    cases hf : f (Vt.st w q) with
    | st w' q' => rw [hf] at e; simp [ET] at e
    | sk => rw [hf] at g; exact absurd g nsk
    | tr w' t =>
      rw [hf] at e g
      obtain ⟨rfl, e⟩ := e
      refine ⟨t, rfl, g, e, fun d => ?_⟩
      exact (h.opp _ g (by simp [ownT]) _ (Set.mem_univ _)
        (show ET A τ (Vt.tr w' t) (Vt.st (w' ++ [d]) (tgt d t)) from ⟨d, rfl, rfl⟩)).resolve_right (by simp)
  choose! t t1 t2 t3 t4 using step
  let r : List Bool → List Bool × ℕ := fun w =>
    w.foldl (fun u d => (u.1 ++ [d], tgt d (t u.1 u.2))) ([], q0)
  have rs : ∀ w d, r (w ++ [d]) = ((r w).1 ++ [d], tgt d (t (r w).1 (r w).2)) := by
    intro w d; simp [r, List.foldl_append]
  have r1 : ∀ w, (r w).1 = w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w d ih => rw [rs, ih]
  have r2 : ∀ w d, (r (w ++ [d])).2 = tgt d (t w (r w).2) := by
    intro w d; rw [rs, r1]
  have rz : ∀ w, Vt.st w (r w).2 ∈ Z := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact hz
    | append_singleton w d ih => rw [r2]; exact t4 _ _ ih d
  refine ⟨fun w => (r w).2, h0, fun w => ?_, fun w => ?_, fun dir => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => exact hn
    | append_singleton w d _ =>
      dsimp only
      rw [r2]
      have := t3 _ _ (rz w)
      cases d <;> simp [tgt, this]
  · dsimp only
    rw [r2, r2]
    obtain ⟨a1, a2, a3, _⟩ := t3 _ _ (rz w)
    have : t w (r w).2 = ((r w).2, τ w, tgt false (t w (r w).2), tgt true (t w (r w).2)) := by
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
      exact ⟨a2, a3, rfl, rfl⟩
    rwa [this] at a1
  · let π : ℕ → Vt := fun n => if n % 2 = 0 then Vt.st (pth dir (n/2)) (r (pth dir (n/2))).2
      else Vt.tr (pth dir (n/2)) (t (pth dir (n/2)) (r (pth dir (n/2))).2)
    have g := h.play π (fun n => by
        simp only [π]; split_ifs
        · exact rz _
        · exact t2 _ _ (rz _)) (fun n => by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · have e1 : (n+1) % 2 = 1 := by omega
          have e2 : (n+1)/2 = n/2 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact ⟨rfl, t3 _ _ (rz _)⟩
        · have e1 : (n+1) % 2 = 0 := by omega
          have e2 : (n+1)/2 = n/2+1 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          refine ⟨dir (n/2), pth_succ _ _, ?_⟩
          rw [pth_succ, r2]) (fun n ov => by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · have e1 : (n+1) % 2 = 1 := by omega
          have e2 : (n+1)/2 = n/2 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact (t1 _ _ (rz _)).symm
        · simp [π, e, ownT] at ov)
    have g := g.2 rfl
    rw [← good_half]
    convert g using 2 with n
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · simp [π, e, prT]
    · simp only [π, e, prT, one_ne_zero, if_false]
      rw [(t3 _ _ (rz (pth dir (n/2)))).2.1]

theorem rabin_core (A : PT) (τ : List Bool → ℕ) : ¬ AccT A τ ↔
    ∃ s : List Bool → ℕ, (∀ w, s w < 2 ^ A.2.2.2.2.length) ∧ ∀ dir : ℕ → Bool,
      ¬ Bad A (fun m => τ (pth dir m)) (fun m => s (pth dir m)) dir := by
  constructor
  · intro na
    obtain ⟨Z, σ, hZ, cov⟩ := determined (ET A τ) ownT (prT A) (cap A + 2) 0 Set.univ
      (by
        rintro (⟨w, q⟩ | ⟨w, t⟩ | _) _
        · exact ⟨Vt.sk, trivial, trivial⟩
        · exact ⟨Vt.st (w ++ [true]) (tgt true t), trivial, true, rfl, rfl⟩
        · exact ⟨Vt.sk, trivial, trivial⟩)
      (by
        rintro (⟨w, q⟩ | ⟨w, t⟩ | _) _
        · have := prA_le A q; simp only [prT]; omega
        · have := prA_le A t.1; simp only [prT]; omega
        · simp only [prT]; omega)
    have h := hZ false
    set f := σ false
    classical
    let bt : List Bool → Fin A.2.2.2.2.length → Bool := fun w i =>
      decide (f (Vt.tr w (tra A i)) = Vt.st (w ++ [true]) (tgt true (tra A i)))
    refine ⟨fun w => Nat.ofBits (bt w), fun w => Nat.ofBits_lt_two_pow _, fun dir => ?_⟩
    rintro ⟨x, x0, hx, gd⟩
    choose i i1 i2 i3 i4 i5 i6 i7 i8 using hx
    have root : Vt.st [] (x 0) ∈ Z false := by
      obtain ⟨b, hb⟩ := cov (Vt.st [] (x 0)) (Set.mem_univ _)
      cases b with
      | false => exact hb
      | true => exact absurd (run_of_region A τ _ _ (hZ true) _ x0 (i4 0) hb) na
    have next : ∀ m, Vt.tr (pth dir m) (tra A (i m)) ∈ Z false →
        f (Vt.tr (pth dir m) (tra A (i m))) = Vt.st (pth dir (m+1)) (x (m+1)) := by
      intro m hm
      have e := (h.me _ hm rfl).1
      have b := i7 m
      rw [Nat.testBit_ofBits_lt _ _ (i1 m)] at b
      simp only [bt] at b
      rw [pth_succ, ← i8 m]
      cases hd : dir m with
      | true => rw [hd] at b; exact of_decide_eq_true b
      | false =>
        rw [hd] at b
        have b := of_decide_eq_false b
        cases hf : f (Vt.tr (pth dir m) (tra A (i m))) with
        | st w q =>
          rw [hf] at e b
          obtain ⟨d', rfl, rfl⟩ := e
          cases d' with
          | true => exact absurd rfl b
          | false => rfl
        | tr w t => rw [hf] at e; exact e.elim
        | sk => rw [hf] at e; exact e.elim
    have mv : ∀ m, ET A τ (Vt.st (pth dir m) (x m)) (Vt.tr (pth dir m) (tra A (i m))) := by
      intro m
      refine ⟨rfl, ?_, i2 m, i3 m, i5 m, i6 m⟩
      unfold tra
      rw [List.getD_eq_getElem _ _ (i1 m)]
      exact List.getElem_mem _
    have s2t : ∀ m, Vt.st (pth dir m) (x m) ∈ Z false → Vt.tr (pth dir m) (tra A (i m)) ∈ Z false :=
      fun m hm => (h.opp _ hm (by simp [ownT]) _ (Set.mem_univ _) (mv m)).resolve_right (by simp)
    have inZ : ∀ m, Vt.st (pth dir m) (x m) ∈ Z false := by
      intro m
      induction m with
      | zero => exact root
      | succ m ih =>
        have t := s2t m ih
        rw [← next m t]
        exact (h.me _ t rfl).2.resolve_right (by simp)
    let π : ℕ → Vt := fun n => if n % 2 = 0 then Vt.st (pth dir (n/2)) (x (n/2))
      else Vt.tr (pth dir (n/2)) (tra A (i (n/2)))
    have g := h.play π (fun n => by
        simp only [π]; split_ifs
        · exact inZ _
        · exact s2t _ (inZ _)) (fun n => by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · have e1 : (n+1) % 2 = 1 := by omega
          have e2 : (n+1)/2 = n/2 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact mv _
        · have e1 : (n+1) % 2 = 0 := by omega
          have e2 : (n+1)/2 = n/2+1 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact ⟨dir (n/2), pth_succ _ _, (i8 _).symm⟩) (fun n ov => by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · simp [π, e, ownT] at ov
        · have e1 : (n+1) % 2 = 0 := by omega
          have e2 : (n+1)/2 = n/2+1 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact (next _ (s2t _ (inZ _))).symm)
    refine absurd (g.1 ?_) (by simp)
    rw [← good_half] at gd
    convert gd using 2 with n
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · simp [π, e, prT]
    · simp only [π, e, prT, one_ne_zero, if_false]
      rw [i2]
  · rintro ⟨s, _, hs⟩ ⟨ρ, h0, hlt, htr, hg⟩
    have ix : ∀ w, ∃ i < A.2.2.2.2.length, tra A i = (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) := by
      intro w
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (htr w)
      exact ⟨i, hi, by unfold tra; rw [List.getD_eq_getElem _ _ hi, e]⟩
    choose i hi ei using ix
    let W : ℕ → List Bool := fun n => Nat.rec [] (fun _ w => w ++ [(s w).testBit (i w)]) n
    let dir : ℕ → Bool := fun n => (s (W n)).testBit (i (W n))
    have hW : ∀ n, pth dir n = W n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pth_succ, ih]
    refine hs dir ⟨fun n => ρ (pth dir n), h0, fun m => ?_, hg dir⟩
    refine ⟨i (pth dir m), hi _, ?_⟩
    rw [ei]
    refine ⟨rfl, rfl, hlt _, hlt _, hlt _, ?_, ?_⟩
    · change (s (pth dir m)).testBit _ = _
      rw [hW]
    · dsimp only
      rw [pth_succ]
      cases dir m <;> rfl

lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have h : (fun n : ℕ => 2 ^ n) = fun n => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => 2 * v) n := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ih]
  rw [h]
  exact Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))

lemma primrec_testBit : Primrec₂ (fun a i : ℕ => a.testBit i) := by
  have hbodd : ∀ n : ℕ, (n % 2 != 0) = n.bodd := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.bodd_succ]
      cases hm : m.bodd <;> simp [hm] at ih ⊢ <;> omega
  have h : (fun p : ℕ × ℕ => p.1.testBit p.2) = fun p => Nat.bodd (p.1 / 2 ^ p.2) := by
    funext ⟨a, i⟩
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hbodd]
  exact Primrec.to₂ (Primrec.of_eq
    (Primrec.nat_bodd.comp (Primrec.nat_div.comp Primrec.fst (primrec_pow2.comp Primrec.snd)))
    (fun p => (congrFun h p).symm))


abbrev ST := ℕ × List (Pf × List Pf)

def stT (A : PT) (a s : ℕ) (d : Bool) (x : ST) : ST := dstep (oneA A) (accA A) (stA A a s d) x

def bl (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => Nat.succ (Nat.pair B (bl B L))

lemma pair_mono {a a' b b' : ℕ} (h : a ≤ a') (h' : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · rcases Nat.lt_or_eq_of_le h' with h' | rfl
    · exact le_of_lt (lt_trans (Nat.pair_lt_pair_left _ h) (Nat.pair_lt_pair_right _ h'))
    · exact le_of_lt (Nat.pair_lt_pair_left _ h)
  · rcases Nat.lt_or_eq_of_le h' with h' | rfl
    · exact le_of_lt (Nat.pair_lt_pair_right _ h')
    · exact le_rfl

lemma bl_bound {α : Type} [Encodable α] (B : ℕ) : ∀ (L : ℕ) (l : List α),
    (∀ x ∈ l, Encodable.encode x ≤ B) → l.length ≤ L → Encodable.encode l ≤ bl B L := by
  intro L
  induction L with
  | zero =>
    intro l _ h
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [bl]
  | succ L ih =>
    intro l h1 h2
    cases l with
    | nil => simp
    | cons a t =>
      rw [Encodable.encode_list_cons]
      exact Nat.succ_le_succ (pair_mono (h1 a (by simp))
        (ih t (fun x hx => h1 x (by simp [hx])) (by simpa using h2)))

def MM (A : PT) : ℕ := 2 ^ (uni A).length
def bP (A : PT) : ℕ := bl (Nat.pair A.2.1 (Nat.pair (cap A) A.2.1)) (uni A).length
def NN (A : PT) : ℕ := Nat.pair (2 * MM A + 3) (bl (Nat.pair (bP A) (bl (bP A) (MM A))) (MM A)) + 1

lemma pf_bound (A : PT) (l : Pf) (h : l.Sublist (uni A)) : Encodable.encode l ≤ bP A := by
  refine bl_bound _ _ _ ?_ h.length_le
  rintro ⟨q, c, q'⟩ hx
  obtain ⟨h1, h2, h3⟩ := (mem_uni A q c q').1 (h.subset hx)
  simp only [Encodable.encode_prod_val, Encodable.encode_nat]
  exact pair_mono h1.le (pair_mono h2 h3.le)

lemma PL_len (A : PT) (a s : ℕ → ℕ) (d : ℕ → Bool) (n : ℕ) :
    (PL (oneA A) (fA A a s d) n).length ≤ MM A := by
  classical
  have nd : (PL (oneA A) (fA A a s d) n).Nodup := List.Nodup.filter _ List.nodup_range
  have nd' : ((PL (oneA A) (fA A a s d) n).map (fun p => vv (oneA A) (fA A a s d) p n)).Nodup := by
    refine List.Nodup.map_on ?_ nd
    intro p hp q hq e
    have h1 := ((mem_PL _ _).1 hp).2
    have h2 := ((mem_PL _ _).1 hq).2
    rcases lt_trichotomy p q with h | h | h
    · exact absurd e (h2 p h)
    · exact h
    · exact absurd e.symm (h1 q h)
  have sub : ((PL (oneA A) (fA A a s d) n).map (fun p => vv (oneA A) (fA A a s d) p n)) ⊆
      (uni A).sublists := by
    intro l hl
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hl
    exact vv_sub A a s d p n
  have := (nd'.subperm sub).length_le
  simpa [List.length_sublists, MM] using this

lemma DD_bound (A : PT) (a s : ℕ → ℕ) (d : ℕ → Bool) (n : ℕ) :
    Encodable.encode (DD (oneA A) (accA A) (fA A a s d) n) < NN A := by
  have vb : ∀ p m, Encodable.encode (vv (oneA A) (fA A a s d) p m) ≤ bP A := fun p m =>
    pf_bound A _ (List.mem_sublists.1 (vv_sub A a s d p m))
  have h1 : (DD (oneA A) (accA A) (fA A a s d) n).1 ≤ 2 * MM A + 3 := by
    cases n with
    | zero => simp [DD, dinit]
    | succ n =>
      rw [DD_pr]
      have key : ∀ (l : List ℕ) (b : ℕ), l.foldr min b ≤ b := by
        intro l b
        induction l with
        | nil => simp
        | cons x t ih => exact le_trans (min_le_right _ _) ih
      refine le_trans (key _ _) ?_
      have := PL_len A a s d n
      simp only [List.length_map, QQ, List.length_append, List.length_cons, List.length_nil]
      omega
  have h2 : Encodable.encode (DD (oneA A) (accA A) (fA A a s d) n).2 ≤
      bl (Nat.pair (bP A) (bl (bP A) (MM A))) (MM A) := by
    rw [DD_inv]
    refine bl_bound _ _ _ ?_ (by simpa using PL_len A a s d n)
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    rw [Encodable.encode_prod_val]
    refine pair_mono (vb _ _) ?_
    cases p with
    | zero => simp [sn]
    | succ p =>
      refine bl_bound _ _ _ ?_ (by simpa [sn] using PL_len A a s d p)
      intro y hy
      obtain ⟨p', _, rfl⟩ := List.mem_map.1 hy
      exact vb _ _
  have e : Encodable.encode (DD (oneA A) (accA A) (fA A a s d) n) =
      Nat.pair (DD (oneA A) (accA A) (fA A a s d) n).1
        (Encodable.encode (DD (oneA A) (accA A) (fA A a s d) n).2) := by
    rw [← Encodable.encode_nat (DD (oneA A) (accA A) (fA A a s d) n).1, ← Encodable.encode_prod_val]
  rw [e]
  exact Nat.lt_succ_of_le (pair_mono h1 h2)

def dc (c : ℕ) : ST := (Encodable.decode (α := ST) c).getD (0, [])

lemma dc_enc (x : ST) : dc (Encodable.encode x) = x := by
  unfold dc
  rw [Encodable.encodek]; rfl

def comp (A : PT) : PT :=
  (A.1, NN A, [Encodable.encode (dinit (oneA A) : ST)], (List.range (NN A)).map (fun c => (dc c).1),
    (List.range (NN A)).flatMap fun c => (List.range (2 ^ A.1)).flatMap fun a =>
      (List.range (2 ^ A.2.2.2.2.length)).map fun s =>
        (c, a, Encodable.encode (stT A a s false (dc c)), Encodable.encode (stT A a s true (dc c))))

lemma mem_comp (A : PT) (c a x y : ℕ) : (c, a, x, y) ∈ (comp A).2.2.2.2 ↔
    c < NN A ∧ a < 2 ^ A.1 ∧ ∃ s < 2 ^ A.2.2.2.2.length,
      Encodable.encode (stT A a s false (dc c)) = x ∧ Encodable.encode (stT A a s true (dc c)) = y := by
  simp only [comp, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c', h1, a', h2, s, h3, rfl, rfl, h4, h5⟩
    exact ⟨h1, h2, s, h3, h4, h5⟩
  · rintro ⟨h1, h2, s, h3, h4, h5⟩
    exact ⟨c, h1, a, h2, s, h3, rfl, rfl, h4, h5⟩

lemma pr_comp (A : PT) (x : ST) (h : Encodable.encode x < NN A) :
    prA (comp A) (Encodable.encode x) = x.1 := by
  unfold prA comp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some,
    Option.getD_some, dc_enc]

theorem comp_iff (A : PT) (τ : List Bool → ℕ) (hτ : ∀ w, τ w < 2 ^ A.1) :
    AccT (comp A) τ ↔ ¬ AccT A τ := by
  rw [rabin_core]
  constructor
  · rintro ⟨ρ, h0, hlt, htr, hg⟩
    have h : ∀ w, ∃ s < 2 ^ A.2.2.2.2.length,
        Encodable.encode (stT A (τ w) s false (dc (ρ w))) = ρ (w ++ [false]) ∧
        Encodable.encode (stT A (τ w) s true (dc (ρ w))) = ρ (w ++ [true]) := fun w =>
      ((mem_comp A _ _ _ _).1 (htr w)).2.2
    choose s hs hs0 hs1 using h
    refine ⟨s, hs, fun dir => ?_⟩
    rw [← word_iff]
    have key : ∀ n, ρ (pth dir n) = Encodable.encode (DD (oneA A) (accA A)
        (fA A (fun m => τ (pth dir m)) (fun m => s (pth dir m)) dir) n) := by
      intro n
      induction n with
      | zero =>
        rw [show pth dir 0 = [] by simp [pth]]
        simpa [comp, DD] using h0
      | succ n ih =>
        have : ρ (pth dir n ++ [dir n]) =
            Encodable.encode (stT A (τ (pth dir n)) (s (pth dir n)) (dir n) (dc (ρ (pth dir n)))) := by
          cases dir n
          · exact (hs0 _).symm
          · exact (hs1 _).symm
        rw [pth_succ, this, ih, dc_enc]
        rfl
    convert hg dir using 2 with n
    rw [key, pr_comp _ _ (DD_bound _ _ _ _ _)]
  · rintro ⟨s, hs, hd⟩
    let r : List Bool → List Bool × ST := fun w =>
      w.foldl (fun u d => (u.1 ++ [d], stT A (τ u.1) (s u.1) d u.2)) ([], dinit (oneA A))
    have rs : ∀ w d, r (w ++ [d]) = ((r w).1 ++ [d], stT A (τ (r w).1) (s (r w).1) d (r w).2) := by
      intro w d; simp [r, List.foldl_append]
    have r1 : ∀ w, (r w).1 = w := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w d ih => rw [rs, ih]
    have r2 : ∀ w d, (r (w ++ [d])).2 = stT A (τ w) (s w) d (r w).2 := by
      intro w d; rw [rs, r1]
    have key : ∀ dir n, (r (pth dir n)).2 = DD (oneA A) (accA A)
        (fA A (fun m => τ (pth dir m)) (fun m => s (pth dir m)) dir) n := by
      intro dir n
      induction n with
      | zero => rfl
      | succ n ih => rw [pth_succ, r2, ih]; rfl
    have lt : ∀ w, Encodable.encode (r w).2 < NN A := by
      intro w
      have : w = pth (fun i => w.getD i false) w.length := by
        unfold pth
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [List.getD_eq_getElem?_getD, h1]
      rw [this, key]
      exact DD_bound _ _ _ _ _
    refine ⟨fun w => Encodable.encode (r w).2, ?_, lt, fun w => ?_, fun dir => ?_⟩
    · simp [comp, r]
    · rw [mem_comp]
      refine ⟨lt w, hτ w, s w, hs w, ?_, ?_⟩ <;> rw [dc_enc] <;>
        exact congrArg Encodable.encode (r2 _ _).symm
    · have := (word_iff A _ _ dir).2 (hd dir)
      convert this using 2 with n
      rw [pr_comp _ _ (lt _), key]

section Prim
open Primrec

lemma p_pr : Primrec₂ prA :=
  (Primrec.list_getD 0).comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))) snd

lemma p_cap : Primrec cap :=
  Primrec.list_foldr (f := fun A : PT => A.2.2.2.1) (g := fun _ => 0) (h := fun _ x => max x.1 x.2)
    (fst.comp (snd.comp (snd.comp snd))) (Primrec.const 0)
    (Primrec.nat_max.comp (fst.comp snd) (snd.comp snd))

lemma p_tra : Primrec₂ tra :=
  (Primrec.list_getD (0,0,0,0)).comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))) snd

lemma p_tgt : Primrec₂ tgt :=
  Primrec.ite (Primrec.eq.comp fst (Primrec.const true))
    (snd.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp (snd.comp snd)))

lemma p_uni : Primrec uni := by
  unfold uni
  refine Primrec.list_flatMap (Primrec.list_range.comp (fst.comp snd)) ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp (p_cap.comp fst))) ?_
  refine Primrec.list_map (Primrec.list_range.comp (fst.comp (snd.comp (fst.comp fst)))) ?_
  exact Primrec.pair (snd.comp (fst.comp fst)) (Primrec.pair (snd.comp fst) snd)

abbrev Env := PT × ℕ × ℕ × Bool

lemma g_conj {E : Type} [Primcodable E] {t : E → ℕ × ℕ × ℕ × ℕ} {q a n s i q' : E → ℕ} {d : E → Bool}
    (ht : Primrec t) (hq : Primrec q) (ha : Primrec a) (hn : Primrec n) (hs : Primrec s)
    (hi : Primrec i) (hq' : Primrec q') (hd : Primrec d) :
    PrimrecPred (fun e => (t e).1 = q e ∧ (t e).2.1 = a e ∧ q e < n e ∧ (t e).2.2.1 < n e ∧
      (t e).2.2.2 < n e ∧ (s e).testBit (i e) = d e ∧ tgt (d e) (t e) = q' e) := by
  have hb : Primrec (fun e => (s e).testBit (i e)) := primrec_testBit.comp hs hi
  have hg : Primrec (fun e => tgt (d e) (t e)) := p_tgt.comp hd ht
  have c1 : PrimrecPred (fun e => (t e).1 = q e) := Primrec.eq.comp (fst.comp ht) hq
  have c2 : PrimrecPred (fun e => (t e).2.1 = a e) := Primrec.eq.comp (fst.comp (snd.comp ht)) ha
  have c3 : PrimrecPred (fun e => q e < n e) := Primrec.nat_lt.comp hq hn
  have c4 : PrimrecPred (fun e => (t e).2.2.1 < n e) :=
    Primrec.nat_lt.comp (fst.comp (snd.comp (snd.comp ht))) hn
  have c5 : PrimrecPred (fun e => (t e).2.2.2 < n e) :=
    Primrec.nat_lt.comp (snd.comp (snd.comp (snd.comp ht))) hn
  have c6 : PrimrecPred (fun e => (s e).testBit (i e) = d e) := Primrec.eq.comp hb hd
  have c7 : PrimrecPred (fun e => tgt (d e) (t e) = q' e) := Primrec.eq.comp hg hq'
  exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and c7)))))

def StpR (i : ℕ) (e : Env × ℕ × ℕ) : Prop := (tra e.1.1 i).1 = e.2.1 ∧
  (tra e.1.1 i).2.1 = e.1.2.1 ∧ e.2.1 < e.1.1.2.1 ∧
  (tra e.1.1 i).2.2.1 < e.1.1.2.1 ∧ (tra e.1.1 i).2.2.2 < e.1.1.2.1 ∧
  e.1.2.2.1.testBit i = e.1.2.2.2 ∧ tgt e.1.2.2.2 (tra e.1.1 i) = e.2.2

lemma p_StpR : PrimrecRel StpR := by
  have hv : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1) := fst.comp snd
  have hA : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.1) := fst.comp hv
  have hn : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.1.2.1) := fst.comp (snd.comp hA)
  have ha : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.2.1) := fst.comp (snd.comp hv)
  have hs : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.2.2.1) := fst.comp (snd.comp (snd.comp hv))
  have hd : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.2.2.2) := snd.comp (snd.comp (snd.comp hv))
  have hq : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.2.1) := fst.comp (snd.comp snd)
  have hq' : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.2.2) := snd.comp (snd.comp snd)
  have ht : Primrec (fun x : ℕ × Env × ℕ × ℕ => tra x.2.1.1 x.1) := p_tra.comp hA fst
  have h := g_conj ht hq ha hn hs (fst : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.1)) hq' hd
  exact h

lemma g_ex {E : Type} [Primcodable E] {R : ℕ → E → Prop} {l : E → ℕ} (hR : PrimrecRel R)
    (hl : Primrec l) : PrimrecPred (fun e => ∃ i < l e, R i e) := by
  have hi : Primrec (fun e : E => e) := Primrec.id
  have h := PrimrecRel.exists_mem_list hR
  have h' : PrimrecPred (fun e => ∃ i ∈ List.range (l e), R i e) :=
    h.comp (Primrec.list_range.comp hl) hi
  exact h'.of_eq (fun e => by simp only [List.mem_range])

lemma p_len : Primrec (fun e : Env × ℕ × ℕ => e.1.1.2.2.2.2.length) :=
  Primrec.list_length.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))

lemma p_StpE : PrimrecPred (fun e : Env × ℕ × ℕ => ∃ i < e.1.1.2.2.2.2.length, StpR i e) :=
  g_ex p_StpR p_len

lemma stp_iff (e : Env × ℕ × ℕ) : (∃ i < e.1.1.2.2.2.2.length, StpR i e) ↔
    Stp e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2.1 e.2.2 := Iff.rfl

lemma p_Stp : PrimrecPred (fun e : Env × ℕ × ℕ => Stp e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2.1 e.2.2) :=
  p_StpE.of_eq stp_iff

lemma p_oneA : Primrec oneA := by
  have hR : PrimrecRel (fun (x : ℕ × ℕ × ℕ) (A : PT) => x.2.2 = x.1 ∧ x.2.1 = cap A) :=
    (Primrec.eq.comp (snd.comp (snd.comp fst)) (fst.comp fst)).and
      (Primrec.eq.comp (fst.comp (snd.comp fst)) (p_cap.comp snd))
  exact (PrimrecRel.listFilter hR).comp p_uni Primrec.id

lemma p_stA : Primrec (fun e : Env × Pf => stA e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2) := by
  have h1 : PrimrecRel (fun (y : ℕ × ℕ × ℕ) (z : (ℕ × ℕ × ℕ) × Env) => y.1 = z.1.1 ∧
      Stp z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 y.2.2 z.1.2.2 ∧
      z.1.2.1 = min y.2.1 (prA z.2.1 z.1.2.2)) := by
    have hx : Primrec (fun w : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × Env => w.2.1) := fst.comp snd
    have he : Primrec (fun w : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × Env => w.2.2) := snd.comp snd
    exact (Primrec.eq.comp (fst.comp fst) (fst.comp hx)).and
      ((p_Stp.comp (Primrec.pair he (Primrec.pair (snd.comp (snd.comp fst)) (snd.comp (snd.comp hx))))).and
      (Primrec.eq.comp (fst.comp (snd.comp hx)) (Primrec.nat_min.comp (fst.comp (snd.comp fst))
        (p_pr.comp (fst.comp he) (snd.comp (snd.comp hx))))))
  have hR : PrimrecRel (fun (x : ℕ × ℕ × ℕ) (e : Env × Pf) => ∃ y ∈ e.2, y.1 = x.1 ∧
      Stp e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 y.2.2 x.2.2 ∧ x.2.1 = min y.2.1 (prA e.1.1 x.2.2)) :=
    (PrimrecRel.exists_mem_list h1).comp (snd.comp snd) (Primrec.pair fst (fst.comp snd))
  exact (PrimrecRel.listFilter hR).comp (p_uni.comp (fst.comp fst)) Primrec.id

lemma p_accA : Primrec (fun e : PT × Pf × Pf => accA e.1 e.2.1 e.2.2) := by
  have h1 : PrimrecRel (fun (z y : ℕ × ℕ × ℕ) => y.2.2 = z.1 ∧ z.2.2 = z.1 ∧ z.2.1 % 2 = 0) :=
    (Primrec.eq.comp (snd.comp (snd.comp snd)) (fst.comp fst)).and
      ((Primrec.eq.comp (snd.comp (snd.comp fst)) (fst.comp fst)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (fst.comp (snd.comp fst)) (Primrec.const 2)) (Primrec.const 0)))
  have hm : PrimrecRel (fun (L : List ℕ) (b : ℕ) => ∃ a ∈ L, a = b) :=
    PrimrecRel.exists_mem_list Primrec.eq
  have h2 : PrimrecRel (fun (y : ℕ × ℕ × ℕ) (e : PT × Pf) => y.1 ∈ e.1.2.2.1 ∧
      ∃ z ∈ e.2, y.2.2 = z.1 ∧ z.2.2 = z.1 ∧ z.2.1 % 2 = 0) := by
    refine PrimrecPred.and ?_ ((PrimrecRel.exists_mem_list h1).comp (snd.comp snd) fst)
    exact (hm.comp (fst.comp (snd.comp (snd.comp (fst.comp snd)))) (fst.comp fst)).of_eq
      (fun x => by simp)
  have h3 : PrimrecPred (fun e : PT × Pf × Pf => ¬ ∃ y ∈ e.2.1, y.1 ∈ e.1.2.2.1 ∧
      ∃ z ∈ e.2.2, y.2.2 = z.1 ∧ z.2.2 = z.1 ∧ z.2.1 % 2 = 0) :=
    ((PrimrecRel.exists_mem_list h2).comp (fst.comp snd) (Primrec.pair fst (snd.comp snd))).not
  exact h3.decide

section Gen
variable {E S : Type} [Primcodable E] [Primcodable S] [DecidableEq S]

lemma g_cnd {one : E → S} {f : E → S → S} {L : E → List (S × List S)} (h1 : Primrec one)
    (hf : Primrec₂ f) (hL : Primrec L) : Primrec (fun e => cnd (one e) (f e) (L e)) := by
  have a1 : Primrec₂ (fun (e : E) (x : S × List S) => f e x.1) := hf.comp fst (fst.comp snd)
  have a2 : Primrec₂ (fun (e : E) (x : S × List S) => (f e x.1, x.2)) :=
    Primrec.pair a1 (snd.comp snd)
  have a3 : Primrec (fun e => (L e).map (fun x => f e x.1)) := Primrec.list_map hL a1
  have a4 : Primrec (fun e => (L e).map (fun x => (f e x.1, x.2))) := Primrec.list_map hL a2
  have a5 : Primrec (fun e => [(one e, (L e).map (fun x => f e x.1))]) :=
    Primrec.list_cons.comp (Primrec.pair h1 a3) (Primrec.const [])
  exact Primrec.list_append.comp a4 a5

lemma g_getD {T : Type} [Primcodable T] {L : E → List T} {i : E → ℕ} {d : E → T} (hL : Primrec L)
    (hi : Primrec i) (hd : Primrec d) : Primrec (fun e => (L e).getD (i e) (d e)) := by
  have h : Primrec (fun e => ((L e)[i e]?).getD (d e)) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hL hi) hd
  exact h.of_eq (fun e => by simp [List.getD_eq_getElem?_getD])

variable {one : E → S} {C : E → List (S × List S)}

lemma g_el (h1 : Primrec one) (hC : Primrec C) :
    Primrec (fun e : E × ℕ => (C e.1).getD e.2 (one e.1, [])) :=
  g_getD (hC.comp fst) snd (Primrec.pair (h1.comp fst) (Primrec.const []))

lemma g_slot (h1 : Primrec one) (hC : Primrec C) :
    Primrec (fun e : E × ℕ => slot (one e.1) (C e.1) e.2) := by
  have a1 : Primrec (fun e : E × ℕ => ((C e.1).getD e.2 (one e.1, [])).1) := fst.comp (g_el h1 hC)
  have a2 : Primrec (fun e : E × ℕ => (C e.1).map Prod.fst) :=
    Primrec.list_map (hC.comp fst) (fst.comp snd)
  exact Primrec.list_idxOf.comp a1 a2

lemma g_rng (hC : Primrec C) : Primrec (fun e => List.range (C e).length) :=
  Primrec.list_range.comp (Primrec.list_length.comp hC)

lemma g_kp (h1 : Primrec one) (hC : Primrec C) : Primrec (fun e => kp (one e) (C e)) := by
  have sw : Primrec (fun x : ℕ × E => (x.2, x.1)) := Primrec.pair snd fst
  have hs : Primrec (fun x : ℕ × E => slot (one x.2) (C x.2) x.1) := (g_slot h1 hC).comp sw
  have hR : PrimrecRel (fun (j : ℕ) (e : E) => slot (one e) (C e) j = j) := Primrec.eq.comp hs fst
  have hi : Primrec (fun e : E => e) := Primrec.id
  have hf : Primrec (fun e : E =>
      (List.range (C e).length).filter (fun j => decide (slot (one e) (C e) j = j))) :=
    (PrimrecRel.listFilter hR).comp (g_rng hC) hi
  have hg : Primrec₂ (fun (e : E) (j : ℕ) => (C e).getD j (one e, [])) := g_el h1 hC
  exact Primrec.list_map hf hg

lemma g_ev {acc : E → S → S → Bool} (h1 : Primrec one) (hC : Primrec C)
    (ha : Primrec (fun e : E × S × S => acc e.1 e.2.1 e.2.2)) :
    Primrec (fun e => ev (one e) (acc e) (C e)) := by
  have hs := g_slot h1 hC
  have h1' : Primrec (fun e : E × ℕ => one e.1) := h1.comp fst
  have b : Primrec (fun e : E × ℕ => ((C e.1).getD e.2 (one e.1, [])).2) := snd.comp (g_el h1 hC)
  have c0 := g_getD b (Primrec.const 0) h1'
  have ck := g_getD b hs h1'
  have hacc : Primrec (fun e : E × ℕ => acc e.1 (((C e.1).getD e.2 (one e.1, [])).2.getD 0 (one e.1))
      (((C e.1).getD e.2 (one e.1, [])).2.getD (slot (one e.1) (C e.1) e.2) (one e.1))) :=
    ha.comp (Primrec.pair fst (Primrec.pair c0 ck))
  have hi : Primrec (fun e : E × ℕ => if acc e.1 (((C e.1).getD e.2 (one e.1, [])).2.getD 0 (one e.1))
      (((C e.1).getD e.2 (one e.1, [])).2.getD (slot (one e.1) (C e.1) e.2) (one e.1)) = true
      then [2 * slot (one e.1) (C e.1) e.2 + 2] else []) :=
    Primrec.ite (Primrec.eq.comp hacc (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hs)
        (Primrec.const 2)) (Primrec.const [])) (Primrec.const [])
  have ho : Primrec (fun e : E × ℕ => 2 * e.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) snd)
  have hb := Primrec.ite (Primrec.eq.comp hs snd) (Primrec.const []) (Primrec.list_cons.comp ho hi)
  exact Primrec.list_flatMap (g_rng hC) hb

lemma g_prj {acc : E → S → S → Bool} (h1 : Primrec one) (hC : Primrec C)
    (ha : Primrec (fun e : E × S × S => acc e.1 e.2.1 e.2.2)) :
    Primrec (fun e => prj (one e) (acc e) (C e)) := by
  have hb : Primrec (fun e => 2 * (C e).length + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp hC))
  have hm : Primrec₂ (fun (_ : E) (x : ℕ × ℕ) => min x.1 x.2) :=
    Primrec.nat_min.comp (fst.comp snd) (snd.comp snd)
  exact Primrec.list_foldr (g_ev h1 hC ha) hb hm

lemma g_dstep {acc : E → S → S → Bool} {f : E → S → S} {x : E → ℕ × List (S × List S)}
    (h1 : Primrec one) (ha : Primrec (fun e : E × S × S => acc e.1 e.2.1 e.2.2))
    (hf : Primrec₂ f) (hx : Primrec x) : Primrec (fun e => dstep (one e) (acc e) (f e) (x e)) := by
  have hc := g_cnd h1 hf (snd.comp hx)
  exact Primrec.pair (g_prj h1 hc ha) (g_kp h1 hc)

end Gen

lemma g_acc {E : Type} [Primcodable E] {A : E → PT} {u v : E → Pf} (hA : Primrec A) (hu : Primrec u)
    (hv : Primrec v) : Primrec (fun e => accA (A e) (u e) (v e)) :=
  p_accA.comp (Primrec.pair hA (Primrec.pair hu hv))

lemma g_stA {E : Type} [Primcodable E] {w : E → Env} {v : E → Pf} (hw : Primrec w)
    (hv : Primrec v) : Primrec (fun e => stA (w e).1 (w e).2.1 (w e).2.2.1 (w e).2.2.2 (v e)) :=
  p_stA.comp (Primrec.pair hw hv)

set_option maxHeartbeats 2000000 in
lemma g_stT {E : Type} [Primcodable E] {w : E → Env} {x : E → ST} (hw : Primrec w)
    (hx : Primrec x) : Primrec (fun e => stT (w e).1 (w e).2.1 (w e).2.2.1 (w e).2.2.2 (x e)) := by
  have hA : Primrec (fun e => (w e).1) := fst.comp hw
  have h1 : Primrec (fun e => oneA (w e).1) := p_oneA.comp hA
  have ha : Primrec (fun e : E × Pf × Pf => accA (w e.1).1 e.2.1 e.2.2) :=
    g_acc (hA.comp fst) (fst.comp snd) (snd.comp snd)
  have hf : Primrec₂ (fun (e : E) (v : Pf) =>
      stA (w e).1 (w e).2.1 (w e).2.2.1 (w e).2.2.2 v) := g_stA (hw.comp fst) snd
  unfold stT
  exact g_dstep h1 ha hf hx

lemma p_stT : Primrec (fun e : Env × ST => stT e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2) :=
  g_stT fst snd

lemma p_bl : Primrec₂ bl := by
  have h : Primrec₂ (fun (B : ℕ) (x : ℕ × ℕ) => Nat.succ (Nat.pair B x.2)) :=
    Primrec.succ.comp (Primrec₂.natPair.comp fst (snd.comp snd))
  have hr : Primrec₂ (fun B L : ℕ => (Nat.rec 0 (fun n IH => Nat.succ (Nat.pair B (n, IH).2)) L : ℕ)) :=
    Primrec.nat_rec (f := fun _ : ℕ => 0) (Primrec.const 0) h
  refine hr.of_eq fun B L => ?_
  induction L with
  | zero => rfl
  | succ L ih => exact congrArg (fun z => Nat.succ (Nat.pair B z)) ih

lemma p_MM : Primrec MM := primrec_pow2.comp (Primrec.list_length.comp p_uni)

lemma p_bP : Primrec bP :=
  p_bl.comp (Primrec₂.natPair.comp (fst.comp snd) (Primrec₂.natPair.comp p_cap (fst.comp snd)))
    (Primrec.list_length.comp p_uni)

lemma p_NN : Primrec NN :=
  Primrec.succ.comp (Primrec₂.natPair.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) p_MM) (Primrec.const 3))
    (p_bl.comp (Primrec₂.natPair.comp p_bP (p_bl.comp p_bP p_MM)) p_MM))

lemma p_dc : Primrec dc :=
  Primrec.option_getD.comp (Primrec.decode (α := ST)) (Primrec.const (0, []))

lemma p_init : Primrec (fun A : PT => [Encodable.encode (dinit (oneA A) : ST)]) := by
  have h : Primrec (fun A : PT => ((1, [(oneA A, [])]) : ST)) :=
    Primrec.pair (Primrec.const 1) (Primrec.list_cons.comp
      (Primrec.pair p_oneA (Primrec.const [])) (Primrec.const []))
  exact Primrec.list_cons.comp (Primrec.encode.comp h) (Primrec.const [])

lemma p_rN : Primrec (fun A : PT => List.range (NN A)) := Primrec.list_range.comp p_NN

lemma p_prs : Primrec (fun A : PT => (List.range (NN A)).map (fun c => (dc c).1)) := by
  have h : Primrec₂ (fun (_ : PT) (c : ℕ) => (dc c).1) := fst.comp (p_dc.comp snd)
  exact Primrec.list_map p_rN h

lemma p_ent (d : Bool) : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ =>
    Encodable.encode (stT x.1.1.1 x.1.2 x.2 d (dc x.1.1.2))) := by
  have hA : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => x.1.1.1) := fst.comp (fst.comp fst)
  have hc : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => dc x.1.1.2) := p_dc.comp (snd.comp (fst.comp fst))
  have ha : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => x.1.2) := snd.comp fst
  have hv : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ =>
      (((x.1.1.1, x.1.2, x.2, d), dc x.1.1.2) : Env × ST)) :=
    Primrec.pair (Primrec.pair hA (Primrec.pair ha (Primrec.pair snd (Primrec.const d)))) hc
  have hs := p_stT.comp hv
  exact Primrec.encode.comp hs

lemma p_trs : Primrec (fun A : PT => (List.range (NN A)).flatMap fun c =>
    (List.range (2 ^ A.1)).flatMap fun a => (List.range (2 ^ A.2.2.2.2.length)).map fun s =>
      (c, a, Encodable.encode (stT A a s false (dc c)), Encodable.encode (stT A a s true (dc c)))) := by
  have hc : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => x.1.1.2) := snd.comp (fst.comp fst)
  have ha : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => x.1.2) := snd.comp fst
  have k1 : Primrec₂ (fun (x : (PT × ℕ) × ℕ) (s : ℕ) => (x.1.2, x.2,
      Encodable.encode (stT x.1.1 x.2 s false (dc x.1.2)),
      Encodable.encode (stT x.1.1 x.2 s true (dc x.1.2)))) :=
    Primrec.pair hc (Primrec.pair ha (Primrec.pair (p_ent false) (p_ent true)))
  have r1 : Primrec (fun x : (PT × ℕ) × ℕ => List.range (2 ^ x.1.1.2.2.2.2.length)) :=
    Primrec.list_range.comp (primrec_pow2.comp (Primrec.list_length.comp
      (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))
  have k2 : Primrec₂ (fun (x : PT × ℕ) (a : ℕ) => (List.range (2 ^ x.1.2.2.2.2.length)).map fun s =>
      (x.2, a, Encodable.encode (stT x.1 a s false (dc x.2)),
        Encodable.encode (stT x.1 a s true (dc x.2)))) := Primrec.list_map r1 k1
  have r2 : Primrec (fun x : PT × ℕ => List.range (2 ^ x.1.1)) :=
    Primrec.list_range.comp (primrec_pow2.comp (fst.comp fst))
  have k3 : Primrec₂ (fun (A : PT) (c : ℕ) => (List.range (2 ^ A.1)).flatMap fun a =>
      (List.range (2 ^ A.2.2.2.2.length)).map fun s =>
      (c, a, Encodable.encode (stT A a s false (dc c)), Encodable.encode (stT A a s true (dc c)))) :=
    Primrec.list_flatMap r2 k2
  exact Primrec.list_flatMap p_rN k3

lemma p_comp : Primrec comp :=
  Primrec.pair fst (Primrec.pair p_NN (Primrec.pair p_init (Primrec.pair p_prs p_trs)))

end Prim

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H3

open OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H3 in
theorem OMA.solution : OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.H3 :=
  ⟨comp, p_comp.to_comp, fun A => ⟨rfl, fun τ hτ => comp_iff A τ hτ⟩⟩
