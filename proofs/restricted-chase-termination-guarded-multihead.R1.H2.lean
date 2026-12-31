import OMAReductions.R_restricted_chase_termination_guarded_multihead_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Idea: add to every bag the first completion events of all pinned subqueries of rule
-- bodies and heads (pins in the bag), and the first occurrences of its values. Let E be
-- chronology restricted to pairs of events that share an enlarged bag.

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H2

open OMA.S_restricted_chase_termination_guarded_multihead

/-! ### Trees coded by a parent function -/

inductive T (p : ℕ → ℕ) (c : ℕ) : ℕ → Prop
  | refl : T p c c
  | step {u : ℕ} : 1 ≤ u → T p c (p u) → T p c u

def Tree (p : ℕ → ℕ) (B : ℕ → Finset ℕ) : Prop :=
  ∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)

def Sd (p : ℕ → ℕ) (t c : ℕ) (W : Set ℕ) : Prop :=
  (1 ≤ t ∧ c = p t ∧ W = {v | ¬ T p t v}) ∨ (1 ≤ c ∧ t = p c ∧ W = {v | T p c v})

section tree
variable {p : ℕ → ℕ} {B : ℕ → Finset ℕ}

lemma Tree.lt (hT : Tree p B) {j : ℕ} (h : 1 ≤ j) : p j < j := (hT 0 j h).1

lemma T_ge (hT : Tree p B) {c u : ℕ} (h : T p c u) : c ≤ u := by
  induction h with
  | refl => exact le_rfl
  | step hu _ ih => exact ih.trans (hT.lt hu).le

lemma T_root (hT : Tree p B) (u : ℕ) : T p 0 u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | h
    · exact T.refl
    · exact T.step h (ih _ (hT.lt h))

lemma T_child {t u : ℕ} (h : T p t u) : t = u ∨ ∃ c, 1 ≤ c ∧ p c = t ∧ T p c u := by
  induction h with
  | refl => exact Or.inl rfl
  | @step u hu _ ih =>
    right
    rcases ih with e | ⟨c, hc, e, h⟩
    · exact ⟨u, hu, e.symm, T.refl⟩
    · exact ⟨c, hc, e, T.step hu h⟩

lemma ri_aux (hT : Tree p B) {c : ℕ} (hc : 1 ≤ c) {x : ℕ} :
    ∀ k u v, u + v ≤ k → T p c u → ¬ T p c v → x ∈ B u → x ∈ B v →
      x ∈ B c ∧ x ∈ B (p c) := by
  intro k
  induction k with
  | zero =>
    intro u v h tu
    have := T_ge hT tu
    omega
  | succ k ih =>
    intro u v h tu tv xu xv
    rcases lt_trichotomy u v with l | e | l
    · have q := hT u v l
      refine ih u (p v) (by omega) tu (fun z => tv (T.step (by omega) z)) xu
        (q.2 (Finset.mem_inter.2 ⟨xu, xv⟩))
    · exact absurd (e ▸ tu) tv
    · have q := hT v u l
      have xp := q.2 (Finset.mem_inter.2 ⟨xv, xu⟩)
      cases tu with
      | refl => exact ⟨xu, xp⟩
      | step _ tu' => exact ih (p u) v (by omega) tu' tv xp xv

lemma Sd.ri (hT : Tree p B) {t c : ℕ} {W : Set ℕ} (h : Sd p t c W) {u v x : ℕ}
    (hu : u ∈ W) (hv : v ∉ W) (xu : x ∈ B u) (xv : x ∈ B v) : x ∈ B t ∧ x ∈ B c := by
  rcases h with ⟨ht, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
  · exact ri_aux hT ht _ v u le_rfl (not_not.1 hv) hu xv xu
  · exact (ri_aux hT hc _ u v le_rfl hu hv xu xv).symm

lemma Sd.notMem (hT : Tree p B) {t c : ℕ} {W : Set ℕ} (h : Sd p t c W) : t ∉ W := by
  rcases h with ⟨ht, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
  · exact fun h => h T.refl
  · intro h
    have := T_ge hT h
    have := hT.lt hc
    omega

lemma toward (hT : Tree p B) (u : ℕ) (R : ℕ → Prop) (hu : R u)
    (step : ∀ t c W, Sd p t c W → u ∈ W → R c → R t) : ∀ t, R t := by
  have down : ∀ k t, u - t ≤ k → T p t u → R t := by
    intro k
    induction k with
    | zero =>
      intro t h tu
      have := T_ge hT tu
      have e : t = u := by omega
      exact e ▸ hu
    | succ k ih =>
      intro t h tu
      rcases T_child tu with e | ⟨c, hc, e, tc⟩
      · exact e ▸ hu
      · have a := T_ge hT tc
        have b := hT.lt hc
        exact step t c _ (Or.inr ⟨hc, e.symm, rfl⟩) tc (ih c (by omega) tc)
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases tu : T p t u
    · exact down _ t le_rfl tu
    · have ht : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · exact absurd (T_root hT u) tu
        · exact h
      exact step t (p t) _ (Or.inl ⟨ht, rfl, rfl⟩) tu (ih _ (hT.lt ht))

end tree

/-! ### Pinned queries -/

section query
variable {R : ℕ} {ar : Fin R → ℕ}

abbrev Z (D : Finset (Atom R ar)) (F : ℕ → Set (Atom R ar)) (P : ℕ → Prop) :
    Set (Atom R ar) := (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}

lemma ap_congr {h g : ℕ → ℕ} {b : Atom R ar} (e : ∀ x ∈ atomVars b, h x = g x) :
    applyAtom h b = applyAtom g b := by
  unfold applyAtom
  congr 1
  funext i
  exact e _ ⟨i, rfl⟩

lemma ap_vars {h : ℕ → ℕ} {b : Atom R ar} {x : ℕ} (hx : x ∈ atomVars b) :
    h x ∈ atomVars (applyAtom h b) := by
  obtain ⟨i, rfl⟩ := hx
  exact ⟨i, rfl⟩

def V (S : Finset (Atom R ar)) (x : ℕ) : Prop := ∃ b ∈ S, x ∈ atomVars b

def Real (B : ℕ → Finset ℕ) (I : Set (Atom R ar)) (S : Finset (Atom R ar)) (t : ℕ)
    (g : ℕ → ℕ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ b ∈ S, applyAtom h b ∈ I) ∧ ∀ x, V S x → 2 * g x ∈ B t → h x = g x

variable {B : ℕ → Finset ℕ}

lemma Real.mono {I J : Set (Atom R ar)} {S t g} (hs : I ⊆ J) (h : Real B I S t g) :
    Real B J S t g := by
  obtain ⟨h, a, b⟩ := h
  exact ⟨h, fun x hx => hs (a x hx), b⟩

lemma Real.conv {I : Set (Atom R ar)} {S t g h} (r : Real B I S t h)
    (e : ∀ x, V S x → 2 * g x ∈ B t → h x = g x) : Real B I S t g := by
  obtain ⟨k, a, b⟩ := r
  refine ⟨k, a, fun x hx m => ?_⟩
  have q := e x hx m
  rw [b x hx (by rw [q]; exact m), q]

lemma glue {I : Set (Atom R ar)} {S S1 S2 : Finset (Atom R ar)} {s : ℕ} {g h1 h2 : ℕ → ℕ}
    (cov : ∀ b ∈ S, b ∈ S1 ∨ b ∈ S2)
    (r1 : ∀ b ∈ S1, applyAtom h1 b ∈ I) (r2 : ∀ b ∈ S2, applyAtom h2 b ∈ I)
    (a1 : ∀ x, V S1 x → (V S2 x ∨ 2 * g x ∈ B s) → h1 x = g x)
    (a2 : ∀ x, V S2 x → (V S1 x ∨ 2 * g x ∈ B s) → h2 x = g x) : Real B I S s g := by
  classical
  refine ⟨fun x => if V S1 x then h1 x else h2 x, ?_, ?_⟩
  · intro b hb
    rcases cov b hb with m | m
    · rw [ap_congr (g := h1)]
      · exact r1 b m
      · intro x hx
        exact if_pos ⟨b, m, hx⟩
    · rw [ap_congr (g := h2)]
      · exact r2 b m
      · intro x hx
        have v2 : V S2 x := ⟨b, m, hx⟩
        by_cases v1 : V S1 x
        · rw [if_pos v1, a1 x v1 (Or.inl v2), a2 x v2 (Or.inl v1)]
        · exact if_neg v1
  · intro x hx m
    dsimp only
    by_cases v1 : V S1 x
    · rw [if_pos v1, a1 x v1 (Or.inr m)]
    · rw [if_neg v1]
      obtain ⟨b, hb, hx⟩ := hx
      rcases cov b hb with q | q
      · exact absurd ⟨b, q, hx⟩ v1
      · exact a2 x ⟨b, q, hx⟩ (Or.inr m)

def Cov (B : ℕ → Finset ℕ) (t : ℕ) (a : Atom R ar) : Prop := ∀ x ∈ atomVars a, 2 * x ∈ B t

lemma split {p : ℕ → ℕ} (hT : Tree p B) {t c : ℕ} {W : Set ℕ} (sd : Sd p t c W)
    (I : Set (Atom R ar)) (g : ℕ → ℕ) (S : Finset (Atom R ar)) {u : ℕ} (hu : u ∈ W)
    (cv : ∀ b ∈ S, ∃ v, Cov B v (applyAtom g b))
    (new : ∀ b ∈ S, applyAtom g b ∉ I → Cov B u (applyAtom g b)) :
    ∃ S1 S2 : Finset (Atom R ar), S1 ⊆ S ∧ S2 ⊆ S ∧ (∀ b ∈ S, b ∈ S1 ∨ b ∈ S2) ∧
      (∀ b ∈ S2, applyAtom g b ∈ I) ∧
      (∀ x, V S1 x → V S2 x → 2 * g x ∈ B t ∧ 2 * g x ∈ B c) ∧
      (∀ s, s ∉ W → ∀ x, V S1 x → 2 * g x ∈ B s → 2 * g x ∈ B t ∧ 2 * g x ∈ B c) := by
  classical
  let Q : Atom R ar → Prop := fun b => ∃ v ∈ W, Cov B v (applyAtom g b)
  refine ⟨S.filter Q, S.filter (fun b => ¬ Q b), Finset.filter_subset _ _,
    Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro b hb
    by_cases q : Q b
    · exact Or.inl (Finset.mem_filter.2 ⟨hb, q⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hb, q⟩)
  · intro b hb
    obtain ⟨hb, q⟩ := Finset.mem_filter.1 hb
    by_contra n
    exact q ⟨u, hu, new b hb n⟩
  · rintro x ⟨b, hb, xb⟩ ⟨d, hd, xd⟩
    obtain ⟨hb, v, hv, cb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hd, q⟩ := Finset.mem_filter.1 hd
    obtain ⟨w, cw⟩ := cv d hd
    have hw : w ∉ W := fun h => q ⟨w, h, cw⟩
    exact sd.ri hT hv hw (cb _ (ap_vars xb)) (cw _ (ap_vars xd))
  · rintro s hs x ⟨b, hb, xb⟩ m
    obtain ⟨hb, v, hv, cb⟩ := Finset.mem_filter.1 hb
    exact sd.ri hT hv hs (cb _ (ap_vars xb)) m

variable {D : Finset (Atom R ar)} {F : ℕ → Set (Atom R ar)}

lemma Z_mono {P Q : ℕ → Prop} (h : ∀ j, P j → Q j) : Z D F P ⊆ Z D F Q := by
  rintro a (m | ⟨j, hj, m⟩)
  · exact Or.inl m
  · exact Or.inr ⟨j, h j hj, m⟩

lemma Z_succ {N : ℕ → Prop} {M : ℕ} {a : Atom R ar} (h : a ∈ Z D F (fun j => N j ∧ j < M + 1))
    (n : a ∉ Z D F (fun j => N j ∧ j < M)) : N M ∧ a ∈ F M := by
  rcases h with m | ⟨j, ⟨hj, l⟩, m⟩
  · exact absurd (Or.inl m) n
  · rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · exact absurd (Or.inr ⟨j, ⟨hj, l⟩, m⟩) n
    · exact ⟨hj, m⟩

lemma Z_succ' {M : ℕ} {a : Atom R ar} (h : a ∈ Z D F (· < M + 1))
    (n : a ∉ Z D F (· < M)) : a ∈ F M := by
  rcases h with m | ⟨j, l, m⟩
  · exact absurd (Or.inl m) n
  · rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · exact absurd (Or.inr ⟨j, l, m⟩) n
    · exact m

/-- `m` completes a pinned query at bag `t`. -/
def ev (B : ℕ → Finset ℕ) (D : Finset (Atom R ar)) (F : ℕ → Set (Atom R ar))
    (Q : Set (Finset (Atom R ar))) (t m : ℕ) : Prop :=
  ∃ S ∈ Q, ∃ g, Real B (Z D F (· < m + 1)) S t g ∧ ¬ Real B (Z D F (· < m)) S t g

variable {Q : Set (Finset (Atom R ar))}

lemma first {S : Finset (Atom R ar)} (hS : S ∈ Q) {t : ℕ} {g : ℕ → ℕ} {k : ℕ}
    (r : Real B (Z D F (· < k)) S t g) :
    Real B (Z D F (· < 0)) S t g ∨
      ∃ m < k, ev B D F Q t m ∧ Real B (Z D F (· < m + 1)) S t g := by
  induction k with
  | zero => exact Or.inl r
  | succ k ih =>
    by_cases q : Real B (Z D F (· < k)) S t g
    · rcases ih q with z | ⟨m, l, e⟩
      · exact Or.inl z
      · exact Or.inr ⟨m, by omega, e⟩
    · exact Or.inr ⟨k, by omega, ⟨S, hS, g, r, q⟩, r⟩

section main
variable {p : ℕ → ℕ} {H : ℕ → ℕ} (hT : Tree p B)
  (hD : ∀ a ∈ D, ∃ t, Cov B t a) (hH : ∀ i, ∀ a ∈ F i, Cov B (H i) a)
  (hQ : ∀ S ∈ Q, ∀ S' ⊆ S, S' ∈ Q)

include hD hH in
lemma covered {P : ℕ → Prop} {a : Atom R ar} (h : a ∈ Z D F P) : ∃ t, Cov B t a := by
  rcases h with m | ⟨j, _, m⟩
  · exact hD a m
  · exact ⟨_, hH j a m⟩

include hT hD hH hQ in
lemma path {a b s m : ℕ} {W : Set ℕ} (sd : Sd p a b W) (hm : H m ∈ W) (hs : s ∉ W)
    (e : ev B D F Q s m) : ev B D F Q a m ∧ ev B D F Q b m := by
  obtain ⟨S, hS, g, ⟨h, rh, ah⟩, n⟩ := e
  obtain ⟨S1, S2, s1, s2, cv, old, sh, tr⟩ := split hT sd (Z D F (· < m)) h S hm
    (fun b hb => covered hD hH (rh b hb))
    (fun b hb z => hH m _ (Z_succ' (rh b hb) z))
  have key : ∀ q, (∀ x, 2 * h x ∈ B a ∧ 2 * h x ∈ B b → 2 * h x ∈ B q) →
      ev B D F Q q m := by
    intro q hq
    refine ⟨S1, hQ S hS S1 s1, h, ⟨h, fun b hb => rh b (s1 hb), fun _ _ _ => rfl⟩, ?_⟩
    rintro ⟨h1, r1, a1⟩
    apply n
    refine Real.conv (h := h) (glue cv r1 old ?_ (fun _ _ _ => rfl)) ah
    rintro x v1 (v2 | w)
    · exact a1 x v1 (hq x (sh x v1 v2))
    · exact a1 x v1 (hq x (tr s hs x v1 w))
  exact ⟨key a fun _ h => h.1, key b fun _ h => h.2⟩

variable {In : ℕ → ℕ → Prop} (inH : ∀ m, In (H m) m) (inE : ∀ t m, ev B D F Q t m → In t m)
  (inS : ∀ t c W, Sd p t c W → ∃ s, (∀ m, ev B D F Q t m → In s m) ∧
    ∀ m, ev B D F Q c m → In s m)
  {N : ℕ → Prop} (dN : ∀ s i j, i ≤ j → In s i → In s j → N j → N i)

def Ok (J N : ℕ → Prop) (k : ℕ) : Prop := k = 0 ∨ ∃ m, k = m + 1 ∧ N m ∧ J m

include dN in
lemma fin {s t : ℕ} (hs : ∀ m, ev B D F Q t m → In s m) {S : Finset (Atom R ar)} (hS : S ∈ Q)
    {g : ℕ → ℕ} {k1 k2 : ℕ} (o1 : Ok (In s) N k1) (o2 : Ok (In s) N k2)
    (r : Real B (Z D F (· < max k1 k2)) S t g) :
    ∃ k, Ok (ev B D F Q t) N k ∧ Real B (Z D F (· < k)) S t g := by
  have o : Ok (In s) N (max k1 k2) := by
    rcases max_choice k1 k2 with h | h <;> rw [h] <;> assumption
  rcases first hS r with z | ⟨m, l, e, r'⟩
  · exact ⟨0, Or.inl rfl, z⟩
  · refine ⟨m + 1, Or.inr ⟨m, rfl, ?_, e⟩, r'⟩
    rcases o with o | ⟨j, o, nj, ij⟩
    · omega
    · exact dN s m j (by omega) (hs m e) ij nj

include hT hD hH hQ inH inE inS dN in
lemma upper : ∀ M, ∀ S ∈ Q, ∀ g t, (∀ b ∈ S, applyAtom g b ∈ Z D F (fun j => N j ∧ j < M)) →
    ∃ k, Ok (ev B D F Q t) N k ∧ Real B (Z D F (· < k)) S t g := by
  intro M
  induction M with
  | zero =>
    intro S _ g t h
    refine ⟨0, Or.inl rfl, g, fun b hb => ?_, fun _ _ _ => rfl⟩
    exact Z_mono (fun j hj => hj.2) (h b hb)
  | succ M ih =>
    intro S hS g t h
    by_cases nM : N M
    swap
    · apply ih S hS g t
      intro b hb
      by_contra z
      exact nM (Z_succ (h b hb) z).1
    revert S
    refine toward hT (H M) (fun t => ∀ S ∈ Q,
      (∀ b ∈ S, applyAtom g b ∈ Z D F (fun j => N j ∧ j < M + 1)) →
      ∃ k, Ok (ev B D F Q t) N k ∧ Real B (Z D F (· < k)) S t g) ?_ ?_ t
    · intro S hS h
      classical
      let S1 := S.filter (fun b => applyAtom g b ∉ Z D F (fun j => N j ∧ j < M))
      let S2 := S.filter (fun b => applyAtom g b ∈ Z D F (fun j => N j ∧ j < M))
      have c1 : ∀ x, V S1 x → 2 * g x ∈ B (H M) := by
        rintro x ⟨b, hb, hx⟩
        obtain ⟨hb, z⟩ := Finset.mem_filter.1 hb
        exact hH M _ (Z_succ (h b hb) z).2 _ (ap_vars hx)
      obtain ⟨k, ok, h2, r2, a2⟩ := ih S2 (hQ S hS S2 (Finset.filter_subset _ _)) g (H M)
        (fun b hb => (Finset.mem_filter.1 hb).2)
      refine fin dN (s := H M) (inE _) hS (k1 := M + 1) (k2 := k)
        (Or.inr ⟨M, rfl, nM, inH M⟩) (ok.imp id fun ⟨m, a, b, c⟩ => ⟨m, a, b, inE _ _ c⟩) ?_
      refine glue (S1 := S1) (S2 := S2) (h1 := g) (h2 := h2) ?_ ?_ ?_ (fun _ _ _ => rfl) ?_
      · intro b hb
        by_cases z : applyAtom g b ∈ Z D F (fun j => N j ∧ j < M)
        · exact Or.inr (Finset.mem_filter.2 ⟨hb, z⟩)
        · exact Or.inl (Finset.mem_filter.2 ⟨hb, z⟩)
      · intro b hb
        exact Z_mono (fun j hj => lt_of_lt_of_le hj.2 (le_max_left _ _))
          (h b (Finset.mem_filter.1 hb).1)
      · intro b hb
        exact Z_mono (fun j hj => lt_of_lt_of_le hj (le_max_right _ _)) (r2 b hb)
      · rintro x v2 (v1 | w)
        · exact a2 x v2 (c1 x v1)
        · exact a2 x v2 w
    · intro t c W sd hu Rc S hS h
      obtain ⟨S1, S2, s1, s2, cv, old, sh, tr⟩ := split hT sd
        (Z D F (fun j => N j ∧ j < M)) g S hu
        (fun b hb => covered hD hH (h b hb))
        (fun b hb z => hH M _ (Z_succ (h b hb) z).2)
      obtain ⟨s, st, sc⟩ := inS t c W sd
      obtain ⟨k1, o1, h1, r1, a1⟩ := Rc S1 (hQ S hS S1 s1) (fun b hb => h b (s1 hb))
      obtain ⟨k2, o2, h2, r2, a2⟩ := ih S2 (hQ S hS S2 s2) g t old
      refine fin dN (s := s) st hS (k1 := k1) (k2 := k2)
        (o1.imp id fun ⟨m, a, b, c⟩ => ⟨m, a, b, sc _ c⟩)
        (o2.imp id fun ⟨m, a, b, c⟩ => ⟨m, a, b, st _ c⟩) ?_
      refine glue (S1 := S1) (S2 := S2) (h1 := h1) (h2 := h2) cv ?_ ?_ ?_ ?_
      · intro b hb
        exact Z_mono (fun j hj => lt_of_lt_of_le hj (le_max_left _ _)) (r1 b hb)
      · intro b hb
        exact Z_mono (fun j hj => lt_of_lt_of_le hj (le_max_right _ _)) (r2 b hb)
      · rintro x v1 (v2 | w)
        · exact a1 x v1 (sh x v1 v2).2
        · exact a1 x v1 (tr t (sd.notMem hT) x v1 w).2
      · rintro x v2 (v1 | w)
        · exact a2 x v2 (sh x v1 v2).1
        · exact a2 x v2 w

include hT hD hH hQ inH inE dN in
lemma lower : ∀ m, N m → ∀ t, ∀ S ∈ Q, ∀ g, ev B D F Q t m →
    Real B (Z D F (· < m + 1)) S t g → Real B (Z D F N) S t g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro nm
  have old : ∀ t, In t m → ∀ S ∈ Q, ∀ g, Real B (Z D F (· < m)) S t g →
      Real B (Z D F N) S t g := by
    intro t it S hS g r
    rcases first hS r with z | ⟨k, l, e, r'⟩
    · exact z.mono (Z_mono fun j hj => absurd hj (Nat.not_lt_zero j))
    · exact ih k l (dN t k m l.le (inE _ _ e) it nm) t S hS g e r'
  refine toward hT (H m) _ ?_ ?_
  · rintro S hS g - ⟨h, rh, ah⟩
    classical
    let S1 := S.filter (fun b => applyAtom h b ∉ Z D F (· < m))
    let S2 := S.filter (fun b => applyAtom h b ∈ Z D F (· < m))
    have c1 : ∀ x, V S1 x → 2 * h x ∈ B (H m) := by
      rintro x ⟨b, hb, hx⟩
      obtain ⟨hb, z⟩ := Finset.mem_filter.1 hb
      exact hH m _ (Z_succ' (rh b hb) z) _ (ap_vars hx)
    obtain ⟨h2, r2, a2⟩ := old (H m) (inH m) S2 (hQ S hS S2 (Finset.filter_subset _ _)) h
      ⟨h, fun b hb => (Finset.mem_filter.1 hb).2, fun _ _ _ => rfl⟩
    refine Real.conv (h := h) ?_ ah
    refine glue (S1 := S1) (S2 := S2) (h1 := h) (h2 := h2) ?_ ?_ r2 (fun _ _ _ => rfl) ?_
    · intro b hb
      by_cases z : applyAtom h b ∈ Z D F (· < m)
      · exact Or.inr (Finset.mem_filter.2 ⟨hb, z⟩)
      · exact Or.inl (Finset.mem_filter.2 ⟨hb, z⟩)
    · intro b hb
      obtain ⟨hb, z⟩ := Finset.mem_filter.1 hb
      exact Or.inr ⟨m, nm, Z_succ' (rh b hb) z⟩
    · rintro x v2 (v1 | w)
      · exact a2 x v2 (c1 x v1)
      · exact a2 x v2 w
  · rintro t c W sd hu Rc S hS g e ⟨h, rh, ah⟩
    obtain ⟨S1, S2, s1, s2, cv, ol, sh, tr⟩ := split hT sd (Z D F (· < m)) h S hu
      (fun b hb => covered hD hH (rh b hb))
      (fun b hb z => hH m _ (Z_succ' (rh b hb) z))
    have ec := (path hT hD hH hQ sd hu (sd.notMem hT) e).2
    obtain ⟨h1, r1, a1⟩ := Rc S1 (hQ S hS S1 s1) h ec
      ⟨h, fun b hb => rh b (s1 hb), fun _ _ _ => rfl⟩
    obtain ⟨h2, r2, a2⟩ := old t (inE _ _ e) S2 (hQ S hS S2 s2) h ⟨h, ol, fun _ _ _ => rfl⟩
    refine Real.conv (h := h) ?_ ah
    refine glue (S1 := S1) (S2 := S2) (h1 := h1) (h2 := h2) cv r1 r2 ?_ ?_
    · rintro x v1 (v2 | w)
      · exact a1 x v1 (sh x v1 v2).2
      · exact a1 x v1 (tr t (sd.notMem hT) x v1 w).2
    · rintro x v2 (v1 | w)
      · exact a2 x v2 (sh x v1 v2).1
      · exact a2 x v2 w

end main

/-! ### Counting -/

lemma pick {α : Type*} (X : Finset α) (W : α → ℕ → Prop)
    (uq : ∀ a m m', W a m → W a m' → m = m') :
    ∃ Y : Finset ℕ, Y.card ≤ X.card ∧ ∀ a ∈ X, ∀ m, W a m → m ∈ Y := by
  classical
  refine ⟨X.image fun a => if h : ∃ m, W a m then h.choose else 0, Finset.card_image_le, ?_⟩
  intro a ha m hm
  refine Finset.mem_image.2 ⟨a, ha, ?_⟩
  have h : ∃ m, W a m := ⟨m, hm⟩
  rw [dif_pos h]
  exact uq a _ _ h.choose_spec hm

lemma vars_card (L : List (Atom R ar)) : ∃ X : Finset ℕ, (∀ b ∈ L, ∀ x ∈ atomVars b, x ∈ X) ∧
    L.length + X.card ≤ (L.map fun a => 1 + ar a.rel).sum := by
  classical
  induction L with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨X, hX, c⟩ := ih
    refine ⟨Finset.univ.image a.args ∪ X, ?_, ?_⟩
    · intro b hb x hx
      rcases List.mem_cons.1 hb with rfl | hb
      · obtain ⟨i, rfl⟩ := hx
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (hX b hb x hx)
    · have h1 := Finset.card_union_le (Finset.univ.image a.args) X
      have h2 : (Finset.univ.image a.args).card ≤ ar a.rel := by
        simpa using (Finset.card_image_le (s := Finset.univ) (f := a.args))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

lemma count_one [DecidableEq (Atom R ar)] (L : List (Atom R ar)) (t n : ℕ)
    (hB : (B t).card ≤ 2 * n + 1) (hL : (L.map fun a => 1 + ar a.rel).sum ≤ n) :
    ∃ Y : Finset ℕ, Y.card ≤ (4 * (n + 1)) ^ n ∧
      ∀ m, ev B D F {S | S ⊆ L.toFinset} t m → m ∈ Y := by
  classical
  obtain ⟨X, hX, cX⟩ := vars_card L
  let pin : (ℕ → ℕ) → X → Option (B t) := fun g x =>
    if h : 2 * g x ∈ B t then some ⟨_, h⟩ else none
  have pin_eq : ∀ g g', pin g = pin g' → ∀ x ∈ X, 2 * g' x ∈ B t → g x = g' x := by
    intro g g' e x hx m
    have q := congrFun e ⟨x, hx⟩
    simp only [pin, dif_pos m] at q
    split_ifs at q with h
    have := congrArg Subtype.val (Option.some.inj q)
    simp only at this
    omega
  let W : Finset (Atom R ar) × (X → Option (B t)) → ℕ → Prop := fun a m =>
    a.1 ⊆ L.toFinset ∧ ∃ g, pin g = a.2 ∧
      Real B (Z D F (· < m + 1)) a.1 t g ∧ ¬ Real B (Z D F (· < m)) a.1 t g
  have le : ∀ a m m', W a m → W a m' → m' ≤ m := by
    rintro ⟨S, σ⟩ m m' ⟨hS, g, e, r, _⟩ ⟨_, g', e', _, n'⟩
    by_contra l
    apply n'
    refine Real.conv (h := g) (r.mono (Z_mono fun j hj => by omega)) ?_
    rintro x ⟨b, hb, hx⟩ q
    exact pin_eq g g' (e.trans e'.symm) x (hX b (List.mem_toFinset.1 (hS hb)) x hx) q
  obtain ⟨Y, cY, hY⟩ := pick (L.toFinset.powerset ×ˢ (Finset.univ : Finset (X → Option (B t)))) W
    (fun a m m' h h' => le_antisymm (le a m' m h' h) (le a m m' h h'))
  refine ⟨Y, cY.trans ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fun,
      Fintype.card_option, Fintype.card_coe, Fintype.card_coe]
    have a1 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    calc 2 ^ L.toFinset.card * ((B t).card + 1) ^ X.card
        ≤ (4 * (n + 1)) ^ L.toFinset.card * (4 * (n + 1)) ^ X.card :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = (4 * (n + 1)) ^ (L.toFinset.card + X.card) := (pow_add _ _ _).symm
      _ ≤ (4 * (n + 1)) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  · rintro m ⟨S, hS, g, r, nr⟩
    exact hY (S, pin g) (Finset.mem_product.2 ⟨Finset.mem_powerset.2 hS, Finset.mem_univ _⟩) m
      ⟨hS, g, rfl, r, nr⟩

/-- `m` introduces a value of bag `t`. -/
def oc (B : ℕ → Finset ℕ) (D : Finset (Atom R ar)) (F : ℕ → Set (Atom R ar))
    (t m : ℕ) : Prop :=
  ∃ v, 2 * v ∈ B t ∧ (∃ a ∈ F m, v ∈ atomVars a) ∧ ∀ a ∈ Z D F (· < m), v ∉ atomVars a

lemma count_oc (t : ℕ) : ∃ Y : Finset ℕ, Y.card ≤ (B t).card ∧ ∀ m, oc B D F t m → m ∈ Y := by
  have le : ∀ v m m', ((∃ a ∈ F m, v ∈ atomVars a) ∧ ∀ a ∈ Z D F (· < m), v ∉ atomVars a) →
      ((∃ a ∈ F m', v ∈ atomVars a) ∧ ∀ a ∈ Z D F (· < m'), v ∉ atomVars a) → m' ≤ m := by
    rintro v m m' ⟨⟨a, ha, va⟩, _⟩ ⟨_, n⟩
    by_contra l
    exact n a (Or.inr ⟨m, by omega, ha⟩) va
  obtain ⟨Y, c, h⟩ := pick (B t) (fun y m => (∃ a ∈ F m, y / 2 ∈ atomVars a) ∧
    ∀ a ∈ Z D F (· < m), y / 2 ∉ atomVars a)
    (fun a m m' h h' => le_antisymm (le _ m' m h' h) (le _ m m' h h'))
  refine ⟨Y, c, ?_⟩
  rintro m ⟨v, hv, q⟩
  refine h (2 * v) hv m ?_
  have : 2 * v / 2 = v := by omega
  rw [this]
  exact q

end query

lemma len_le {α : Type*} (l : List α) (c : α → ℕ) (h : ∀ a, 1 ≤ c a) :
    l.length ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

open scoped Classical in
def Qs (rs : RuleSet) : Set (Finset (Atom rs.numRels rs.arity)) :=
  {S | ∃ r ∈ rs.rules, S ⊆ r.body.toFinset ∨ S ⊆ r.head.toFinset}

lemma count_all (rs : RuleSet) (n : ℕ) (hn : (rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum).sum ≤ n)
    (B : ℕ → Finset ℕ) (hB : ∀ t, (B t).card ≤ 2 * n + 1)
    (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity)) (t : ℕ) :
    ∃ Y : Finset ℕ, Y.card ≤ 9 * (n + 1) * (4 * (n + 1)) ^ n ∧
      ∀ m, m ∈ Y ↔ (ev B D F (Qs rs) t m ∨ oc B D F t m) := by
  classical
  have each : ∀ r ∈ rs.rules, ∃ Y : Finset ℕ, Y.card ≤ 2 * (4 * (n + 1)) ^ n ∧
      ∀ m, (ev B D F {S | S ⊆ r.body.toFinset} t m ∨ ev B D F {S | S ⊆ r.head.toFinset} t m) →
        m ∈ Y := by
    intro r hr
    have c := (List.single_le_sum (l := rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum) (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem hr)).trans hn
    obtain ⟨Y1, c1, h1⟩ := count_one (B := B) (D := D) (F := F) r.body t n (hB t) (by omega)
    obtain ⟨Y2, c2, h2⟩ := count_one (B := B) (D := D) (F := F) r.head t n (hB t) (by omega)
    refine ⟨Y1 ∪ Y2, (Finset.card_union_le _ _).trans (by omega), ?_⟩
    rintro m (h | h)
    · exact Finset.mem_union_left _ (h1 m h)
    · exact Finset.mem_union_right _ (h2 m h)
  choose! Y cY hY using each
  obtain ⟨O, cO, hO⟩ := count_oc (B := B) (D := D) (F := F) t
  refine ⟨((rs.rules.toFinset.biUnion Y) ∪ O).filter
    (fun m => ev B D F (Qs rs) t m ∨ oc B D F t m), ?_, ?_⟩
  · refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
    have a := Finset.card_biUnion_le_card_mul rs.rules.toFinset Y (2 * (4 * (n + 1)) ^ n)
      (fun r hr => cY r (List.mem_toFinset.1 hr))
    have b : rs.rules.toFinset.card ≤ n :=
      (List.toFinset_card_le _).trans ((len_le _ _ (fun r => by omega)).trans hn)
    have d := Nat.mul_le_mul_right (2 * (4 * (n + 1)) ^ n) b
    have e := hB t
    have f : 1 ≤ (4 * (n + 1)) ^ n := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.zero_le n, Nat.mul_le_mul_left (2 * n + 1) f]
  · intro m
    rw [Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨S, ⟨r, hr, hS⟩, h⟩ | h
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨r, List.mem_toFinset.2 hr, ?_⟩)
      exact hY r hr m (hS.imp (fun q => ⟨S, q, h⟩) (fun q => ⟨S, q, h⟩))
    · exact Finset.mem_union_right _ (hO m h)

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H2

open OMA.S_restricted_chase_termination_guarded_multihead
open OMA.P_restricted_chase_termination_guarded_multihead_R1_H2 in
theorem OMA.solution : OMA.R_restricted_chase_termination_guarded_multihead_R1.H2 := by
  classical
  intro rs _ n hn D F bags fires A hb hf
  obtain ⟨B, p, hB, hT, hD, hF, _⟩ := hb
  replace hT : Tree p B := hT
  choose H hH1 hH2 using hF
  choose X cX hX using count_all rs n hn B hB D F
  have hQ : ∀ S ∈ Qs rs, ∀ S' ⊆ S, S' ∈ Qs rs := by
    rintro S ⟨r, hr, h⟩ S' hs
    exact ⟨r, hr, h.imp hs.trans hs.trans⟩
  let od : ℕ → ℕ := fun m => 2 * m + 1
  let C : ℕ → Finset ℕ := fun t =>
    B t ∪ ((X t).image od ∪ if t = 0 then ∅ else (X (p t)).image od)
  have mod : ∀ (Y : Finset ℕ) m, 2 * m + 1 ∈ Y.image od ↔ m ∈ Y := by
    intro Y m
    simp only [Finset.mem_image, od]
    constructor
    · rintro ⟨k, hk, e⟩
      have : k = m := by omega
      exact this ▸ hk
    · exact fun h => ⟨m, h, rfl⟩
  have mev : ∀ (Y : Finset ℕ) m, 2 * m ∉ Y.image od := by
    intro Y m h
    obtain ⟨k, _, e⟩ := Finset.mem_image.1 h
    simp only [od] at e
    omega
  have Co : ∀ t m, 2 * m + 1 ∈ C t ↔ (2 * m + 1 ∈ B t ∨ m ∈ X t ∨ (1 ≤ t ∧ m ∈ X (p t))) := by
    intro t m
    simp only [C, Finset.mem_union, mod]
    by_cases h : t = 0
    · simp [h]
    · rw [if_neg h, mod]
      have : 1 ≤ t := by omega
      simp [this]
  have Ce : ∀ t m, 2 * m ∈ C t ↔ 2 * m ∈ B t := by
    intro t m
    simp only [C, Finset.mem_union]
    constructor
    · rintro (h | h | h)
      · exact h
      · exact absurd h (mev _ _)
      · split_ifs at h
        · simp at h
        · exact absurd h (mev _ _)
    · exact Or.inl
  have BC : ∀ t x, x ∈ B t → x ∈ C t := fun t x h => Finset.mem_union_left _ h
  -- connectedness of the enlarged bags
  have pathX : ∀ a b s m W, Sd p a b W → H m ∈ W → s ∉ W →
      (2 * m + 1 ∈ B s ∨ m ∈ X s) → (2 * m + 1 ∈ B a ∨ m ∈ X a) ∧ (2 * m + 1 ∈ B b ∨ m ∈ X b) := by
    intro a b s m W sd hm hs h
    rcases h with h | h
    · exact (sd.ri hT hm hs (hH1 m) h).imp Or.inl Or.inl
    · rcases (hX s m).1 h with h | ⟨v, hv, ⟨q, qF, vq⟩, nw⟩
      · exact (path hT hD hH2 hQ sd hm hs h).imp
          (fun h => Or.inr ((hX _ _).2 (Or.inl h))) (fun h => Or.inr ((hX _ _).2 (Or.inl h)))
      · exact (sd.ri hT hm hs (hH2 m q qF v vq) hv).imp
          (fun h => Or.inr ((hX _ _).2 (Or.inr ⟨v, h, ⟨q, qF, vq⟩, nw⟩)))
          (fun h => Or.inr ((hX _ _).2 (Or.inr ⟨v, h, ⟨q, qF, vq⟩, nw⟩)))
  have conn0 : ∀ i j m, i < j → (2 * m + 1 ∈ B i ∨ m ∈ X i) → (2 * m + 1 ∈ B j ∨ m ∈ X j) →
      (2 * m + 1 ∈ B (p j) ∨ m ∈ X (p j)) := by
    intro i j m l hi hj
    by_cases t : T p j (H m)
    · refine (pathX (p j) j i m {v | T p j v} (Or.inr ⟨by omega, rfl, rfl⟩) t ?_ hi).1
      intro z
      have := T_ge hT z
      omega
    · exact (pathX j (p j) j m {v | ¬ T p j v} (Or.inl ⟨by omega, rfl, rfl⟩) t
        (fun z => z T.refl) hj).2
  have hC : ∀ i j, i < j → p j < j ∧ C i ∩ C j ⊆ C (p j) := by
    intro i j l
    refine ⟨(hT i j l).1, fun x hx => ?_⟩
    obtain ⟨xi, xj⟩ := Finset.mem_inter.1 hx
    rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
    · rw [Ce] at *
      exact (hT i j l).2 (Finset.mem_inter.2 ⟨xi, xj⟩)
    · rw [Co] at xi xj ⊢
      have fin' : (2 * m + 1 ∈ B (p j) ∨ m ∈ X (p j)) →
          (2 * m + 1 ∈ B (p j) ∨ m ∈ X (p j) ∨ (1 ≤ p j ∧ m ∈ X (p (p j)))) :=
        fun h => h.imp id Or.inl
      apply fin'
      rcases xj with h | h | h
      rotate_left 2
      · exact Or.inr h.2
      all_goals
        rcases xi with h' | h' | ⟨h1, h'⟩
        · exact conn0 i j m l (by tauto) (by tauto)
        · exact conn0 i j m l (by tauto) (by tauto)
        · exact conn0 (p i) j m ((hT.lt h1).trans l) (by tauto) (by tauto)
  let E : ℕ → ℕ → Prop := fun i j => i < j ∧ ∃ t, 2 * i + 1 ∈ C t ∧ 2 * j + 1 ∈ C t
  let In : ℕ → ℕ → Prop := fun t m => 2 * m + 1 ∈ C t
  have inH : ∀ m, In (H m) m := fun m => BC _ _ (hH1 m)
  have inE : ∀ t m, ev B D F (Qs rs) t m → In t m := fun t m h =>
    (Co t m).2 (Or.inr (Or.inl ((hX t m).2 (Or.inl h))))
  have inS : ∀ t c W, Sd p t c W → ∃ s, (∀ m, ev B D F (Qs rs) t m → In s m) ∧
      ∀ m, ev B D F (Qs rs) c m → In s m := by
    rintro t c W (⟨h, rfl, -⟩ | ⟨h, rfl, -⟩)
    · exact ⟨t, inE t, fun m q => (Co t m).2 (Or.inr (Or.inr ⟨h, (hX _ m).2 (Or.inl q)⟩))⟩
    · exact ⟨c, fun m q => (Co c m).2 (Or.inr (Or.inr ⟨h, (hX _ m).2 (Or.inl q)⟩)), inE c⟩
  refine ⟨E, fun i j h => h.1, ⟨C, p, ?_, hC, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    have c1 := hB t
    have c2 : ((X t).image od).card ≤ _ := Finset.card_image_le.trans (cX t)
    have c3 : (if t = 0 then ∅ else (X (p t)).image od).card ≤
        9 * (n + 1) * (4 * (n + 1)) ^ n := by
      split_ifs
      · simp
      · exact Finset.card_image_le.trans (cX (p t))
    have c4 := Finset.card_union_le (B t)
      ((X t).image od ∪ if t = 0 then ∅ else (X (p t)).image od)
    have c5 := Finset.card_union_le ((X t).image od) (if t = 0 then ∅ else (X (p t)).image od)
    have c6 : 18 * (n + 1) * (4 * (n + 1)) ^ n = 9 * (n + 1) * (4 * (n + 1)) ^ n +
        9 * (n + 1) * (4 * (n + 1)) ^ n := by ring
    change (B t ∪ ((X t).image od ∪ if t = 0 then ∅ else (X (p t)).image od)).card ≤ _
    omega
  · intro a ha
    obtain ⟨t, h⟩ := hD a ha
    exact ⟨t, fun x hx => BC _ _ (h x hx)⟩
  · intro i
    exact ⟨H i, inH i, fun a ha x hx => BC _ _ (hH2 i a ha x hx)⟩
  · exact fun i j h => h.2
  intro i
  obtain ⟨r, hr, h, body, act, Fi, inj, fresh⟩ := hf i
  have hbQ : r.body.toFinset ∈ Qs rs := ⟨r, hr, Or.inl (Finset.Subset.refl _)⟩
  have hhQ : r.head.toFinset ∈ Qs rs := ⟨r, hr, Or.inr (Finset.Subset.refl _)⟩
  have hv : ∀ b ∈ r.head, ∀ x ∈ atomVars b, 2 * h x ∈ B (H i) := by
    intro b hb x hx
    exact hH2 i (applyAtom h b) (by rw [Fi]; exact ⟨b, hb, rfl⟩) _ (ap_vars hx)
  -- the body, rebuilt from predecessors
  have low : Real B (Z D F (fun j => Relation.TransGen E j i)) r.body.toFinset (H i) h := by
    have r0 : Real B (Z D F (· < i)) r.body.toFinset (H i) h :=
      ⟨h, fun b hb => body b (List.mem_toFinset.1 hb), fun _ _ _ => rfl⟩
    rcases first hbQ r0 with z | ⟨m, l, e, r'⟩
    · exact z.mono (Z_mono fun j hj => absurd hj (Nat.not_lt_zero j))
    · refine lower (N := fun j => Relation.TransGen E j i) hT hD hH2 hQ inH inE ?_ m
        (Relation.TransGen.single (show E m i from ⟨l, H i, inE _ _ e, inH i⟩)) (H i) _ hbQ h e r'
      intro s a b l ia ib tb
      rcases Nat.lt_or_eq_of_le l with l | rfl
      · exact Relation.TransGen.head ⟨l, s, ia, ib⟩ tb
      · exact tb
  obtain ⟨h1, r1, a1⟩ := low
  let k : ℕ → ℕ := fun x => if x ∈ bodyVars r then h1 x else h x
  have kb : ∀ x ∈ bodyVars r, k x = h1 x := fun x hx => if_pos hx
  have kn : ∀ x, x ∉ bodyVars r → k x = h x := fun x hx => if_neg hx
  have kh : ∀ b ∈ r.head, ∀ x ∈ atomVars b, k x = h x := by
    intro b hb x hx
    by_cases q : x ∈ bodyVars r
    · rw [kb x q]
      obtain ⟨a, ha, xa⟩ := q
      exact a1 x ⟨a, List.mem_toFinset.2 ha, xa⟩ (hv b hb x hx)
    · exact kn x q
  refine ⟨r, hr, k, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [ap_congr (g := h1) (fun x hx => kb x ⟨a, ha, hx⟩)]
    exact r1 a (List.mem_toFinset.2 ha)
  · rintro ⟨g, gb, gh⟩
    have dN : ∀ s a b, a ≤ b → In s a → In s b → ¬ Relation.ReflTransGen E i b →
        ¬ Relation.ReflTransGen E i a := by
      intro s a b l ia ib nb na
      rcases Nat.lt_or_eq_of_le l with l | rfl
      · exact nb (na.tail ⟨l, s, ia, ib⟩)
      · exact nb na
    -- a finite head uses finitely many producers
    have bd : ∃ M, ∀ b ∈ r.head.toFinset, applyAtom g b ∈
        Z D F (fun j => ¬ Relation.ReflTransGen E i j ∧ j < M) := by
      have one : ∀ b ∈ r.head.toFinset, ∃ M, applyAtom g b ∈
          Z D F (fun j => ¬ Relation.ReflTransGen E i j ∧ j < M) := by
        intro b hb
        rcases gh b (List.mem_toFinset.1 hb) with m | ⟨j, hj, m⟩
        · exact ⟨0, Or.inl m⟩
        · exact ⟨j + 1, Or.inr ⟨j, ⟨hj, Nat.lt_succ_self j⟩, m⟩⟩
      choose! M hM using one
      exact ⟨r.head.toFinset.sup M, fun b hb => Z_mono
        (fun j hj => ⟨hj.1, lt_of_lt_of_le hj.2 (Finset.le_sup (f := M) hb)⟩) (hM b hb)⟩
    obtain ⟨M, hM⟩ := bd
    obtain ⟨q, ok, rq⟩ := upper hT hD hH2 hQ inH inE inS dN M _ hhQ g (H i) hM
    have qi : q ≤ i := by
      rcases ok with ok | ⟨m, rfl, nm, em⟩
      · omega
      · by_contra l
        apply nm
        rcases Nat.lt_or_eq_of_le (show i ≤ m by omega) with l' | rfl
        · exact Relation.ReflTransGen.single (show E i m from ⟨l', H i, inH i, inE _ _ em⟩)
        · exact Relation.ReflTransGen.refl
    obtain ⟨h2, r2, a2⟩ := rq
    apply act
    refine ⟨fun x => if V r.head.toFinset x then h2 x else h x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split_ifs with vx
      · obtain ⟨b, hb, xb⟩ := id vx
        have hb' := List.mem_toFinset.1 hb
        have e : g x = h x := (gb x hx).trans (kh b hb' x xb)
        rw [a2 x vx (by rw [e]; exact hv b hb' x xb), e]
      · rfl
    · intro b hb
      have hb' := List.mem_toFinset.2 hb
      rw [ap_congr (g := h2) (fun x hx => if_pos ⟨b, hb', hx⟩)]
      exact Z_mono (fun j hj => lt_of_lt_of_le hj qi) (r2 b hb')
  · rw [Fi]
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, ap_congr (kh b hb)⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, (ap_congr (kh b hb)).symm⟩
  · intro x hx y hy e
    rw [kn x hx, kn y hy] at e
    exact inj hx hy e
  · intro b hb x hx nx a ha va
    rw [kn x nx] at va
    rcases ha with ha | ⟨j, nj, ha⟩
    · exact fresh b hb x hx nx a (Or.inl ha) va
    · rcases Nat.lt_or_ge j i with l | l
      · exact fresh b hb x hx nx a (Or.inr ⟨j, l, ha⟩) va
      · apply nj
        rcases Nat.lt_or_eq_of_le l with l | rfl
        · refine Relation.ReflTransGen.single (show E i j from ⟨l, H j, ?_, inH j⟩)
          refine (Co _ _).2 (Or.inr (Or.inl ((hX _ _).2 (Or.inr ⟨h x, hH2 j a ha _ va, ?_, ?_⟩))))
          · exact ⟨applyAtom h b, by rw [Fi]; exact ⟨b, hb, rfl⟩, ap_vars hx⟩
          · exact fun a ha => fresh b hb x hx nx a ha
        · exact Relation.ReflTransGen.refl
