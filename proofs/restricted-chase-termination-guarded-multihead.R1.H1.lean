import OMAReductions.R_restricted_chase_termination_guarded_multihead_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Idea. Colour every chase event by the guard image of its root event. Some colour S occurs
-- infinitely often. Take a time T after which no new atom over S appears. The seed is the part
-- of the instance at time T that is over S or was made by events of colour S. The later events
-- of colour S can be replayed. Fairness is restored by firing any other trigger only when its
-- projection to the original chase is already satisfied there.

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H1

open OMA.S_restricted_chase_termination_guarded_multihead

section basics
variable {nR : ℕ} {ar : Fin nR → ℕ}

theorem applyAtom_comp (f g : ℕ → ℕ) (a : Atom nR ar) :
    applyAtom f (applyAtom g a) = applyAtom (fun x => f (g x)) a := rfl

theorem applyAtom_congr {f g : ℕ → ℕ} {a : Atom nR ar}
    (h : ∀ x ∈ atomVars a, f x = g x) : applyAtom f a = applyAtom g a := by
  unfold applyAtom
  congr 1
  funext i
  exact h _ ⟨i, rfl⟩

theorem mem_vars_apply {f : ℕ → ℕ} {a : Atom nR ar} {x : ℕ} :
    x ∈ atomVars (applyAtom f a) ↔ ∃ y ∈ atomVars a, f y = x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨a.args i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨y, ⟨i, hi⟩, hy⟩
    refine ⟨i, ?_⟩
    show f (a.args i) = x
    rw [hi, hy]

theorem foldr_max_le (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.1 hx with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem le_headMax {r : TGD nR ar} {b : Atom nR ar} (hb : b ∈ r.head) {y : ℕ}
    (hy : y ∈ atomVars b) : y ≤ headMaxVar r := by
  obtain ⟨i, rfl⟩ := hy
  refine le_trans (Finset.le_sup (f := b.args) (Finset.mem_univ i)) ?_
  exact foldr_max_le _ _ (List.mem_map.2 ⟨b, hb, rfl⟩)

theorem lt_freshBound {D : Finset (Atom nR ar)} {a : Atom nR ar} (ha : a ∈ D) {x : ℕ}
    (hx : x ∈ atomVars a) : x < freshBound D := by
  obtain ⟨i, rfl⟩ := hx
  have h1 : a.args i ≤ Finset.univ.sup a.args := Finset.le_sup (f := a.args) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup a.args) + 1 ≤ freshBound D :=
    Finset.le_sup (f := fun a : Atom nR ar => (Finset.univ.sup a.args) + 1) ha
  omega

theorem fe_body {r : TGD nR ar} {h : ℕ → ℕ} {n x : ℕ} (hx : x ∈ bodyVars r) :
    freshExt r h n x = h x := by
  unfold freshExt
  exact if_pos hx

theorem fe_not {r : TGD nR ar} {h : ℕ → ℕ} {n x : ℕ} (hx : x ∉ bodyVars r) :
    freshExt r h n x = n + x := by
  unfold freshExt
  exact if_neg hx

theorem sat_mono {I J : Set (Atom nR ar)} (hIJ : I ⊆ J) {r : TGD nR ar} {h : ℕ → ℕ}
    (hs : TriggerSatisfied I r h) : TriggerSatisfied J r h := by
  obtain ⟨g, h1, h2⟩ := hs
  exact ⟨g, h1, fun b hb => hIJ (h2 b hb)⟩

theorem sat_congr {I : Set (Atom nR ar)} {r : TGD nR ar} {h g : ℕ → ℕ}
    (hg : ∀ x ∈ bodyVars r, h x = g x)
    (hs : TriggerSatisfied I r h) : TriggerSatisfied I r g := by
  obtain ⟨f, h1, h2⟩ := hs
  exact ⟨f, fun x hx => (h1 x hx).trans (hg x hx), h2⟩

theorem body_congr {I : Set (Atom nR ar)} {r : TGD nR ar} {h g : ℕ → ℕ}
    (hg : ∀ x ∈ bodyVars r, h x = g x)
    (hs : ∀ a ∈ r.body, applyAtom h a ∈ I) : ∀ a ∈ r.body, applyAtom g a ∈ I := by
  intro a ha
  rw [← applyAtom_congr (f := h) (g := g) (fun x hx => hg x ⟨a, ha, hx⟩)]
  exact hs a ha

/-- Atoms made by firing. -/
def newAt (r : TGD nR ar) (h : ℕ → ℕ) (n : ℕ) : Set (Atom nR ar) :=
  {a | ∃ b ∈ r.head, applyAtom (freshExt r h n) b = a}

theorem new_lt {r : TGD nR ar} {h : ℕ → ℕ} {n : ℕ} {I : Set (Atom nR ar)}
    (hI : ∀ a ∈ I, ∀ x ∈ atomVars a, x < n)
    (hb : ∀ a ∈ r.body, applyAtom h a ∈ I) :
    ∀ a ∈ I ∪ newAt r h n, ∀ x ∈ atomVars a, x < n + headMaxVar r + 1 := by
  rintro a (ha | ⟨b, hbh, rfl⟩) x hx
  · have := hI a ha x hx; omega
  · obtain ⟨y, hy, rfl⟩ := mem_vars_apply.1 hx
    by_cases hyb : y ∈ bodyVars r
    · rw [fe_body hyb]
      obtain ⟨c, hc, hyc⟩ := hyb
      have := hI _ (hb c hc) (h y) (mem_vars_apply.2 ⟨y, hyc, rfl⟩)
      omega
    · rw [fe_not hyb]
      have := le_headMax hbh hy
      omega

theorem new_sat {r : TGD nR ar} {h : ℕ → ℕ} {n : ℕ} {I : Set (Atom nR ar)} :
    TriggerSatisfied (I ∪ newAt r h n) r h :=
  ⟨freshExt r h n, fun _ hx => fe_body hx, fun b hb => Or.inr ⟨b, hb, rfl⟩⟩

end basics

section general

theorem dep_seq {α : Type*} (P : ℕ → α → Prop) (Q : ℕ → α → α → Prop) (a0 : α) (h0 : P 0 a0)
    (h : ∀ i a, P i a → ∃ b, P (i + 1) b ∧ Q i a b) :
    ∃ s : ℕ → α, s 0 = a0 ∧ (∀ i, P i (s i)) ∧ ∀ i, Q i (s i) (s (i + 1)) := by
  choose f hf1 hf2 using h
  let t : (i : ℕ) → {a // P i a} := fun i =>
    Nat.rec (motive := fun i => {a // P i a}) ⟨a0, h0⟩
      (fun i a => ⟨f i a.1 a.2, hf1 i a.1 a.2⟩) i
  exact ⟨fun i => (t i).1, rfl, fun i => (t i).2, fun i => hf2 i (t i).1 (t i).2⟩

theorem compress {α : Type*} (u : ℕ → α) (R : α → α → Prop)
    (h : ∀ i, u (i + 1) = u i ∨ R (u i) (u (i + 1)))
    (hinf : ∀ N, ∃ i, N ≤ i ∧ u (i + 1) ≠ u i) :
    ∃ v : ℕ → α, v 0 = u 0 ∧ (∀ k, R (v k) (v (k + 1))) ∧
      ∀ k, ∃ i, v k = u i ∧ ∀ m, i ≤ m → ∃ k', k ≤ k' ∧ v k' = u m := by
  classical
  let P : ℕ → Prop := fun i => u (i + 1) ≠ u i
  have hP : (setOf P).Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨i, hi, hu⟩ := hinf (N + 1)
    exact ⟨i, hu, by omega⟩
  have const : ∀ a b, a ≤ b → (∀ i, a ≤ i → i < b → ¬ P i) → u b = u a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; rfl
    | succ b hb ih =>
      intro hn
      have h1 := hn b hb (Nat.lt_succ_self b)
      have h2 : u (b + 1) = u b := not_not.1 h1
      rw [h2]
      exact ih (fun i h3 h4 => hn i h3 (by omega))
  have cl : ∀ m, u (Nat.nth P (Nat.count P m)) = u m := by
    intro m
    refine const _ _ (Nat.le_nth_count hP m) ?_
    intro i h1 h2 hPi
    have h3 : Nat.nth P (Nat.count P i) = i := Nat.nth_count hPi
    rw [← h3, Nat.nth_lt_nth hP] at h2
    have := Nat.count_monotone P h1
    omega
  refine ⟨fun k => u (Nat.nth P k), ?_, ?_, ?_⟩
  · have := cl 0
    simpa using this
  · intro k
    have h1 := cl (Nat.nth P k + 1)
    rw [Nat.count_nth_succ_of_infinite hP] at h1
    show R (u (Nat.nth P k)) (u (Nat.nth P (k + 1)))
    rw [h1]
    rcases h (Nat.nth P k) with h2 | h2
    · exact absurd h2 (Nat.nth_mem_of_infinite hP k)
    · exact h2
  · intro k
    refine ⟨Nat.nth P k, rfl, fun m hm => ⟨Nat.count P m, ?_, cl m⟩⟩
    have := Nat.count_monotone P hm
    rwa [Nat.count_nth_of_infinite hP] at this

end general

section sim

/-- Simulation state: instance, counter, projection, lift. -/
structure St (nR : ℕ) (ar : Fin nR → ℕ) where
  I : Set (Atom nR ar)
  n : ℕ
  p : ℕ → ℕ
  l : ℕ → ℕ

structure Inv {nR : ℕ} {ar : Fin nR → ℕ} (J Mn : Set (Atom nR ar)) (s : St nR ar) : Prop where
  bd : ∀ a ∈ s.I, ∀ x ∈ atomVars a, x < s.n
  pj : ∀ a ∈ s.I, applyAtom s.p a ∈ J
  lf : ∀ a ∈ Mn, applyAtom s.l a ∈ s.I
  sec : ∀ a ∈ Mn, ∀ x ∈ atomVars a, s.p (s.l x) = x

theorem stepA (rs : RuleSet) {J Mn : Set (Atom rs.numRels rs.arity)} {s : St rs.numRels rs.arity}
    (hs : Inv J Mn s) {nx : ℕ} (hJ : ∀ a ∈ J, ∀ x ∈ atomVars a, x < nx) (hMn : Mn ⊆ J)
    {r : TGD rs.numRels rs.arity} (hr : r ∈ rs.rules) {h : ℕ → ℕ} (hact : TriggerActive J r h)
    (hbody : ∀ b ∈ r.body, applyAtom h b ∈ Mn) :
    ∃ s', Inv (J ∪ newAt r h nx) (Mn ∪ newAt r h nx) s' ∧
      ChaseStep rs s.I s.n s'.I s'.n ∧ ∀ y < s.n, s'.p y = s.p y := by
  classical
  have hv : ∀ x ∈ bodyVars r, h x < nx ∧ s.p (s.l (h x)) = h x ∧ s.l (h x) < s.n := by
    rintro x ⟨c, hc, hxc⟩
    have hm : h x ∈ atomVars (applyAtom h c) := mem_vars_apply.2 ⟨x, hxc, rfl⟩
    exact ⟨hJ _ (hMn (hbody c hc)) _ hm, hs.sec _ (hbody c hc) _ hm,
      hs.bd _ (hs.lf _ (hbody c hc)) _ (mem_vars_apply.2 ⟨_, hm, rfl⟩)⟩
  have hb' : ∀ a ∈ r.body, applyAtom (fun x => s.l (h x)) a ∈ s.I :=
    fun a ha => hs.lf _ (hbody a ha)
  let p' : ℕ → ℕ := fun y => if s.n ≤ y then nx + (y - s.n) else s.p y
  let l' : ℕ → ℕ := fun x => if nx ≤ x then s.n + (x - nx) else s.l x
  have hp1 : ∀ y < s.n, p' y = s.p y := fun y hy => if_neg (by omega)
  have hl1 : ∀ y < nx, l' y = s.l y := fun y hy => if_neg (by omega)
  have hp2 : ∀ y, p' (s.n + y) = nx + y := fun y => by
    show (if _ then _ else _) = _
    rw [if_pos (by omega)]; omega
  have hl2 : ∀ y, l' (nx + y) = s.n + y := fun y => by
    show (if _ then _ else _) = _
    rw [if_pos (by omega)]; omega
  have hLF : ∀ b : Atom rs.numRels rs.arity,
      applyAtom l' (applyAtom (freshExt r h nx) b)
        = applyAtom (freshExt r (fun x => s.l (h x)) s.n) b := by
    intro b
    rw [applyAtom_comp]
    refine applyAtom_congr fun x _ => ?_
    by_cases hx : x ∈ bodyVars r
    · rw [fe_body hx, fe_body hx, hl1 _ (hv x hx).1]
    · rw [fe_not hx, fe_not hx, hl2]
  have hPF : ∀ b : Atom rs.numRels rs.arity,
      applyAtom p' (applyAtom (freshExt r (fun x => s.l (h x)) s.n) b)
        = applyAtom (freshExt r h nx) b := by
    intro b
    rw [applyAtom_comp]
    refine applyAtom_congr fun x _ => ?_
    by_cases hx : x ∈ bodyVars r
    · rw [fe_body hx, fe_body hx, hp1 _ (hv x hx).2.2, (hv x hx).2.1]
    · rw [fe_not hx, fe_not hx, hp2]
  refine ⟨⟨s.I ∪ newAt r (fun x => s.l (h x)) s.n, s.n + headMaxVar r + 1, p', l'⟩,
    ⟨new_lt hs.bd hb', ?_, ?_, ?_⟩, ⟨r, hr, fun x => s.l (h x), ⟨hb', ?_⟩, rfl, rfl⟩, hp1⟩
  · rintro a (ha | ⟨b, hb, rfl⟩)
    · left
      show applyAtom p' a ∈ J
      rw [applyAtom_congr (fun x hx => hp1 x (hs.bd a ha x hx))]
      exact hs.pj a ha
    · right
      exact ⟨b, hb, (hPF b).symm⟩
  · rintro a (ha | ⟨b, hb, rfl⟩)
    · left
      show applyAtom l' a ∈ s.I
      rw [applyAtom_congr (fun x hx => hl1 x (hJ a (hMn ha) x hx))]
      exact hs.lf a ha
    · right
      exact ⟨b, hb, (hLF b).symm⟩
  · rintro a (ha | ⟨b, hb, rfl⟩) x hx
    · show p' (l' x) = x
      rw [hl1 x (hJ a (hMn ha) x hx),
        hp1 _ (hs.bd _ (hs.lf a ha) _ (mem_vars_apply.2 ⟨x, hx, rfl⟩))]
      exact hs.sec a ha x hx
    · show p' (l' x) = x
      obtain ⟨y, hy, rfl⟩ := mem_vars_apply.1 hx
      by_cases hyb : y ∈ bodyVars r
      · rw [fe_body hyb, hl1 _ (hv y hyb).1, hp1 _ (hv y hyb).2.2, (hv y hyb).2.1]
      · rw [fe_not hyb, hl2, hp2]
  · rintro ⟨f, hf1, hf2⟩
    refine hact.2 ⟨fun x => s.p (f x), fun x hx => ?_, fun b hb => hs.pj _ (hf2 b hb)⟩
    show s.p (f x) = h x
    rw [hf1 x hx]
    exact (hv x hx).2.1

theorem stepB (rs : RuleSet) {J Mn : Set (Atom rs.numRels rs.arity)} {s : St rs.numRels rs.arity}
    (hs : Inv J Mn s) {r : TGD rs.numRels rs.arity} (hr : r ∈ rs.rules) (g : ℕ → ℕ)
    (hact : TriggerActive s.I r g) (hsat : TriggerSatisfied J r (fun x => s.p (g x))) :
    ∃ s', Inv J Mn s' ∧ ChaseStep rs s.I s.n s'.I s'.n ∧ (∀ y < s.n, s'.p y = s.p y) ∧
      TriggerSatisfied s'.I r g := by
  classical
  obtain ⟨f, hf1, hf2⟩ := hsat
  have hv : ∀ x ∈ bodyVars r, g x < s.n := by
    rintro x ⟨c, hc, hxc⟩
    exact hs.bd _ (hact.1 c hc) _ (mem_vars_apply.2 ⟨x, hxc, rfl⟩)
  let p' : ℕ → ℕ := fun y => if s.n ≤ y then f (y - s.n) else s.p y
  have hp1 : ∀ y < s.n, p' y = s.p y := fun y hy => if_neg (by omega)
  have hp2 : ∀ y, p' (s.n + y) = f y := fun y => by
    show (if _ then _ else _) = _
    rw [if_pos (by omega)]; congr 1; omega
  refine ⟨⟨s.I ∪ newAt r g s.n, s.n + headMaxVar r + 1, p', s.l⟩,
    ⟨new_lt hs.bd hact.1, ?_, fun a ha => Or.inl (hs.lf a ha), ?_⟩,
    ⟨r, hr, g, hact, rfl, rfl⟩, hp1, new_sat⟩
  · rintro a (ha | ⟨b, hb, rfl⟩)
    · show applyAtom p' a ∈ J
      rw [applyAtom_congr (fun x hx => hp1 x (hs.bd a ha x hx))]
      exact hs.pj a ha
    · show applyAtom p' (applyAtom (freshExt r g s.n) b) ∈ J
      have : applyAtom p' (applyAtom (freshExt r g s.n) b) = applyAtom f b := by
        rw [applyAtom_comp]
        refine applyAtom_congr fun x _ => ?_
        by_cases hx : x ∈ bodyVars r
        · rw [fe_body hx, hp1 _ (hv x hx), hf1 x hx]
        · rw [fe_not hx, hp2]
      rw [this]
      exact hf2 b hb
  · intro a ha x hx
    show p' (s.l x) = x
    rw [hp1 _ (hs.bd _ (hs.lf a ha) _ (mem_vars_apply.2 ⟨x, hx, rfl⟩))]
    exact hs.sec a ha x hx

theorem bodyVars_bdd {nR : ℕ} {ar : Fin nR → ℕ} (r : TGD nR ar) :
    ∃ N, ∀ x ∈ bodyVars r, x < N := by
  refine ⟨(r.body.map (fun b => Finset.univ.sup b.args)).foldr max 0 + 1, ?_⟩
  rintro x ⟨a, ha, i, rfl⟩
  have h1 : a.args i ≤ Finset.univ.sup a.args := Finset.le_sup (f := a.args) (Finset.mem_univ i)
  have h2 := foldr_max_le _ _ (List.mem_map.2 ⟨a, ha, rfl⟩ :
    Finset.univ.sup a.args ∈ r.body.map (fun b => Finset.univ.sup b.args))
  omega

theorem sim (rs : RuleSet) (inst : ℕ → Set (Atom rs.numRels rs.arity)) (nxt : ℕ → ℕ)
    (r : ℕ → TGD rs.numRels rs.arity) (h : ℕ → ℕ → ℕ)
    (hr : ∀ k, r k ∈ rs.rules) (hact : ∀ k, TriggerActive (inst k) (r k) (h k))
    (hinst : ∀ k, inst (k + 1) = inst k ∪ newAt (r k) (h k) (nxt k))
    (hbd : ∀ k, ∀ a ∈ inst k, ∀ x ∈ atomVars a, x < nxt k)
    (fair : ∀ (k : ℕ), ∀ r ∈ rs.rules, ∀ h : ℕ → ℕ,
      TriggerActive (inst k) r h → ∃ m : ℕ, k ≤ m ∧ ¬ TriggerActive (inst m) r h)
    (D' : Finset (Atom rs.numRels rs.arity)) (hD' : ∀ a ∈ D', a ∈ inst 0)
    (M : Set ℕ) (hM : ∀ N, ∃ k, N ≤ k ∧ k ∈ M)
    (hbody : ∀ k ∈ M, ∀ b ∈ (r k).body, applyAtom (h k) b ∈ D' ∨
      ∃ j ∈ M, j < k ∧ applyAtom (h k) b ∈ newAt (r j) (h j) (nxt j)) :
    HasInfiniteFairDerivation rs D' := by
  classical
  have imono : Monotone inst := monotone_nat_of_le_succ fun k => by
    rw [hinst k]; exact Set.subset_union_left
  let Mn : ℕ → Set (Atom rs.numRels rs.arity) := fun k =>
    {a | a ∈ D' ∨ ∃ j ∈ M, j < k ∧ a ∈ newAt (r j) (h j) (nxt j)}
  have hMnJ : ∀ k, Mn k ⊆ inst k := by
    rintro k a (ha | ⟨j, _, hjk, ha⟩)
    · exact imono (Nat.zero_le k) (hD' a ha)
    · refine imono (Nat.succ_le_of_lt hjk) ?_
      show a ∈ inst (j + 1)
      rw [hinst j]; exact Or.inr ha
  have hMn1 : ∀ k ∈ M, Mn (k + 1) = Mn k ∪ newAt (r k) (h k) (nxt k) := by
    intro k hk
    ext a
    constructor
    · rintro (ha | ⟨j, hj, hjk, ha⟩)
      · exact Or.inl (Or.inl ha)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h1 | h1
        · exact Or.inl (Or.inr ⟨j, hj, h1, ha⟩)
        · subst h1; exact Or.inr ha
    · rintro ((ha | ⟨j, hj, hjk, ha⟩) | ha)
      · exact Or.inl ha
      · exact Or.inr ⟨j, hj, by omega, ha⟩
      · exact Or.inr ⟨k, hk, by omega, ha⟩
  have hMn2 : ∀ k, k ∉ M → Mn (k + 1) = Mn k := by
    intro k hk
    ext a
    constructor
    · rintro (ha | ⟨j, hj, hjk, ha⟩)
      · exact Or.inl ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h1 | h1
        · exact Or.inr ⟨j, hj, h1, ha⟩
        · subst h1; exact absurd hj hk
    · rintro (ha | ⟨j, hj, hjk, ha⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨j, hj, by omega, ha⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × List ℕ)
  let gg : ℕ → ℕ → ℕ := fun k x => (e (Nat.unpair k).1).2.getD x 0
  let Q : ℕ → St rs.numRels rs.arity → St rs.numRels rs.arity → Prop := fun i s s' =>
    ((s'.I = s.I ∧ s'.n = s.n) ∨ ChaseStep rs s.I s.n s'.I s'.n) ∧
    (∀ y < s.n, s'.p y = s.p y) ∧
    (∀ k, i = 2 * k → k ∈ M → ChaseStep rs s.I s.n s'.I s'.n) ∧
    (∀ k, i = 2 * k + 1 → ∀ r', rs.rules[(e (Nat.unpair k).1).1]? = some r' →
      TriggerActive s.I r' (gg k) → TriggerSatisfied (inst (k + 1)) r' (fun x => s.p (gg k x)) →
      TriggerSatisfied s'.I r' (gg k))
  let P : ℕ → St rs.numRels rs.arity → Prop := fun i s =>
    Inv (inst ((i + 1) / 2)) (Mn ((i + 1) / 2)) s
  obtain ⟨s, hs0, hsP, hsQ⟩ := dep_seq P Q ⟨(D' : Set _), freshBound D', id, id⟩
    (by
      refine ⟨fun a ha x hx => lt_freshBound ha hx, fun a ha => hD' a ha, ?_, fun _ _ _ _ => rfl⟩
      rintro a (ha | ⟨j, _, hj, _⟩)
      · exact ha
      · simp at hj)
    (by
      intro i s hs
      rcases Nat.even_or_odd' i with ⟨k, hk | hk⟩
      · have e1 : (i + 1) / 2 = k := by omega
        have e2 : (i + 1 + 1) / 2 = k + 1 := by omega
        have hs' : Inv (inst k) (Mn k) s := by simpa only [P, e1] using hs
        by_cases hkM : k ∈ M
        · obtain ⟨s', h1, h2, h3⟩ := stepA rs hs' (hbd k) (hMnJ k) (hr k) (hact k)
            (fun b hb => hbody k hkM b hb)
          refine ⟨s', ?_, Or.inr h2, h3, fun _ _ _ => h2, fun k' hk' => by omega⟩
          show Inv (inst ((i + 1 + 1) / 2)) (Mn ((i + 1 + 1) / 2)) s'
          rw [e2, hinst k, hMn1 k hkM]
          exact h1
        · refine ⟨s, ?_, Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl, fun k' hk' hm => ?_,
            fun k' hk' => by omega⟩
          · show Inv (inst ((i + 1 + 1) / 2)) (Mn ((i + 1 + 1) / 2)) s
            rw [e2, hMn2 k hkM]
            exact ⟨hs'.bd, fun a ha => imono (Nat.le_succ k) (hs'.pj a ha), hs'.lf, hs'.sec⟩
          · have : k' = k := by omega
            subst this; exact absurd hm hkM
      · have e1 : (i + 1) / 2 = k + 1 := by omega
        have e2 : (i + 1 + 1) / 2 = k + 1 := by omega
        have hs' : Inv (inst (k + 1)) (Mn (k + 1)) s := by simpa only [P, e1] using hs
        by_cases hc : ∃ r', rs.rules[(e (Nat.unpair k).1).1]? = some r' ∧
            TriggerActive s.I r' (gg k) ∧
            TriggerSatisfied (inst (k + 1)) r' (fun x => s.p (gg k x))
        · obtain ⟨r', hr1, hr2, hr3⟩ := hc
          obtain ⟨s', h1, h2, h3, h4⟩ := stepB rs hs' (List.mem_of_getElem? hr1) (gg k) hr2 hr3
          refine ⟨s', ?_, Or.inr h2, h3, fun k' hk' => by omega, fun k' hk' r'' hr'' _ _ => ?_⟩
          · show Inv (inst ((i + 1 + 1) / 2)) (Mn ((i + 1 + 1) / 2)) s'
            rw [e2]; exact h1
          · have : k' = k := by omega
            subst this
            rw [hr1] at hr''
            cases hr''
            exact h4
        · refine ⟨s, ?_, Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl, fun k' hk' => by omega,
            fun k' hk' r'' hr'' h5 h6 => ?_⟩
          · show Inv (inst ((i + 1 + 1) / 2)) (Mn ((i + 1 + 1) / 2)) s
            rw [e2]; exact hs'
          · have : k' = k := by omega
            subst this
            exact absurd ⟨r'', hr'', h5, h6⟩ hc)
  have cs_mono : ∀ {I I' : Set (Atom rs.numRels rs.arity)} {n n' : ℕ},
      ChaseStep rs I n I' n' → I ⊆ I' ∧ n < n' := by
    rintro I I' n n' ⟨r, _, h, _, rfl, rfl⟩
    exact ⟨Set.subset_union_left, by omega⟩
  have smono : Monotone (fun i => (s i).I) := monotone_nat_of_le_succ fun i => by
    rcases (hsQ i).1 with h1 | h1
    · exact h1.1.ge
    · exact (cs_mono h1).1
  have nmono : Monotone (fun i => (s i).n) := monotone_nat_of_le_succ fun i => by
    rcases (hsQ i).1 with h1 | h1
    · exact h1.2.ge
    · exact (cs_mono h1).2.le
  have pstab : ∀ i j, i ≤ j → ∀ y < (s i).n, (s j).p y = (s i).p y := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _ _; rfl
    | succ j hj ih =>
      intro y hy
      rw [(hsQ j).2.1 y (lt_of_lt_of_le hy (nmono hj)), ih y hy]
  obtain ⟨v, hv0, hv1, hv2⟩ := compress (fun i => ((s i).I, (s i).n))
    (fun a b => ChaseStep rs a.1 a.2 b.1 b.2)
    (fun i => by
      rcases (hsQ i).1 with h1 | h1
      · left; exact Prod.ext h1.1 h1.2
      · right; exact h1)
    (fun N => by
      obtain ⟨k, hk, hkM⟩ := hM N
      refine ⟨2 * k, by omega, fun hh => ?_⟩
      have h1 := (cs_mono ((hsQ (2 * k)).2.2.1 k rfl hkM)).2
      have h2 : (s (2 * k + 1)).n = (s (2 * k)).n := congrArg Prod.snd hh
      omega)
  refine ⟨fun k => (v k).1, fun k => (v k).2, ?_, ?_, hv1, ?_⟩
  · show (v 0).1 = _
    rw [hv0]; show (s 0).I = _; rw [hs0]
  · show (v 0).2 = _
    rw [hv0]; show (s 0).n = _; rw [hs0]
  · intro k r' hr' g hg
    obtain ⟨i, hi, hi2⟩ := hv2 k
    have hg' : TriggerActive (s i).I r' g := by
      have : (v k).1 = (s i).I := by rw [hi]
      rw [← this]; exact hg
    suffices hS : ∃ m, i ≤ m ∧ TriggerSatisfied (s m).I r' g by
      obtain ⟨m, hm, hsat⟩ := hS
      obtain ⟨k', hk', hvk⟩ := hi2 m hm
      refine ⟨k', hk', fun hh => hh.2 ?_⟩
      show TriggerSatisfied (v k').1 r' g
      rw [hvk]; exact hsat
    -- projected trigger
    have hpb : ∀ a ∈ r'.body, applyAtom (fun x => (s i).p (g x)) a ∈ inst ((i + 1) / 2) :=
      fun a ha => (hsP i).pj _ (hg'.1 a ha)
    have hex : ∃ m, TriggerSatisfied (inst m) r' (fun x => (s i).p (g x)) := by
      by_cases hA : TriggerSatisfied (inst ((i + 1) / 2)) r' (fun x => (s i).p (g x))
      · exact ⟨_, hA⟩
      · obtain ⟨m, hm, hna⟩ := fair _ r' hr' _ ⟨hpb, hA⟩
        refine ⟨m, ?_⟩
        by_contra hB
        exact hna ⟨fun a ha => imono hm (hpb a ha), hB⟩
    obtain ⟨m, hm⟩ := hex
    obtain ⟨Nb, hNb⟩ := bodyVars_bdd r'
    obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hr'
    obtain ⟨c, hc⟩ := he (idx, (List.range Nb).map g)
    let K := Nat.pair c (m + i)
    have hK : m + i ≤ K := Nat.right_le_pair _ _
    have hKu : (Nat.unpair K).1 = c := by simp [K]
    have hgg : ∀ x ∈ bodyVars r', g x = gg K x := by
      intro x hx
      have hxN := hNb x hx
      show g x = (e (Nat.unpair K).1).2.getD x 0
      rw [hKu, hc]
      simp [List.getD, hxN]
    have hgn : ∀ x ∈ bodyVars r', g x < (s i).n := by
      rintro x ⟨a, ha, hxa⟩
      exact (hsP i).bd _ (hg'.1 a ha) _ (mem_vars_apply.2 ⟨x, hxa, rfl⟩)
    have hiK : i ≤ 2 * K + 1 := by omega
    by_cases hA : TriggerSatisfied (s (2 * K + 1)).I r' g
    · exact ⟨_, hiK, hA⟩
    · refine ⟨2 * K + 1 + 1, by omega, ?_⟩
      refine sat_congr (h := gg K) (fun x hx => (hgg x hx).symm) ?_
      refine (hsQ (2 * K + 1)).2.2.2 K rfl r' (by rw [hKu, hc]; exact hidx) ⟨?_, ?_⟩ ?_
      · exact body_congr hgg (fun a ha => smono hiK (hg'.1 a ha))
      · exact fun hh => hA (sat_congr (fun x hx => (hgg x hx).symm) hh)
      · refine sat_congr (h := fun x => (s i).p (g x)) (fun x hx => ?_)
          (sat_mono (imono (by omega : m ≤ K + 1)) hm)
        show (s i).p (g x) = (s (2 * K + 1)).p (gg K x)
        rw [← hgg x hx, pstab i _ hiK _ (hgn x hx)]

end sim

section colour

noncomputable def col (G : ℕ → Finset ℕ) (rt : ℕ → Prop) (par : ℕ → ℕ) (e : ℕ) : Finset ℕ :=
  letI := Classical.dec (rt e)
  if rt e then G e else if _h : par e < e then col G rt par (par e) else ∅
termination_by e

theorem col_rt {G : ℕ → Finset ℕ} {rt : ℕ → Prop} {par : ℕ → ℕ} {e : ℕ} (h : rt e) :
    col G rt par e = G e := by
  rw [col]; simp [h]

theorem col_par {G : ℕ → Finset ℕ} {rt : ℕ → Prop} {par : ℕ → ℕ} {e : ℕ} (h : ¬ rt e)
    (hp : par e < e) : col G rt par e = col G rt par (par e) := by
  rw [col]; simp [h, hp]

theorem finite_over {nR : ℕ} {ar : Fin nR → ℕ} (S : Finset ℕ) :
    {a : Atom nR ar | ∀ x ∈ atomVars a, x ∈ S}.Finite := by
  refine (Set.finite_range (fun q : (Σ rl : Fin nR, (Fin (ar rl) → S)) =>
    (⟨q.1, fun i => (q.2 i : ℕ)⟩ : Atom nR ar))).subset ?_
  intro a ha
  exact ⟨⟨a.rel, fun i => ⟨a.args i, ha _ ⟨i, rfl⟩⟩⟩, rfl⟩

def wt {nR : ℕ} {ar : Fin nR → ℕ} (r : TGD nR ar) : ℕ :=
  1 + (r.body.map fun a => 1 + ar a.rel).sum + (r.head.map fun a => 1 + ar a.rel).sum

theorem headCard {nR : ℕ} {ar : Fin nR → ℕ} (l : List (Atom nR ar)) (f : ℕ → ℕ) :
    (l.flatMap fun b => List.ofFn (applyAtom f b).args).length ≤
      (l.map fun a => 1 + ar a.rel).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_ofFn]
    have : ar (applyAtom f a).rel = ar a.rel := rfl
    omega

end colour

theorem core (rs : RuleSet) (hG : IsGuarded rs) (D : Finset (Atom rs.numRels rs.arity))
    (hD : HasInfiniteFairDerivation rs D) :
    ∃ D, HasInfiniteFairDerivation rs D ∧
    ∃ (N : ℕ) (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
      (∀ i < N, (B i).card ≤ (rs.rules.map fun r => wt r).sum) ∧
      (∀ i j, i < j → j < N → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
      ∀ a ∈ D, ∃ t < N, ∀ x ∈ atomVars a, x ∈ B t := by
  classical
  obtain ⟨inst, nxt, h0, hn0, hstep, fair⟩ := hD
  choose r hr h hact hinst' hnxt using hstep
  have hinst : ∀ k, inst (k + 1) = inst k ∪ newAt (r k) (h k) (nxt k) := hinst'
  have hbd : ∀ k, ∀ a ∈ inst k, ∀ x ∈ atomVars a, x < nxt k := by
    intro k
    induction k with
    | zero =>
      intro a ha x hx
      rw [h0] at ha
      rw [hn0]; exact lt_freshBound ha hx
    | succ k ih =>
      rw [hinst k, hnxt k]
      exact new_lt ih (hact k).1
  have imono : Monotone inst := monotone_nat_of_le_succ fun k => by
    rw [hinst k]; exact Set.subset_union_left
  have nmono : Monotone nxt := monotone_nat_of_le_succ fun k => by rw [hnxt k]; omega
  have origin : ∀ k, ∀ a ∈ inst k, a ∈ D ∨ ∃ j < k, a ∈ newAt (r j) (h j) (nxt j) := by
    intro k
    induction k with
    | zero => intro a ha; rw [h0] at ha; exact Or.inl ha
    | succ k ih =>
      intro a ha
      rw [hinst k] at ha
      rcases ha with ha | ha
      · rcases ih a ha with h1 | ⟨j, hj, h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, by omega, h1⟩
      · exact Or.inr ⟨k, by omega, ha⟩
  have hfin : ∀ k, (inst k).Finite := by
    intro k
    induction k with
    | zero => rw [h0]; exact D.finite_toSet
    | succ k ih =>
      rw [hinst k]
      refine ih.union (((r k).head.toFinset.finite_toSet.image
        (applyAtom (freshExt (r k) (h k) (nxt k)))).subset ?_)
      rintro a ⟨b, hb, rfl⟩
      exact ⟨b, by simpa using hb, rfl⟩
  choose gd hgd1 hgd2 using fun k => hG (r k) (hr k)
  let G : ℕ → Finset ℕ := fun k => Finset.univ.image (applyAtom (h k) (gd k)).args
  have hGmem : ∀ k x, x ∈ G k ↔ x ∈ atomVars (applyAtom (h k) (gd k)) := by
    intro k x
    simp only [G, Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  have hGbody : ∀ k, ∀ x ∈ bodyVars (r k), h k x ∈ G k := by
    intro k x hx
    exact (hGmem k _).2 (mem_vars_apply.2 ⟨x, hgd2 k x hx, rfl⟩)
  have hGlt : ∀ k, ∀ x ∈ G k, x < nxt k := fun k x hx =>
    hbd k _ ((hact k).1 _ (hgd1 k)) x ((hGmem k x).1 hx)
  let V : ℕ → Finset ℕ := fun k => G k ∪
    ((r k).head.flatMap fun b => List.ofFn (applyAtom (freshExt (r k) (h k) (nxt k)) b).args).toFinset
  have hVnew : ∀ k, ∀ a ∈ newAt (r k) (h k) (nxt k), ∀ x ∈ atomVars a, x ∈ V k := by
    rintro k a ⟨b, hb, rfl⟩ x ⟨i, hi⟩
    refine Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨b, hb, ?_⟩))
    exact List.mem_ofFn.2 ⟨i, hi⟩
  have hVcase : ∀ k, ∀ x ∈ V k, x ∈ G k ∨ (nxt k ≤ x ∧ x < nxt (k + 1)) := by
    intro k x hx
    rcases Finset.mem_union.1 hx with h1 | h1
    · exact Or.inl h1
    · obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 h1)
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 hxb
      obtain ⟨y, hy, hyx⟩ := mem_vars_apply.1
        (⟨i, hi⟩ : x ∈ atomVars (applyAtom (freshExt (r k) (h k) (nxt k)) b))
      by_cases hyb : y ∈ bodyVars (r k)
      · left; rw [← hyx, fe_body hyb]; exact hGbody k y hyb
      · right
        rw [fe_not hyb] at hyx
        have := le_headMax hb hy
        rw [hnxt k]; omega
  have hVlt : ∀ k, ∀ x ∈ V k, x < nxt (k + 1) := by
    intro k x hx
    rcases hVcase k x hx with h1 | h1
    · exact lt_of_lt_of_le (hGlt k x h1) (nmono (Nat.le_succ k))
    · exact h1.2
  let rt : ℕ → Prop := fun k => ∀ x ∈ G k, x < nxt 0
  have hpar : ∀ k, ∃ q, ¬ rt k → q < k ∧ G k ⊆ V q := by
    intro k
    by_cases hk : rt k
    · exact ⟨0, fun hh => absurd hk hh⟩
    · rcases origin k _ ((hact k).1 _ (hgd1 k)) with h1 | ⟨j, hj, h1⟩
      · refine absurd (fun x hx => ?_) hk
        rw [hn0]; exact lt_freshBound h1 ((hGmem k x).1 hx)
      · exact ⟨j, fun _ => ⟨hj, fun x hx => hVnew j _ h1 x ((hGmem k x).1 hx)⟩⟩
  choose par hpar using hpar
  let c : ℕ → Finset ℕ := col G rt par
  have c1 : ∀ k, rt k → c k = G k := fun k hk => col_rt hk
  have c2 : ∀ k, ¬ rt k → c k = c (par k) := fun k hk => col_par hk (hpar k hk).1
  -- the colour is a small set of old elements
  have cprop : ∀ k, (∀ x ∈ c k, x < nxt 0) ∧ ∃ k', c k = G k' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : rt k
      · rw [c1 k hk]; exact ⟨hk, k, rfl⟩
      · rw [c2 k hk]; exact ih _ (hpar k hk).1
  -- old elements of a bag are in the colour
  have cold : ∀ k, ∀ x ∈ V k, x < nxt 0 → x ∈ c k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hx0
      rcases hVcase k x hx with h1 | h1
      · by_cases hk : rt k
        · rw [c1 k hk]; exact h1
        · rw [c2 k hk]; exact ih _ (hpar k hk).1 x ((hpar k hk).2 h1) hx0
      · have := nmono (Nat.zero_le k); omega
  -- a null fixes the colour
  have cnull : ∀ k, ∀ x ∈ V k, ∀ q, nxt q ≤ x → x < nxt (q + 1) → c k = c q := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx q hq1 hq2
      rcases hVcase k x hx with h1 | h1
      · by_cases hk : rt k
        · have := hk x h1
          have := nmono (Nat.zero_le q); omega
        · rw [c2 k hk]; exact ih _ (hpar k hk).1 x ((hpar k hk).2 h1) q hq1 hq2
      · have : k = q := by
          rcases lt_trichotomy k q with h2 | h2 | h2
          · have := nmono (Nat.succ_le_of_lt h2)
            simp only [Nat.succ_eq_add_one] at this; omega
          · exact h2
          · have := nmono (Nat.succ_le_of_lt h2)
            simp only [Nat.succ_eq_add_one] at this; omega
        rw [this]
  have birth : ∀ k x, nxt 0 ≤ x → x < nxt k → ∃ q, nxt q ≤ x ∧ x < nxt (q + 1) := by
    intro k
    induction k with
    | zero => intro x h1 h2; omega
    | succ k ih =>
      intro x h1 h2
      by_cases h3 : x < nxt k
      · exact ih x h1 h3
      · exact ⟨k, by omega, h2⟩
  -- pigeonhole
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∀ N, ∃ k, N ≤ k ∧ c k = S := by
    let f : ℕ → {A // A ∈ (Finset.range (nxt 0)).powerset} := fun k =>
      ⟨c k, Finset.mem_powerset.2 fun x hx => Finset.mem_range.2 ((cprop k).1 x hx)⟩
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
    refine ⟨y.1, fun N => ?_⟩
    obtain ⟨k, hk, hk2⟩ := (Set.infinite_coe_iff.1 hy).exists_gt N
    exact ⟨k, hk2.le, congrArg Subtype.val hk⟩
  have hSlt : ∀ x ∈ S, x < nxt 0 := by
    obtain ⟨k, _, hk⟩ := hS 0
    rw [← hk]; exact (cprop k).1
  -- saturation time
  obtain ⟨T, hT⟩ : ∃ T, ∀ k, ∀ a ∈ inst k, (∀ x ∈ atomVars a, x ∈ S) → a ∈ inst T := by
    have hex : ∀ a : Atom rs.numRels rs.arity, ∃ t, (∃ k, a ∈ inst k) → a ∈ inst t := by
      intro a
      by_cases ha : ∃ k, a ∈ inst k
      · obtain ⟨k, hk⟩ := ha; exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun hh => absurd hh ha⟩
    choose t ht using hex
    refine ⟨(finite_over S).toFinset.sup t, fun k a ha hx => ?_⟩
    exact imono (Finset.le_sup (f := t) ((finite_over S).mem_toFinset.2 hx)) (ht a ⟨k, ha⟩)
  let D0 : Set (Atom rs.numRels rs.arity) :=
    {a | a ∈ inst T ∧ ((∀ x ∈ atomVars a, x ∈ S) ∨
      ∃ e < T, c e = S ∧ a ∈ newAt (r e) (h e) (nxt e))}
  have hD0 : D0.Finite := (hfin T).subset fun a ha => ha.1
  refine ⟨hD0.toFinset, ?_, T + 1,
    fun i => Nat.casesOn i S (fun e => if c e = S then V e else ∅),
    fun i => Nat.casesOn i 0 (fun e => if rt e then 0 else par e + 1), ?_, ?_, ?_⟩
  · refine sim rs (fun k => inst (T + k)) (fun k => nxt (T + k)) (fun k => r (T + k))
      (fun k => h (T + k)) (fun k => hr _) (fun k => hact _) (fun k => hinst (T + k))
      (fun k => hbd _) ?_ hD0.toFinset (fun a ha => (hD0.mem_toFinset.1 ha).1)
      {k | c (T + k) = S} ?_ ?_
    · intro k r' hr' g hg
      obtain ⟨m, hm, hna⟩ := fair (T + k) r' hr' g hg
      refine ⟨m - T, by omega, ?_⟩
      show ¬ TriggerActive (inst (T + (m - T))) r' g
      rwa [show T + (m - T) = m by omega]
    · intro N
      obtain ⟨k, hk, hkS⟩ := hS (T + N)
      refine ⟨k - T, by omega, ?_⟩
      show c (T + (k - T)) = S
      rwa [show T + (k - T) = k by omega]
    · intro k hk b hb
      have hkS : c (T + k) = S := hk
      have hbI := (hact (T + k)).1 b hb
      have hbG : ∀ x ∈ atomVars (applyAtom (h (T + k)) b), x ∈ V (T + k) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_vars_apply.1 hx
        exact Finset.mem_union_left _ (hGbody _ y ⟨b, hb, hy⟩)
      by_cases hold : ∀ x ∈ atomVars (applyAtom (h (T + k)) b), x < nxt 0
      · left
        have hxS : ∀ x ∈ atomVars (applyAtom (h (T + k)) b), x ∈ S := by
          intro x hx
          rw [← hkS]; exact cold _ x (hbG x hx) (hold x hx)
        exact hD0.mem_toFinset.2 ⟨hT _ _ hbI hxS, Or.inl hxS⟩
      · push_neg at hold
        obtain ⟨x, hx, hx0⟩ := hold
        rcases origin _ _ hbI with h1 | ⟨j, hj, h1⟩
        · have := lt_freshBound h1 hx
          omega
        · obtain ⟨q, hq1, hq2⟩ := birth _ x hx0 (hbd _ _ hbI x hx)
          have hjS : c j = S := by
            rw [cnull j x (hVnew j _ h1 x hx) q hq1 hq2, ← cnull _ x (hbG x hx) q hq1 hq2, hkS]
          by_cases hjT : j < T
          · left
            refine hD0.mem_toFinset.2 ⟨?_, Or.inr ⟨j, hjT, hjS, h1⟩⟩
            refine imono (Nat.succ_le_of_lt hjT) ?_
            show _ ∈ inst (j + 1)
            rw [hinst j]; exact Or.inr h1
          · right
            have hjj : T + (j - T) = j := by omega
            refine ⟨j - T, ?_, by omega, ?_⟩
            · show c (T + (j - T)) = S
              rw [hjj]; exact hjS
            · show _ ∈ newAt (r (T + (j - T))) (h (T + (j - T))) (nxt (T + (j - T)))
              rw [hjj]; exact h1
  · have hw : ∀ k, wt (r k) ≤ (rs.rules.map fun r => wt r).sum := fun k =>
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨r k, hr k, rfl⟩)
    have hGc : ∀ k, (G k).card ≤ ((r k).body.map fun a => 1 + rs.arity a.rel).sum := by
      intro k
      have h1 : (G k).card ≤ rs.arity (gd k).rel := by
        refine Finset.card_image_le.trans ?_
        simp only [Finset.card_univ, Fintype.card_fin]
        exact le_refl _
      have h2 : 1 + rs.arity (gd k).rel ≤ ((r k).body.map fun a => 1 + rs.arity a.rel).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨gd k, hgd1 k, rfl⟩)
      omega
    intro i _
    cases i with
    | zero =>
      show S.card ≤ _
      obtain ⟨k, _, hk⟩ := hS 0
      obtain ⟨k', hk'⟩ := (cprop k).2
      rw [← hk, hk']
      refine le_trans ?_ (hw k')
      have := hGc k'
      unfold wt; omega
    | succ e =>
      show (if c e = S then V e else ∅).card ≤ _
      split_ifs
      · refine le_trans ?_ (hw e)
        have h1 := hGc e
        have h2 := (List.toFinset_card_le ((r e).head.flatMap fun b =>
          List.ofFn (applyAtom (freshExt (r e) (h e) (nxt e)) b).args)).trans (headCard _ _)
        have h3 := (Finset.card_union_le (G e) ((r e).head.flatMap fun b =>
          List.ofFn (applyAtom (freshExt (r e) (h e) (nxt e)) b).args).toFinset)
        show (G e ∪ _).card ≤ _
        unfold wt; omega
      · simp
  · intro i j hij _
    cases j with
    | zero => omega
    | succ e =>
      constructor
      · show (if rt e then 0 else par e + 1) < e + 1
        split_ifs with hk
        · omega
        · have := (hpar e hk).1; omega
      · intro x hx
        obtain ⟨hxi, hxe⟩ := Finset.mem_inter.1 hx
        replace hxe : x ∈ (if c e = S then V e else ∅) := hxe
        by_cases hce : c e = S
        swap
        · rw [if_neg hce] at hxe; simp at hxe
        rw [if_pos hce] at hxe
        have hxlt : x < nxt e := by
          cases i with
          | zero => exact lt_of_lt_of_le (hSlt x hxi) (nmono (Nat.zero_le e))
          | succ e' =>
            replace hxi : x ∈ (if c e' = S then V e' else ∅) := hxi
            split_ifs at hxi
            · exact lt_of_lt_of_le (hVlt e' x hxi) (nmono (by omega))
            · simp at hxi
        have hxG : x ∈ G e := by
          rcases hVcase e x hxe with h1 | h1
          · exact h1
          · omega
        by_cases hk : rt e
        · simp only [if_pos hk]
          show x ∈ S
          rw [← hce, c1 e hk]; exact hxG
        · simp only [if_neg hk]
          show x ∈ (if c (par e) = S then V (par e) else ∅)
          rw [if_pos (by rw [← c2 e hk]; exact hce)]
          exact (hpar e hk).2 hxG
  · intro a ha
    rcases (hD0.mem_toFinset.1 ha).2 with h1 | ⟨e, he, hce, h1⟩
    · exact ⟨0, by omega, h1⟩
    · refine ⟨e + 1, by omega, fun x hx => ?_⟩
      show x ∈ (if c e = S then V e else ∅)
      rw [if_pos hce]
      exact hVnew e a h1 x hx

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H1

theorem OMA.solution : OMA.R_restricted_chase_termination_guarded_multihead_R1.H1 := by
  intro rs hG hD
  obtain ⟨D, hD⟩ := hD
  exact OMA.P_restricted_chase_termination_guarded_multihead_R1_H1.core rs hG D hD
