import OMAStatements.S_ltl_in_ctl_decidable

-- Reduction ltl-in-ctl-decidable.R1 of Can one decide whether an LTL formula has a CTL equivalent?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_ltl_in_ctl_decidable_R1

open OMA.S_ltl_in_ctl_decidable

/- The rank r charges each atom its binary length and each temporal
operator one layer. Boolean operations do not increase the rank.
A mask records the set of truth vectors of all subformula occurrences
along paths from one point. D i records which families of masks can
be realized together at a common rank-i type on finite systems.
T S asks for the same root valuation and agreement on the tests S.

The first two questions concern single formula pairs and fixed ranks.
The last two are local extension conjectures. They concern only inputs
with an ultimately periodic trace on the boundary of the word language.
A block of 2^k ranks corresponds in length to the number of Boolean
vectors on k subformula occurrences. Sufficiency of this window for
the proposed extensions remains part of those conjectures. -/

-- Transfer agreement for one fixed formula pair to arbitrary systems.
def H1 : Prop :=
  ∀ (φ : LTL) (ψ : CTL),
    (∀ K : Kripke, Finite K.S → ∀ s, satA K s φ ↔ evalCTL K ψ s) →
    ∀ (K : Kripke) (s : K.S), satA K s φ ↔ evalCTL K ψ s

-- Decide agreement on finite systems at a supplied rank.
def H2 : Prop :=
  let r := CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1)
  ∃ test : List Bool × ℕ → Bool, Computable test ∧
    ∀ (φ : LTL) (d : ℕ), test (encLTL φ, d) = true ↔
      ∀ (K L : Kripke), Finite K.S → Finite L.S → ∀ (s : K.S) (t : L.S),
        (∀ ψ, r ψ ≤ d → (evalCTL K ψ s ↔ evalCTL L ψ t)) →
        (satA K s φ ↔ satA L t φ)

-- Add one existential until test while retaining a finite family of earlier tests.
def H3 : Prop :=
  let r := CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1)
  let sub := LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b))
  ∀ φ : LTL,
  let Γ := sub φ
  let mask := fun (K : Kripke) (s : K.S) =>
    {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
      ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))}
  let D := fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
    ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
      ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
        ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)}
  let T := fun (S : Set CTL) => {B : Set (Set (Fin Γ.length → Prop)) |
    ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
      ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
        K.val s = L.val t ∧ ∀ ψ ∈ S, evalCTL K ψ s ↔ evalCTL L ψ t}
  let X := fun n => {u : CTL | ∃ p, r p ≤ n ∧ u = .ex p}
  let U := fun n => {u : CTL | ∃ p q, r p ≤ n ∧ r q ≤ n ∧ u = .eu p q}
  (∃ (z : ℕ → ℕ → Prop) (b t : ℕ), 0 < t ∧ b+t ≤ 2^Γ.length * 2^Γ.length ∧
    (∀ j ≥ b, z (j+t) = z j) ∧ ∀ l, ∃ u v, evalLTL φ u ∧ ¬evalLTL φ v ∧
      ∀ j < l, u j = z j ∧ v j = z j) →
  ∀ i ≥ (encLTL φ).length, let n := i + 2^Γ.length
    D i ⊆ T (X n) → ∀ S : Set CTL, S.Finite → S ⊆ U n → ∀ u ∈ U n,
      T (X n ∪ S) ⊆ T (X n ∪ insert u S)

-- Given all finite reachability tests, add one universal eventuality.
def H4 : Prop :=
  let r := CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1)
  let sub := LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b))
  ∀ φ : LTL,
  let Γ := sub φ
  let mask := fun (K : Kripke) (s : K.S) =>
    {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
      ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))}
  let D := fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
    ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
      ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
        ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)}
  let T := fun (S : Set CTL) => {B : Set (Set (Fin Γ.length → Prop)) |
    ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
      ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
        K.val s = L.val t ∧ ∀ ψ ∈ S, evalCTL K ψ s ↔ evalCTL L ψ t}
  let X := fun n => {u : CTL | ∃ p, r p ≤ n ∧ u = .ex p}
  let U := fun n => {u : CTL | ∃ p q, r p ≤ n ∧ r q ≤ n ∧ u = .eu p q}
  let F := fun n => {u : CTL | ∃ q, r q ≤ n ∧ u = .au .tt q}
  (∃ (z : ℕ → ℕ → Prop) (b t : ℕ), 0 < t ∧ b+t ≤ 2^Γ.length * 2^Γ.length ∧
    (∀ j ≥ b, z (j+t) = z j) ∧ ∀ l, ∃ u v, evalLTL φ u ∧ ¬evalLTL φ v ∧
      ∀ j < l, u j = z j ∧ v j = z j) →
  ∀ i ≥ (encLTL φ).length, let n := i + 2^Γ.length
    D i ⊆ T (X n ∪ U n) → ∀ S : Set CTL, S.Finite → S ⊆ F n → ∀ u ∈ F n,
      T (X n ∪ U n ∪ S) ⊆ T (X n ∪ U n ∪ insert u S)

lemma atomSize (n : ℕ) : n.size ≤ (encLTL (.atom n)).length := by
  have len (l : List Bool) : l.length ≤ (l.flatMap (fun b => [true,b])).length := by
    induction l <;> simp_all only [List.length_cons, List.flatMap_cons,List.length_append,
      List.length_nil,List.flatMap_nil] <;> omega
  have hh := len n.bits
  rw [Nat.size_eq_bits_len] at hh
  simp only [encLTL,encNat,List.length_append,List.length_cons,List.length_nil]
  omega

lemma untilNext (p q : LTL) (tr : ℕ → ℕ → Prop) :
    evalLTL (.until p q) tr ↔ evalLTL q tr ∨
      (evalLTL p tr ∧ evalLTL (.until p q) (fun i => tr (i+1))) := by
  simp only [evalLTL]
  constructor
  · rintro ⟨k,hk,h⟩
    cases k with
    | zero => exact .inl hk
    | succ k =>
      refine .inr ⟨h 0 (by omega), k, ?_, ?_⟩
      · simpa only [Nat.add_assoc] using hk
      · intro j hj
        simpa only [Nat.add_assoc] using h (j+1) (by omega)
  · rintro (h | ⟨hp,k,hk,h⟩)
    · exact ⟨0,h,by simp⟩
    · refine ⟨k+1, ?_, ?_⟩
      · simpa only [Nat.add_assoc] using hk
      · rintro (_|j) hj
        · exact hp
        · simpa only [Nat.add_assoc] using h j (by omega)

lemma subData
    (sub : LTL → List LTL) (hsu : sub = LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b)))
    (φ : LTL) : φ ∈ sub φ ∧ (sub φ).length ≤ (encLTL φ).length := by
  subst sub
  induction φ <;> simp_all [encLTL] <;> omega

-- A root letter and the suffix truth vector determine the whole initial vector.
lemma traceStep
    (sub : LTL → List LTL) (hsu : sub = LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b)))
    (φ : LTL) (u v : ℕ → ℕ → Prop)
    (h0 : ∀ i : ℕ, i.size ≤ (encLTL φ).length → (u 0 i ↔ v 0 i))
    (h : ∀ p ∈ sub φ, evalLTL p (fun n => u (n+1)) ↔ evalLTL p (fun n => v (n+1))) :
    ∀ p ∈ sub φ, evalLTL p u ↔ evalLTL p v := by
  have mem := fun a => (subData sub hsu a).1
  induction φ with
  | tt =>
    have e : sub .tt = [.tt] := by rw [hsu]
    simp [e,evalLTL]
  | atom n =>
    have e : sub (.atom n) = [.atom n] := by rw [hsu]
    simp [e,evalLTL,h0 n (atomSize n)]
  | not a ih =>
    have e : sub (.not a) = .not a :: sub a := by rw [hsu]
    rw [e] at h ⊢
    specialize ih (fun p hp => h0 p (by simp [encLTL]; omega)) (fun p hp => h p (List.mem_cons_of_mem _ hp))
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h'
    · rw [evalLTL, evalLTL]; exact not_congr (ih a (mem a))
    · exact ih p h'
  | next a ih =>
    have e : sub (.next a) = .next a :: sub a := by rw [hsu]
    rw [e] at h ⊢
    have ht := fun p (hp : p ∈ sub a) => h p (List.mem_cons_of_mem _ hp)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h'
    · rw [evalLTL,evalLTL]; exact ht a (mem a)
    · exact ih (fun l hl => h0 l (by simp [encLTL]; omega)) ht p h'
  | and a b i j =>
    have e : sub (.and a b) = .and a b :: (sub a ++ sub b) := by rw [hsu]
    rw [e] at h ⊢
    specialize i (fun p hp => h0 p (by simp [encLTL]; omega)) (fun p hp => h p (by simp only [List.mem_cons,List.mem_append]; exact .inr (.inl hp)))
    specialize j (fun p hp => h0 p (by simp [encLTL]; omega)) (fun p hp => h p (by simp only [List.mem_cons,List.mem_append]; exact .inr (.inr hp)))
    intro p hp
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · rw [evalLTL,evalLTL]; exact and_congr (i a (mem a)) (j b (mem b))
    · exact i p hp
    · exact j p hp
  | «until» a b i j =>
    have e : sub (.until a b) = .until a b :: (sub a ++ sub b) := by rw [hsu]
    rw [e] at h ⊢
    specialize i (fun p hp => h0 p (by simp [encLTL]; omega)) (fun p hp => h p (by simp only [List.mem_cons,List.mem_append]; exact .inr (.inl hp)))
    specialize j (fun p hp => h0 p (by simp [encLTL]; omega)) (fun p hp => h p (by simp only [List.mem_cons,List.mem_append]; exact .inr (.inr hp)))
    intro p hp
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · rw [untilNext, untilNext a b v]
      exact or_congr (j b (mem b)) (and_congr (i a (mem a)) (h _ List.mem_cons_self))
    · exact i p hp
    · exact j p hp

lemma maskSat
    (Γ : List LTL)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (hm : mask = fun (K : Kripke) (s : K.S) =>
      {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
        ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))})
    (a : LTL) (ha : a ∈ Γ) (K L : Kripke) (s : K.S) (t : L.S)
    (he : mask K s = mask L t) (h : satA K s a) : satA L t a := by
  rw [hm] at he
  intro π hp
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
  let v (i : Fin Γ.length) := evalLTL (Γ.get i) (fun n => L.val (π n))
  have hv : v ∈ mask K s := by
    rw [hm, he]
    exact ⟨π,hp,fun _ => Iff.rfl⟩
  rw [hm] at hv
  obtain ⟨ρ,hr,hv⟩ := hv
  exact (hv j).2 (h ρ hr)

lemma transfer
    (sub : LTL → List LTL) (hsu : sub = LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b)))
    (φ : LTL) (Γ : List LTL) (hΓ : Γ = sub φ)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (hm : mask = fun (K : Kripke) (s : K.S) =>
      {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
        ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))})
    (K L : Kripke) (s : K.S) (t : L.S)
    (ha : ∀ i : ℕ, i.size ≤ (encLTL φ).length → (K.val s i ↔ L.val t i))
    (h : ∀ u, K.rel s u → ∃ v, L.rel t v ∧ mask K u = mask L v) :
    mask K s ⊆ mask L t := by
  subst mask
  rintro v ⟨π,hπ,hv⟩
  obtain ⟨u, hu, he⟩ := h (π 1) (by rw [← hπ.1]; exact hπ.2 0)
  let w (i : Fin Γ.length) := evalLTL (Γ.get i) (fun n => K.val (π (n+1)))
  have hw : ∃ ρ, IsPath L u ρ ∧ ∀ j, w j ↔ evalLTL (Γ.get j) (fun i => L.val (ρ i)) := by
    have h0 : w ∈ {z : Fin Γ.length → Prop | ∃ ρ, IsPath L u ρ ∧
        ∀ j, z j ↔ evalLTL (Γ.get j) (fun i => L.val (ρ i))} := by
      dsimp only at he
      rw [← he]
      exact ⟨fun n => π (n+1), ⟨rfl, fun n => hπ.2 (n+1)⟩,fun _ => Iff.rfl⟩
    exact h0
  obtain ⟨ρ,hρ,hw⟩ := hw
  let σ : ℕ → L.S := fun n => Nat.casesOn n t ρ
  have hs : IsPath L t σ := by
    refine ⟨rfl,?_⟩
    rintro (_|n)
    · change L.rel t (ρ 0)
      rw [hρ.1]
      exact hu
    · exact hρ.2 n
  refine ⟨σ,hs, fun j => (hv j).trans ?_⟩
  apply traceStep sub hsu φ (fun n => K.val (π n)) (fun n => L.val (σ n))
  · simpa only [hπ.1,hs.1] using ha
  · intro p hp
    rw [← hΓ] at hp
    obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hp
    exact hw l
  · rw [← hΓ]
    exact List.get_mem _ _

lemma pathImage
    (M N : Kripke) (e : M.S → N.S)
    (es : ∀ u v, N.rel (e u) v ↔ ∃ t, M.rel u t ∧ e t = v)
    (s : M.S) (π : ℕ → M.S) (h : IsPath M s π) :
    IsPath N (e s) (fun n => e (π n)) :=
  ⟨congrArg e h.1,fun n => (es _ _).mpr ⟨_,h.2 n,rfl⟩⟩

lemma pathLift
    (M N : Kripke) (e : M.S → N.S)
    (es : ∀ u v, N.rel (e u) v ↔ ∃ t, M.rel u t ∧ e t = v)
    (s : M.S) (π : ℕ → N.S) (h : IsPath N (e s) π) :
    ∃ ρ, IsPath M s ρ ∧ ∀ n, e (ρ n) = π n := by
  let X (n : ℕ) := {t : M.S // e t = π n}
  have step : ∀ (n : ℕ) (a : X n), ∃ b : X (n+1), M.rel a.val b.val := by
    intro n a
    obtain ⟨t,ht,he⟩ := (es a.val (π (n+1))).mp (by rw [a.property]; exact h.2 n)
    exact ⟨⟨t,he⟩,ht⟩
  choose f hf using step
  let u : (n : ℕ) → X n := Nat.rec (motive := X) ⟨s,h.1.symm⟩ f
  exact ⟨fun n => (u n).val, ⟨rfl,fun n => hf n (u n)⟩,fun n => (u n).property⟩

lemma maskImage
    (Γ : List LTL)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (hm : mask = fun (K : Kripke) (s : K.S) =>
      {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
        ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))})
    (M N : Kripke) (e : M.S → N.S)
    (es : ∀ u v, N.rel (e u) v ↔ ∃ t, M.rel u t ∧ e t = v)
    (ev : ∀ u, N.val (e u) = M.val u)
    (s : M.S) : mask N (e s) = mask M s := by
  rw [hm]
  ext w
  constructor
  · rintro ⟨π,hπ,hv⟩
    obtain ⟨ρ,hρ,he⟩ := pathLift M N e es s π hπ
    refine ⟨ρ,hρ,fun i => ?_⟩
    simpa only [← he, ev] using hv i
  · rintro ⟨π,hπ,hv⟩
    exact ⟨_,pathImage M N e es s π hπ,fun i => by simpa only [ev] using hv i⟩

lemma ctlImage
    (M N : Kripke) (e : M.S → N.S)
    (es : ∀ u v, N.rel (e u) v ↔ ∃ t, M.rel u t ∧ e t = v)
    (ev : ∀ u, N.val (e u) = M.val u)
    (p : CTL) (s : M.S) : evalCTL N p (e s) ↔ evalCTL M p s := by
  induction p generalizing s with
  | tt => simp [evalCTL]
  | atom p => simp [evalCTL,ev]
  | not p i => simp [evalCTL,i]
  | and p q i j => simp [evalCTL,i,j]
  | ex p i =>
    simp only [evalCTL]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨u,hu,rfl⟩ := (es _ _).mp hv
      exact ⟨_,hu,(i _).mp h⟩
    · rintro ⟨v,hv,h⟩
      exact ⟨_, (es _ _).mpr ⟨_,hv,rfl⟩, (i _).mpr h⟩
  | eu p q i j =>
    simp only [evalCTL]
    constructor
    · rintro ⟨π,hπ,h⟩
      obtain ⟨ρ,hρ,he⟩ := pathLift M N e es s π hπ
      exact ⟨ρ,hρ,by simpa only [← he,i,j] using h⟩
    · rintro ⟨π,hπ,h⟩
      exact ⟨_,pathImage M N e es s π hπ,by simpa only [i,j] using h⟩
  | au p q i j =>
    simp only [evalCTL]
    constructor
    · intro h π hπ
      simpa only [i,j] using h _ (pathImage M N e es s π hπ)
    · intro h π hπ
      obtain ⟨ρ,hρ,he⟩ := pathLift M N e es s π hπ
      simpa only [← he,i,j] using h ρ hρ

-- Add a fresh root above disjoint copies. Every original point keeps its theory.
lemma graft
    (Γ : List LTL)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (hm : mask = fun (K : Kripke) (s : K.S) =>
      {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
        ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))})
    {ι : Type} [Finite ι] [Nonempty ι] (v : ℕ → Prop)
    (K : ι → Kripke) (s : ∀ i, (K i).S) (hf : ∀ i, Finite (K i).S) :
    ∃ P : Kripke, Finite P.S ∧ ∃ t : P.S, P.val t = v ∧
      (∀ a, P.rel t a → ∃ i, mask P a = mask (K i) (s i)) ∧
      (∀ i, ∃ a, P.rel t a ∧ mask P a = mask (K i) (s i)) ∧
      (∀ ψ, evalCTL P (.ex ψ) t ↔ ∃ i, evalCTL (K i) ψ (s i)) := by
  let X := Option ((i : ι) × (K i).S)
  let inj (i : ι) (u : (K i).S) : X := some ⟨i,u⟩
  let R (x y : X) : Prop := match x with
    | none => ∃ i, inj i (s i) = y
    | some ⟨i,u⟩ => ∃ t, (K i).rel u t ∧ inj i t = y
  let V (x : X) : ℕ → Prop := match x with
    | none => v
    | some ⟨i,u⟩ => (K i).val u
  have tot : ∀ x, ∃ y, R x y := by
    rintro (_ | ⟨i,u⟩)
    · obtain ⟨j⟩ := ‹Nonempty ι›
      exact ⟨_,j,rfl⟩
    · obtain ⟨t,ht⟩ := (K i).total u
      exact ⟨_,t,ht,rfl⟩
  let P : Kripke := ⟨X,R,tot,V⟩
  let _ : ∀ i, Finite (K i).S := hf
  have hp : Finite P.S := by change Finite (Option ((i : ι) × (K i).S)); infer_instance
  have mi (i) : mask P (inj i (s i)) = mask (K i) (s i) :=
    maskImage Γ mask hm (K i) P (inj i) (fun _ _ => Iff.rfl) (fun _ => rfl) _
  have ci (i) (p) : evalCTL P p (inj i (s i)) ↔ evalCTL (K i) p (s i) :=
    ctlImage (K i) P (inj i) (fun _ _ => Iff.rfl) (fun _ => rfl) _ _
  refine ⟨P,hp,none,rfl,?_,?_,?_⟩
  · rintro a ⟨i,rfl⟩
    exact ⟨i,mi i⟩
  · exact fun i => ⟨_,⟨i,rfl⟩,mi i⟩
  · intro ψ
    rw [evalCTL]
    constructor
    · rintro ⟨a,⟨i,rfl⟩,ha⟩
      exact ⟨i,(ci i ψ).mp ha⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,⟨i,rfl⟩,(ci i ψ).mpr hi⟩

-- A missing match has a finite distinguishing conjunction on a finite system.
lemma matchChild
    (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (n : ℕ) (K L : Kripke) (hl : Finite L.S) (s : K.S) (t : L.S)
    (eqv : ∀ ψ, r ψ ≤ n+1 → (evalCTL K ψ s ↔ evalCTL L ψ t))
    (u : K.S) (hu : K.rel s u) :
    ∃ v, L.rel t v ∧ ∀ ψ, r ψ ≤ n → (evalCTL K ψ u ↔ evalCTL L ψ v) := by
  classical
  by_contra fail
  have cut (v : L.S) (hv : L.rel t v) :
      ∃ ψ, r ψ ≤ n ∧ evalCTL K ψ u ∧ ¬ evalCTL L ψ v := by
    have no : ¬ ∀ ψ, r ψ ≤ n → (evalCTL K ψ u ↔ evalCTL L ψ v) :=
      fun h => fail ⟨v,hv,h⟩
    obtain ⟨ψ,he⟩ := not_forall.mp no
    obtain ⟨le,ne⟩ := Classical.not_imp.mp he
    by_cases a : evalCTL K ψ u
    · exact ⟨ψ,le,a,fun b => ne ⟨fun _ => b,fun _ => a⟩⟩
    · have b : evalCTL L ψ v := by
        by_contra nb
        exact ne ⟨fun h => (a h).elim,fun h => (nb h).elim⟩
      have hnot : r (.not ψ) = r ψ := by rw [hr]
      exact ⟨.not ψ,hnot ▸ le,by simpa only [evalCTL] using a,by simp [evalCTL,b]⟩
  have combine (S : Set L.S) (hs : S.Finite) (h : ∀ v ∈ S, L.rel t v) :
      ∃ ψ, r ψ ≤ n ∧ evalCTL K ψ u ∧ ∀ v ∈ S, ¬ evalCTL L ψ v := by
    induction S,hs using Set.Finite.induction_on with
    | empty => exact ⟨.tt, by rw [hr]; exact Nat.zero_le _, by simp [evalCTL]⟩
    | @insert a S _ _ ih =>
      obtain ⟨ψ,e,x,y⟩ := cut a (h _ (.inl rfl))
      obtain ⟨χ,f,w,z⟩ := ih (fun v hv => h v (.inr hv))
      refine ⟨.and ψ χ, ?_, by simp [evalCTL,x,w], ?_⟩
      · rw [hr] at e f ⊢
        exact max_le e f
      · rintro v (rfl | hv)
        · simp [evalCTL,y]
        · simp [evalCTL,z v hv]
  obtain ⟨ψ,e,x,y⟩ := combine {v | L.rel t v} (Set.toFinite _) (fun _ h => h)
  have he : r (.ex ψ) ≤ n+1 := by rw [hr] at e ⊢; exact Nat.succ_le_succ e
  have ht := (eqv _ he).mp (by rw [evalCTL]; exact ⟨u,hu,x⟩)
  rw [evalCTL] at ht
  obtain ⟨v,hv,a⟩ := ht
  exact y v hv a

lemma trimAtoms (φ : LTL) (u v : ℕ → ℕ → Prop)
    (he : ∀ n (p : ℕ), p.size ≤ (encLTL φ).length → (u n p ↔ v n p)) :
    evalLTL φ u ↔ evalLTL φ v := by
  induction φ generalizing u v with
  | tt => simp [evalLTL]
  | atom p =>
    simpa only [evalLTL] using he 0 p (atomSize p)
  | not p i =>
    rw [evalLTL,evalLTL]
    exact not_congr (i u v (fun n a ha => he n a (by simp [encLTL]; omega)))
  | and p q i j =>
    rw [evalLTL,evalLTL]
    exact and_congr (i u v (fun n a ha => he n a (by simp [encLTL]; omega)))
      (j u v (fun n a ha => he n a (by simp [encLTL]; omega)))
  | next p i =>
    rw [evalLTL,evalLTL]
    exact i _ _ (fun n a ha => he (n+1) a (by simp [encLTL]; omega))
  | «until» p q i j =>
    simp only [evalLTL]
    apply exists_congr
    intro k
    apply and_congr (j _ _ (fun n a ha => he (n+k) a (by simp [encLTL]; omega)))
    apply forall_congr'
    intro l
    apply forall_congr'
    intro _
    exact i _ _ (fun n a ha => he (n+l) a (by simp [encLTL]; omega))

lemma prefixMatch
    (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (m l : ℕ) (K L : Kripke) (hl : Finite L.S) (s : K.S) (t : L.S)
    (eqv : ∀ ψ, r ψ ≤ m+l → (evalCTL K ψ s ↔ evalCTL L ψ t))
    (π : ℕ → K.S) (hp : IsPath K s π) :
    ∃ ρ, IsPath L t ρ ∧ ∀ i < l, ∀ p : ℕ, p.size ≤ m →
      (K.val (π i) p ↔ L.val (ρ i) p) := by
  induction l generalizing s t π with
  | zero =>
    choose g hg using L.total
    let y : ℕ → L.S := Nat.rec t (fun _ => g)
    exact ⟨y,⟨rfl,fun n => hg (y n)⟩,by simp⟩
  | succ l ih =>
    have e : K.rel s (π 1) := by rw [← hp.1]; exact hp.2 0
    obtain ⟨v,ev,hv⟩ := matchChild r hr (m+l) K L hl s t eqv _ e
    obtain ⟨ρ,hρ,h⟩ := ih (π 1) v hv (fun i => π (i+1)) ⟨rfl,fun i => hp.2 (i+1)⟩
    let σ : ℕ → L.S := fun n => Nat.casesOn n t ρ
    have hs : IsPath L t σ := by
      refine ⟨rfl,?_⟩
      rintro (_|i)
      · change L.rel t (ρ 0)
        rw [hρ.1]
        exact ev
      · exact hρ.2 i
    refine ⟨σ,hs,?_⟩
    rintro (_|i) hi p hle
    · have le : r (.atom p) ≤ m+l.succ := by rw [hr]; exact hle.trans (Nat.le_add_right _ _)
      rw [hp.1,hs.1]
      simpa only [evalCTL] using eqv _ le
    · exact h i (by omega) p hle

-- Insert another copy of a block with equal endpoint vectors, then work backwards.
lemma repeatBlock
    (sub : LTL → List LTL) (hsu : sub = LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b)))
    (φ : LTL)
    (u z : ℕ → ℕ → Prop) (b t : ℕ) (ht : 0 < t)
    (hz : ∀ j ≥ b, z (j+t) = z j) (hz0 : ∀ j < b+t, u j = z j)
    (he : ∀ p ∈ sub φ, evalLTL p (fun i => u (i+b)) ↔ evalLTL p (fun i => u (i+(b+t)))) :
    ∀ l, ∃ y, (evalLTL φ y ↔ evalLTL φ u) ∧ ∀ j < l, y j = z j := by
  let R (y : ℕ → ℕ → Prop) (j : ℕ) := ∀ p ∈ sub φ,
    evalLTL p (fun i => y (i+j)) ↔ evalLTL p (fun i => u (i+j))
  suffices aux : ∀ l, ∃ y, (∀ j ≤ b, R y j) ∧ ∀ j < l, y j = z j by
    intro l
    obtain ⟨y,hy,hy'⟩ := aux l
    exact ⟨y,hy 0 (Nat.zero_le _) φ (subData sub hsu φ).1,hy'⟩
  intro l
  induction l with
  | zero => exact ⟨u,fun _ _ _ _ => Iff.rfl,by simp⟩
  | succ l ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    let w (n : ℕ) := if n < b+t then u n else y (n-t)
    have top : R w (b+t) := by
      have hw : (fun n => w (n+(b+t))) = (fun n => y (n+b)) := by
        funext n
        dsimp [w]
        rw [if_neg (by omega),show n+(b+t)-t = n+b by omega]
      intro p hp
      rw [hw]
      exact (hy b le_rfl p hp).trans (he p hp)
    have descend (j : ℕ) (hj : j < b+t) (next : R w (j+1)) : R w j := by
      apply traceStep sub hsu φ (fun i => w (i+j)) (fun i => u (i+j))
      · intro p _
        simp [w,hj]
      · intro p hp
        have add (i : ℕ) : i+1+j = i+(j+1) := by omega
        simp only [add]
        exact next p hp
    have all (k : ℕ) (hk : k ≤ b+t) : R w (b+t-k) := by
      induction k with
      | zero => exact top
      | succ k ih =>
        apply descend _ (by omega)
        rw [show b+t-k.succ+1 = b+t-k by omega]
        exact ih (by omega)
    refine ⟨w,?_,?_⟩
    · intro j hj
      simpa only [show b+t-(b+t-j) = j by omega] using all (b+t-j) (by omega)
    · intro j hj
      dsimp only [w]
      split
      · exact hz0 _ (by omega)
      · rw [hy' (j-t) (by omega)]
        exact (hz (j-t) (by omega)).symm.trans (congrArg z (show j-t+t = j by omega))

-- Two synchronous runs must repeat a pair of truth vectors in the common prefix.
lemma boundaryOfPair
    (sub : LTL → List LTL) (hsu : sub = LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b)))
    (φ : LTL) (Γ : List LTL) (hΓ : Γ = sub φ)
    (u v : ℕ → ℕ → Prop) (hu : evalLTL φ u) (hv : ¬ evalLTL φ v)
    (agree : ∀ j < 2^Γ.length * 2^Γ.length, u j = v j) :
    (∃ (z : ℕ → ℕ → Prop) (b t : ℕ), 0 < t ∧ b+t ≤ 2^Γ.length * 2^Γ.length ∧
    (∀ j ≥ b, z (j+t) = z j) ∧ ∀ l, ∃ u v, evalLTL φ u ∧ ¬evalLTL φ v ∧
      ∀ j < l, u j = z j ∧ v j = z j) := by
  classical
  let N := 2^Γ.length * 2^Γ.length
  let color (y : ℕ → ℕ → Prop) (k : ℕ) (p : Fin Γ.length) :=
    evalLTL (Γ.get p) (fun i => y (i+k))
  let code (i : Fin (N+1)) := (color u i.val,color v i.val)
  have small : Fintype.card ((Fin Γ.length → Prop) × (Fin Γ.length → Prop)) <
      Fintype.card (Fin (N+1)) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_prop,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _
  have ord : ∃ b j, b < j ∧ j ≤ N ∧ color u b = color u j ∧ color v b = color v j := by
    obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code small
    obtain ⟨e1,e2⟩ := Prod.mk.inj eq
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨x,y,h,Nat.le_of_lt_succ y.isLt,e1,e2⟩
    · exact ⟨y,x,h,Nat.le_of_lt_succ x.isLt,e1.symm,e2.symm⟩
  obtain ⟨b,j,hb,hj,hu',hv'⟩ := ord
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb.le
  have ht : 0 < t := by omega
  let z (i : ℕ) := if i < b then u i else u (b+(i-b)%t)
  have hp (i) (hi : i ≥ b) : z (i+t) = z i := by
    simp only [z,if_neg (by omega : ¬i+t < b),if_neg (by omega : ¬i < b)]
    rw [show i+t-b = i-b+t by omega, Nat.add_mod_right]
  have h0 (i) (hi : i < b+t) : u i = z i := by
    dsimp only [z]
    split
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega : i-b < t), show b+(i-b) = i by omega]
  have same (w) (e : color w b = color w (b+t)) (p) (mem : p ∈ sub φ) :
      evalLTL p (fun i => w (i+b)) ↔ evalLTL p (fun i => w (i+(b+t))) := by
    rw [← hΓ] at mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact Iff.of_eq (congrFun e i)
  refine ⟨z,b,t,ht,hj,hp,fun l => ?_⟩
  obtain ⟨x,hx,hx'⟩ := repeatBlock sub hsu φ u z b t ht hp h0 (same u hu') l
  obtain ⟨y,hy,hy'⟩ := repeatBlock sub hsu φ v z b t ht hp
    (fun i hi => (agree i (hi.trans_le hj)).symm.trans (h0 i hi)) (same v hv') l
  exact ⟨x,y,hx.mpr hu,mt hy.mp hv,fun i hi => ⟨hx' i hi,hy' i hi⟩⟩

-- Long rank agreement with opposite answers forces a periodic boundary witness.
lemma boundaryOfGap
    (sub : LTL → List LTL) (hsu : sub = LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b)))
    (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (φ : LTL) (Γ : List LTL) (hΓ : Γ = sub φ)
    (K L : Kripke) (hk : Finite K.S) (s : K.S) (t : L.S)
    (hs : satA K s φ) (ht : ¬ satA L t φ)
    (he : let m := (encLTL φ).length
          ∀ ψ, r ψ ≤ m + 2^(2^(2^m)) * 2^m → (evalCTL K ψ s ↔ evalCTL L ψ t)) :
    (∃ (z : ℕ → ℕ → Prop) (b t : ℕ), 0 < t ∧ b+t ≤ 2^Γ.length * 2^Γ.length ∧
    (∀ j ≥ b, z (j+t) = z j) ∧ ∀ l, ∃ u v, evalLTL φ u ∧ ¬evalLTL φ v ∧
      ∀ j < l, u j = z j ∧ v j = z j) := by
  classical
  let m := (encLTL φ).length
  let l := 2^Γ.length * 2^Γ.length
  have le : Γ.length ≤ m := hΓ ▸ (subData sub hsu φ).2
  have cap : l ≤ 2^(2^(2^m)) * 2^m := by
    have a : m ≤ 2^(2^m) := Nat.le_trans Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (le.trans a))
      (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  unfold satA at ht
  obtain ⟨π,hp⟩ := not_forall.mp ht
  obtain ⟨hp,hb⟩ := Classical.not_imp.mp hp
  obtain ⟨ρ,hρ,h⟩ := prefixMatch r hr m l L K hk t s
    (fun p hle => (he p (hle.trans (Nat.add_le_add_left cap _))).symm) π hp
  let u (i : ℕ) := K.val (ρ i)
  let v (i : ℕ) := if i < l then u i else L.val (π i)
  have e : evalLTL φ v ↔ evalLTL φ (fun i => L.val (π i)) := by
    apply trimAtoms
    intro i p hsize
    dsimp only [v]
    split
    · exact (h i (by assumption) p hsize).symm
    · rfl
  exact boundaryOfPair sub hsu φ Γ hΓ u v (hs ρ hρ) (mt e.mp hb)
    (fun j hj => (if_pos hj).symm)

lemma tableMono
    (r : CTL → ℕ)
    (Γ : List LTL)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (D : ℕ → Set (Set (Set (Fin Γ.length → Prop))))
    (hd : D = fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)}) : Antitone D := by
  subst D
  intro i j le B
  rintro ⟨K,hk,s,h⟩
  refine ⟨K,hk,s,fun a ha => ?_⟩
  obtain ⟨L,hl,t,hv,hp⟩ := h a ha
  exact ⟨L,hl,t,hv,fun ψ hψ => hp ψ (hψ.trans le)⟩

-- Collect all masks for each successor type. Upgrade an entire collection at once.
-- Graft one copy for each matching pair so that both projections are onto.
lemma liftEX
    (sub : LTL → List LTL) (hsu : sub = LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b)))
    (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (φ : LTL) (Γ : List LTL) (hΓ : Γ = sub φ)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (hm : mask = fun (K : Kripke) (s : K.S) =>
      {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
        ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))})
    (D : ℕ → Set (Set (Set (Fin Γ.length → Prop))))
    (hd : D = fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)})
    (T : Set CTL → Set (Set (Set (Fin Γ.length → Prop))))
    (ht : T = fun (S : Set CTL) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          K.val s = L.val t ∧ ∀ ψ ∈ S, evalCTL K ψ s ↔ evalCTL L ψ t})
    (X : ℕ → Set CTL)
    (hx : X = fun n => {u : CTL | ∃ p, r p ≤ n ∧ u = .ex p})
    (n : ℕ) (len : (encLTL φ).length ≤ n+1) (h : D n ⊆ D (n+1)) : D (n+1) ⊆ T (X (n+1)) := by
  classical
  subst D T X
  rintro B ⟨K,hk,s,hs⟩
  let R (u : K.S) (L : Kripke) (v : L.S) :=
    ∀ ψ, r ψ ≤ n → (evalCTL K ψ u ↔ evalCTL L ψ v)
  let Y (u : K.S) := {a | ∃ L : Kripke, Finite L.S ∧ ∃ v, mask L v = a ∧ R u L v}
  have upgrade (u : K.S) : ∃ G : Kripke, ∃ x : G.S, ∀ a ∈ Y u,
      ∃ P : Kripke, Finite P.S ∧ ∃ v, mask P v = a ∧
        ∀ ψ, r ψ ≤ n+1 → (evalCTL G ψ x ↔ evalCTL P ψ v) := by
    obtain ⟨G,_,x,hx⟩ := h (show Y u ∈ _ from ⟨K,hk,u,fun _ ha => ha⟩)
    exact ⟨G,x,hx⟩
  choose G x hx using upgrade
  let f (ψ : CTL) := ∃ u, K.rel s u ∧ evalCTL (G u) ψ (x u)
  suffices hh : ∀ a ∈ B, ∃ L : Kripke, Finite L.S ∧ ∃ t,
      mask L t = a ∧ K.val s = L.val t ∧
      ∀ ψ, r ψ ≤ n+1 → (f ψ ↔ evalCTL L (.ex ψ) t) by
    by_cases hb : B.Nonempty
    · obtain ⟨b,hb⟩ := hb
      obtain ⟨Y,hy,y,_,zy,ey⟩ := hh b hb
      refine ⟨Y,hy,y,fun a ha => ?_⟩
      obtain ⟨L,hl,t,mt,zt,et⟩ := hh a ha
      refine ⟨L,hl,t,mt,zy.symm.trans zt,?_⟩
      rintro _ ⟨p,hp,rfl⟩
      exact (ey _ hp).symm.trans (et _ hp)
    · exact ⟨K,hk,s,fun a ha => (hb ⟨a,ha⟩).elim⟩
  intro a ha
  obtain ⟨L,hl,t,ht,he⟩ := hs a ha
  let I := {b : K.S × L.S // K.rel s b.1 ∧ L.rel t b.2 ∧ R b.1 L b.2}
  let left (i : I) := i.val.1
  let right (i : I) := i.val.2
  have ontoL (u) (hu : K.rel s u) : ∃ i : I, left i = u := by
    obtain ⟨v,hv,hv'⟩ := matchChild r hr n K L hl s t he u hu
    exact ⟨⟨(u,v),hu,hv,hv'⟩,rfl⟩
  have ontoR (v) (hv : L.rel t v) : ∃ i : I, right i = v := by
    obtain ⟨u,hu,hu'⟩ := matchChild r hr n L K hk t s (fun p hp => (he p hp).symm) v hv
    exact ⟨⟨(u,v),hu,hv,fun p hp => (hu' p hp).symm⟩,rfl⟩
  have : Nonempty I := by
    obtain ⟨u,hu⟩ := K.total s
    exact (ontoL u hu).nonempty
  have hx' (i : I) := hx (left i) (mask L (right i)) ⟨L,hl,right i,rfl,i.property.2.2⟩
  choose P hp v hv hv' using hx'
  obtain ⟨T,hf,w,hw,fw,bw,ex⟩ := graft Γ mask hm (K.val s) P v hp
  have hvw (p : ℕ) (hp : p.size ≤ (encLTL φ).length) : T.val w p ↔ L.val t p := by
    have le : r (.atom p) ≤ n+1 := by rw [hr]; exact hp.trans len
    rw [hw]
    simpa only [evalCTL] using he (.atom p) le
  refine ⟨T,hf,w,?_,hw.symm,?_⟩
  · rw [← ht]
    apply Set.Subset.antisymm
    · apply transfer sub hsu φ Γ hΓ mask hm _ _ _ _ hvw
      intro z hz
      obtain ⟨i,hi⟩ := fw z hz
      exact ⟨right i,i.property.2.1,hi.trans (hv i)⟩
    · apply transfer sub hsu φ Γ hΓ mask hm _ _ _ _ (fun p h' => (hvw p h').symm)
      intro z hz
      obtain ⟨i,rfl⟩ := ontoR z hz
      obtain ⟨y,hy,hy'⟩ := bw i
      exact ⟨y,hy, (hy'.trans (hv i)).symm⟩
  · intro ψ hψ
    rw [ex]
    constructor
    · rintro ⟨u,hu,hg⟩
      obtain ⟨i,rfl⟩ := ontoL u hu
      exact ⟨i,(hv' i ψ hψ).mp hg⟩
    · rintro ⟨i,hi⟩
      exact ⟨left i,i.property.1,(hv' i ψ hψ).mpr hi⟩
lemma finiteByTests {X : Type 1} (T U : Set (X → Prop)) (ht : T.Finite)
    (h : ∀ f ∈ U, ∀ x y, (∀ p ∈ T, p x ↔ p y) → (f x ↔ f y)) : U.Finite := by
  classical
  let := ht.fintype
  let v (x : X) (p : T) := p.val x
  refine (Set.finite_range (fun b : (T → Prop) → Prop => fun x => b (v x))).subset ?_
  intro f hf
  refine ⟨fun z => ∃ y, v y = z ∧ f y, ?_⟩
  funext x
  apply propext
  constructor
  · rintro ⟨y, hy, fy⟩
    exact (h f hf y x (fun p hp => Iff.of_eq (congrFun hy ⟨p, hp⟩))).mp fy
  · exact fun fx => ⟨x, rfl, fx⟩

lemma powTwo : Primrec (fun n : ℕ => 2 ^ n : ℕ → ℕ) := by
  have h : Primrec₂ (fun (_ b : ℕ) => b * 2) :=
    Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)
  convert Primrec.nat_rec₁ 1 h using 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]

-- The Boolean closure of finitely many observations has finite semantic range.
lemma finiteObservations (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (d : ℕ) : {p : ((K : Kripke) × K.S) → Prop |
      ∃ ψ, r ψ ≤ d ∧ p = fun x => evalCTL x.1 ψ x.2}.Finite := by
  classical
  let X := ((K : Kripke) × K.S)
  let E (ψ : CTL) (x : X) := evalCTL x.1 ψ x.2
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let S : Set (X → Prop) := {p | ∃ ψ, r ψ < d ∧ p = E ψ}
    have hs : S.Finite := by
      cases d with
      | zero =>
        have h0 : S = ∅ := by ext p; simp [S]
        rw [h0]
        exact Set.finite_empty
      | succ k =>
        exact (ih k (Nat.lt_succ_self _)).subset (by
          rintro f ⟨ψ, hψ, rfl⟩
          exact ⟨ψ, Nat.le_of_lt_succ hψ, rfl⟩)
    let A (i : ℕ) (x : X) := x.1.val x.2 i
    let N (p : X → Prop) (x : X) := ∃ s, x.1.rel x.2 s ∧ p ⟨x.1,s⟩
    let U (p q : X → Prop) (K : Kripke) (π : ℕ → K.S) :=
      ∃ k : ℕ, q ⟨K, π k⟩ ∧ ∀ j : ℕ, j < k → p ⟨K, π j⟩
    let EU (p q : X → Prop) (x : X) := ∃ π, IsPath x.1 x.2 π ∧ U p q x.1 π
    let AU (p q : X → Prop) (x : X) := ∀ π, IsPath x.1 x.2 π → U p q x.1 π
    let T := A '' Set.Iio (2^d) ∪ N '' S ∪ Set.image2 EU S S ∪ Set.image2 AU S S
    have ht : T.Finite :=
      ((((Set.finite_Iio _).image A).union (hs.image N)).union
        (hs.image2 EU hs)).union (hs.image2 AU hs)
    apply finiteByTests T _ ht
    rintro f ⟨ψ,hψ,rfl⟩ x y he
    induction ψ with
    | tt => simp [evalCTL]
    | atom i =>
      rw [hr] at hψ
      change Nat.size i ≤ d at hψ
      simp only [evalCTL]
      exact he (A i) (.inl (.inl (.inl ⟨i, Nat.size_le.mp hψ, rfl⟩)))
    | not a ha =>
      have le : r a ≤ d := by rw [hr] at hψ ⊢; exact hψ
      simp only [evalCTL, ha le]
    | and a b ha hb =>
      have le : max (r a) (r b) ≤ d := by rw [hr] at hψ ⊢; exact hψ
      obtain ⟨h1,h2⟩ := max_le_iff.mp le
      simp only [evalCTL, ha h1, hb h2]
    | ex a _ =>
      have le : r a < d := by rw [hr] at hψ ⊢; exact hψ
      simp only [evalCTL]
      exact he (N (E a)) (.inl (.inl (.inr ⟨_, ⟨a,le,rfl⟩, rfl⟩)))
    | eu a b _ _ =>
      have le : max (r a) (r b) < d := by rw [hr] at hψ ⊢; exact hψ
      obtain ⟨h1,h2⟩ := max_lt_iff.mp le
      simp only [evalCTL]
      exact he (EU (E a) (E b)) (.inl (.inr ⟨_,⟨a,h1,rfl⟩,_,⟨b,h2,rfl⟩,rfl⟩))
    | au a b _ _ =>
      have le : max (r a) (r b) < d := by rw [hr] at hψ ⊢; exact hψ
      obtain ⟨h1,h2⟩ := max_lt_iff.mp le
      simp only [evalCTL]
      exact he (AU (E a) (E b)) (.inr ⟨_,⟨a,h1,rfl⟩,_,⟨b,h2,rfl⟩,rfl⟩)

lemma allTests (S : Set (((K : Kripke) × K.S) → Prop)) (hs : S.Finite)
    (h : ∀ p ∈ S, ∃ ψ, ∀ x, p x ↔ evalCTL x.1 ψ x.2) :
    ∃ ψ, ∀ x : ((K : Kripke) × K.S), (∀ p ∈ S, p x) ↔ evalCTL x.1 ψ x.2 := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨.tt, by simp [evalCTL]⟩
  | @insert a S _ _ ih =>
    obtain ⟨ψ,hψ⟩ := h a (Set.mem_insert _ _)
    obtain ⟨χ,hχ⟩ := ih (fun p hp => h p (Set.mem_insert_of_mem _ hp))
    refine ⟨.and ψ χ, fun x => ?_⟩
    rw [evalCTL, ← hψ x, ← hχ x]
    constructor
    · exact fun g => ⟨g a (.inl rfl), fun p hp => g p (.inr hp)⟩
    · rintro ⟨h1,h2⟩ p (rfl | hp)
      · exact h1
      · exact h2 p hp

-- Forbid the finitely many truth patterns realized at bad finite points.
lemma finiteSeparator (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1)) (φ : LTL) (d : ℕ)
    (h : ∀ (K L : Kripke), Finite K.S → Finite L.S → ∀ (s : K.S) (t : L.S),
      (∀ ψ, r ψ ≤ d → (evalCTL K ψ s ↔ evalCTL L ψ t)) →
      (satA K s φ ↔ satA L t φ)) :
    ∃ ψ, ∀ K : Kripke, Finite K.S → ∀ s, satA K s φ ↔ evalCTL K ψ s := by
  classical
  let X := ((K : Kripke) × K.S)
  let good (x : X) := satA x.1 x.2 φ
  let S : Set (X → Prop) := {p | ∃ ψ, r ψ ≤ d ∧ p = fun x => evalCTL x.1 ψ x.2}
  have hs : S.Finite := finiteObservations r hr d
  let neg (p : X → Prop) (x : X) := ¬ p x
  let T := S ∪ neg '' S
  have ht : T.Finite := hs.union (hs.image neg)
  have rep : ∀ p ∈ T, ∃ ψ, ∀ x, p x ↔ evalCTL x.1 ψ x.2 := by
    rintro p (⟨ψ,_,rfl⟩ | ⟨_, ⟨ψ,_,rfl⟩, rfl⟩)
    · exact ⟨ψ, fun _ => Iff.rfl⟩
    · exact ⟨.not ψ, fun _ => by simp [neg, evalCTL]⟩
  let typ (x : X) := {p ∈ T | p x}
  let bad := {x : X | Finite x.1.S ∧ ¬ good x}
  have hf : (typ '' bad).Finite := ht.powerset.subset (by
    rintro _ ⟨y,_,rfl⟩ p hp
    exact hp.1)
  let avoid (B : Set (X → Prop)) (x : X) := ¬ ∀ p ∈ B, p x
  have ha : ∀ p ∈ avoid '' (typ '' bad), ∃ ψ, ∀ x, p x ↔ evalCTL x.1 ψ x.2 := by
    rintro _ ⟨_, ⟨y,_,rfl⟩, rfl⟩
    have sub : typ y ⊆ T := fun _ hp => hp.1
    obtain ⟨ψ,hψ⟩ := allTests (typ y) (ht.subset sub) (fun p hp => rep p (sub hp))
    exact ⟨.not ψ, fun x => by rw [evalCTL]; exact not_congr (hψ x)⟩
  obtain ⟨ψ,hψ⟩ := allTests _ (hf.image avoid) ha
  refine ⟨ψ, fun K hK s => ?_⟩
  let x : X := ⟨K,s⟩
  change good x ↔ evalCTL x.1 ψ x.2
  rw [← hψ x]
  constructor
  · rintro hx _ ⟨_, ⟨y,⟨hL,hy⟩,rfl⟩,rfl⟩ hall
    apply hy
    apply (h _ _ hK hL x.2 y.2 ?_).mp hx
    intro χ hχ
    let p (u : X) := evalCTL u.1 χ u.2
    have hp : p ∈ S := ⟨χ, hχ, rfl⟩
    change p x ↔ p y
    constructor
    · intro px
      by_contra npy
      exact hall (neg p) ⟨.inr ⟨p,hp,rfl⟩,npy⟩ px
    · exact fun py => hall p ⟨.inl hp,py⟩
  · intro hall
    by_contra hx
    exact hall (avoid (typ x)) ⟨_,⟨x,⟨hK,hx⟩,rfl⟩,rfl⟩ (fun _ hp => hp.2)

-- Choose finitely many semantic representatives and add them one at a time.
lemma saturate
    (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (Γ : List LTL)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (T : Set CTL → Set (Set (Set (Fin Γ.length → Prop))))
    (ht : T = fun (S : Set CTL) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          K.val s = L.val t ∧ ∀ ψ ∈ S, evalCTL K ψ s ↔ evalCTL L ψ t})
    (E Q : Set CTL) (n : ℕ) (small : ∀ p ∈ Q, r p ≤ n)
    (step : ∀ S : Set CTL, S.Finite → S ⊆ Q → ∀ u ∈ Q,
      T (E ∪ S) ⊆ T (E ∪ insert u S)) : T E ⊆ T (E ∪ Q) := by
  classical
  have fin (S : Set CTL) (hs : S.Finite) (sub : S ⊆ Q) : T E ⊆ T (E ∪ S) := by
    induction S,hs using Set.Finite.induction_on with
    | empty => simp
    | @insert a S _ hs ih =>
      have ss : S ⊆ Q := fun _ h => sub (.inr h)
      exact (ih ss).trans (step S hs ss a (sub (.inl rfl)))
  let V (p : CTL) (x : (K : Kripke) × K.S) := evalCTL x.1 p x.2
  have f : (V '' Q).Finite := (finiteObservations r hr n).subset (by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,small p hp,rfl⟩)
  let _ := f.fintype
  have pick (v : V '' Q) : ∃ p ∈ Q, V p = v.val := v.property
  choose rep hrep val using pick
  have h := fin (Set.range rep) (Set.finite_range _) (by
    rintro _ ⟨u,rfl⟩
    exact hrep u)
  subst T
  intro B hB
  obtain ⟨K,hk,s,hs⟩ := h hB
  refine ⟨K,hk,s,fun a ha => ?_⟩
  obtain ⟨L,hl,t,m,v,hv⟩ := hs a ha
  refine ⟨L,hl,t,m,v,?_⟩
  rintro p (hp | hp)
  · exact hv p (.inl hp)
  · let u : V '' Q := ⟨V p,p,hp,rfl⟩
    have he : V (rep u) = V p := val u
    change V p ⟨K,s⟩ ↔ V p ⟨L,t⟩
    rw [← he]
    exact hv _ (.inr ⟨u,rfl⟩)

lemma untilDual (K : Kripke) (s : K.S) (p q : CTL) :
    evalCTL K (.au p q) s ↔ evalCTL K (.au .tt q) s ∧
      ¬evalCTL K (.eu (.not q) (.and (.not p) (.not q))) s := by
  classical
  simp only [evalCTL]
  constructor
  · intro h
    constructor
    · intro π hπ
      obtain ⟨k,hk,_⟩ := h π hπ
      exact ⟨k,hk,fun _ _ => trivial⟩
    · rintro ⟨π,hπ,j,⟨np,nq⟩,pre⟩
      obtain ⟨k,hk,hp⟩ := h π hπ
      rcases lt_trichotomy j k with h | rfl | h
      · exact np (hp j h)
      · exact nq hk
      · exact pre k h hk
  · rintro ⟨af,ne⟩ π hπ
    obtain ⟨k,hk,_⟩ := af π hπ
    have ex : ∃ i, evalCTL K q (π i) := ⟨k,hk⟩
    refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
    intro j hj
    by_contra hj'
    exact ne ⟨π,hπ,j,⟨hj',Nat.find_min ex hj⟩,fun l hl => Nat.find_min ex (hl.trans hj)⟩

-- EX, EU and AF over the previous rank suffice, using the duality for AU.
lemma assemble
    (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (Γ : List LTL)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (D : ℕ → Set (Set (Set (Fin Γ.length → Prop))))
    (hd : D = fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)})
    (T : Set CTL → Set (Set (Set (Fin Γ.length → Prop))))
    (ht : T = fun (S : Set CTL) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          K.val s = L.val t ∧ ∀ ψ ∈ S, evalCTL K ψ s ↔ evalCTL L ψ t})
    (X U F : ℕ → Set CTL)
    (hx : X = fun n => {u : CTL | ∃ p, r p ≤ n ∧ u = .ex p})
    (hu : U = fun n => {u : CTL | ∃ p q, r p ≤ n ∧ r q ≤ n ∧ u = .eu p q})
    (hf : F = fun n => {u : CTL | ∃ q, r q ≤ n ∧ u = .au .tt q})
    (n : ℕ) : T (X n ∪ U n ∪ F n) ⊆ D (n+1) := by
  subst T X U F D
  rintro B ⟨K,hk,s,h⟩
  refine ⟨K,hk,s,fun a ha => ?_⟩
  obtain ⟨L,hl,t,hm,hv,hp⟩ := h a ha
  refine ⟨L,hl,t,hm,?_⟩
  intro ψ hψ
  induction ψ with
  | tt => simp [evalCTL]
  | atom p => simp [evalCTL,hv]
  | not p ih =>
    have le : r p ≤ n+1 := by rw [hr] at hψ ⊢; exact hψ
    simp only [evalCTL,ih le]
  | and p q i j =>
    have le : max (r p) (r q) ≤ n+1 := by rw [hr] at hψ ⊢; exact hψ
    obtain ⟨f,g⟩ := max_le_iff.mp le
    simp only [evalCTL,i f,j g]
  | ex p _ =>
    have le : r p ≤ n := by rw [hr] at hψ ⊢; exact Nat.le_of_succ_le_succ hψ
    exact hp _ (.inl (.inl ⟨p,le,rfl⟩))
  | eu p q _ _ =>
    have le : max (r p) (r q) ≤ n := by rw [hr] at hψ ⊢; exact Nat.le_of_succ_le_succ hψ
    obtain ⟨f,g⟩ := max_le_iff.mp le
    exact hp _ (.inl (.inr ⟨p,q,f,g,rfl⟩))
  | au p q _ _ =>
    have le : max (r p) (r q) ≤ n := by rw [hr] at hψ ⊢; exact Nat.le_of_succ_le_succ hψ
    obtain ⟨_,g⟩ := max_le_iff.mp le
    have e : r (.not q) ≤ n := by rw [hr] at g ⊢; exact g
    have f : r (.and (.not p) (.not q)) ≤ n := by rw [hr] at le ⊢; exact le
    rw [untilDual,untilDual L]
    exact and_congr (hp _ (.inr ⟨q,g,rfl⟩))
      (not_congr (hp _ (.inl (.inr ⟨_,_,e,f,rfl⟩))))

lemma addUntil
    (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (Γ : List LTL)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (D : ℕ → Set (Set (Set (Fin Γ.length → Prop))))
    (hd : D = fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)})
    (T : Set CTL → Set (Set (Set (Fin Γ.length → Prop))))
    (ht : T = fun (S : Set CTL) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          K.val s = L.val t ∧ ∀ ψ ∈ S, evalCTL K ψ s ↔ evalCTL L ψ t})
    (X U F : ℕ → Set CTL)
    (hx : X = fun n => {u : CTL | ∃ p, r p ≤ n ∧ u = .ex p})
    (hu : U = fun n => {u : CTL | ∃ p q, r p ≤ n ∧ r q ≤ n ∧ u = .eu p q})
    (hf : F = fun n => {u : CTL | ∃ q, r q ≤ n ∧ u = .au .tt q})
    (n : ℕ)
    (he : ∀ S : Set CTL, S.Finite → S ⊆ U n → ∀ u ∈ U n,
      T (X n ∪ S) ⊆ T (X n ∪ insert u S))
    (ha : T (X n) ⊆ T (X n ∪ U n) → ∀ S : Set CTL, S.Finite → S ⊆ F n → ∀ u ∈ F n,
      T (X n ∪ U n ∪ S) ⊆ T (X n ∪ U n ∪ insert u S)) :
    T (X n) ⊆ D (n+1) := by
  have eu := saturate r hr Γ mask T ht (X n) (U n) (n+1) (by
    rw [hu]
    rintro _ ⟨p,q,f,g,rfl⟩
    rw [hr] at f g ⊢
    exact Nat.succ_le_succ (max_le f g)) he
  have af := saturate r hr Γ mask T ht (X n ∪ U n) (F n) (n+1) (by
    rw [hf]
    rintro _ ⟨q,g,rfl⟩
    rw [hr] at g ⊢
    exact Nat.succ_le_succ (max_le (Nat.zero_le _) g)) (ha eu)
  exact eu.trans (af.trans (assemble r hr Γ mask D hd T ht X U F hx hu hf n))

-- Each block without equality removes at least one family.
lemma quiet {X : Type} [Finite X] (A : ℕ → Set X) (anti : Antitone A)
    (w b m : ℕ) (le : (A m).ncard ≤ b) :
    ∃ i, m ≤ i ∧ i ≤ m + b*w ∧ A i ⊆ A (i+w) := by
  induction b generalizing m with
  | zero =>
    refine ⟨m,le_rfl,Nat.le_add_right _ _,?_⟩
    exact (Set.eq_of_subset_of_ncard_le (anti (Nat.le_add_right m w))
      (le.trans (Nat.zero_le _))).symm.subset
  | succ b ih =>
    by_cases h : A m ⊆ A (m+w)
    · exact ⟨m,le_rfl,Nat.le_add_right _ _,h⟩
    have drop := Set.ncard_lt_ncard (show A (m+w) ⊂ A m from
      ⟨anti (Nat.le_add_right m w),h⟩)
    obtain ⟨i,h1,h2,h3⟩ := ih (m+w) (by omega)
    rw [Nat.succ_mul]
    exact ⟨i,by omega,by omega,h3⟩

lemma stable {X : Type} [Finite X] (A : ℕ → Set X) (anti : Antitone A)
    (m w : ℕ) (liftOne : ∀ i ≥ m, A i ⊆ A (i+w) → A (i+w) ⊆ A (i+w+1)) :
    ∀ n, A (m + Nat.card X * w) ⊆ A n := by
  obtain ⟨i,hi,hb,eq⟩ := quiet A anti w (Nat.card X) m (Set.ncard_le_card _)
  have aux : ∀ t, A i ⊆ A (i+t+w) := by
    intro t
    induction t with
    | zero => simpa using eq
    | succ t ih =>
      have hl := liftOne (i+t) (by omega) ((anti (by omega : i ≤ i+t)).trans ih)
      rw [show i+t.succ+w = i+t+w+1 by omega]
      exact ih.trans hl
  intro n
  exact (anti hb).trans ((aux n).trans (anti (by omega : n ≤ i+n+w)))

lemma uniformRank :
    Computable (fun b : List Bool => (b, b.length + 2^(2^(2^b.length)) * 2^b.length)) := by
  have h : Primrec (fun n : ℕ => n + 2^(2^(2^n)) * 2^n : ℕ → ℕ) :=
    Primrec.nat_add.comp Primrec.id
      (Primrec.nat_mul.comp (powTwo.comp (powTwo.comp powTwo)) powTwo)
  exact Computable.id.pair (h.comp Primrec.list_length).to_comp

lemma rankCap (k m : ℕ) (h : k ≤ m) :
    m + Nat.card (Set (Set (Fin k → Prop))) * 2^k ≤ m + 2^(2^(2^m)) * 2^m := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_set,Fintype.card_set,Fintype.card_fun,
    Fintype.card_prop,Fintype.card_fin]
  have p := fun {a b : ℕ} (l : a ≤ b) => Nat.pow_le_pow_right (by decide : 0 < 2) l
  exact Nat.add_le_add_left (Nat.mul_le_mul (p (p (p h))) (p h)) _

-- A quiet block permits the proved successor construction and the two local extensions.
lemma profileBound
    (sub : LTL → List LTL) (hsu : sub = LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b)))
    (r : CTL → ℕ) (hr : r = CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1))
    (φ : LTL) (Γ : List LTL) (hΓ : Γ = sub φ)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (hm : mask = fun (K : Kripke) (s : K.S) =>
      {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
        ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))})
    (D : ℕ → Set (Set (Set (Fin Γ.length → Prop))))
    (hd : D = fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)})
    (T : Set CTL → Set (Set (Set (Fin Γ.length → Prop))))
    (ht : T = fun (S : Set CTL) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          K.val s = L.val t ∧ ∀ ψ ∈ S, evalCTL K ψ s ↔ evalCTL L ψ t})
    (X U F : ℕ → Set CTL)
    (hx : X = fun n => {u : CTL | ∃ p, r p ≤ n ∧ u = .ex p})
    (hu : U = fun n => {u : CTL | ∃ p q, r p ≤ n ∧ r q ≤ n ∧ u = .eu p q})
    (hf : F = fun n => {u : CTL | ∃ q, r q ≤ n ∧ u = .au .tt q})
    (eu : ∀ i ≥ (encLTL φ).length, let n := i + 2^Γ.length
      D i ⊆ T (X n) → ∀ S : Set CTL, S.Finite → S ⊆ U n → ∀ u ∈ U n,
        T (X n ∪ S) ⊆ T (X n ∪ insert u S))
    (af : ∀ i ≥ (encLTL φ).length, let n := i + 2^Γ.length
      D i ⊆ T (X n ∪ U n) → ∀ S : Set CTL, S.Finite → S ⊆ F n → ∀ u ∈ F n,
        T (X n ∪ U n ∪ S) ⊆ T (X n ∪ U n ∪ insert u S)) :
    let m := (encLTL φ).length
    ∀ n, D (m + 2^(2^(2^m)) * 2^m) ⊆ D n := by
  intro m
  let w := 2^Γ.length
  have hw : 0 < w := by dsimp [w]; positivity
  have anti := tableMono r Γ mask D hd
  have step (i : ℕ) (hi : i ≥ m) (h : D i ⊆ D (i+w)) : D (i+w) ⊆ D (i+w+1) := by
    have grow : D (i+w) ⊆ T (X (i+w)) := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show i+w ≠ 0 by omega)
      rw [hn] at h ⊢
      have len : m ≤ n+1 := by omega
      exact liftEX sub hsu r hr φ Γ hΓ mask hm D hd T ht X hx n len
        ((anti (by omega : i ≤ n)).trans h)
    have g := h.trans grow
    exact grow.trans (addUntil r hr Γ mask D hd T ht X U F hx hu hf (i+w)
      (eu i hi g) (fun h' => af i hi (g.trans h')))
  have le : Γ.length ≤ m := hΓ ▸ (subData sub hsu φ).2
  intro n
  exact (anti (rankCap _ _ le)).trans (stable D anti m w step n)

-- A mixed pair would persist to the rank of any proposed CTL equivalent.
lemma agreement
    (r : CTL → ℕ)
    (Γ : List LTL)
    (mask : (K : Kripke) → K.S → Set (Fin Γ.length → Prop))
    (hm : mask = fun (K : Kripke) (s : K.S) =>
      {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
        ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))})
    (D : ℕ → Set (Set (Set (Fin Γ.length → Prop))))
    (hd : D = fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)})
    (a : LTL) (ha : a ∈ Γ) (d : ℕ) (hp : ∀ n, D d ⊆ D n)
    (yes : HasCTLEquivalent a) (K L : Kripke) (hk : Finite K.S) (hl : Finite L.S)
    (s : K.S) (t : L.S) (h : ∀ ψ, r ψ ≤ d → (evalCTL K ψ s ↔ evalCTL L ψ t)) :
    satA K s a ↔ satA L t a := by
  obtain ⟨χ,hχ⟩ := yes
  let B := ({mask K s,mask L t} : Set (Set (Fin Γ.length → Prop)))
  have hb : B ∈ D d := by
    rw [hd]
    refine ⟨K,hk,s,?_⟩
    intro b hmem
    simp only [B,Set.mem_insert_iff,Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨K,hk,s,rfl,fun _ _ => Iff.rfl⟩
    · exact ⟨L,hl,t,rfl,h⟩
  have hw := hp (r χ) hb
  rw [hd] at hw
  obtain ⟨P,_,x,hx⟩ := hw
  have trans (T : Kripke) (u : T.S) (ht : mask T u ∈ B) :
      satA T u a ↔ evalCTL P χ x := by
    obtain ⟨Y,_,y,hy,he⟩ := hx _ ht
    rw [he χ le_rfl, ← hχ]
    exact ⟨maskSat Γ mask hm a ha T Y u y hy.symm, maskSat Γ mask hm a ha Y T y u hy⟩
  exact (trans K s (by simp [B])).trans (trans L t (by simp [B])).symm

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_ltl_in_ctl_decidable.main := by
  intro h1 h2 h3 h4
  let r := CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1)
  let sub := LTL.rec (motive := fun _ => List LTL) [.tt] (fun p => [.atom p])
    (fun p a => (.not p) :: a) (fun p q a b => (.and p q) :: (a ++ b))
    (fun p a => (.next p) :: a) (fun p q a b => (.until p q) :: (a ++ b))
  obtain ⟨test,ht,hans⟩ := h2
  refine ⟨_,ht.comp uniformRank, ?_⟩
  intro φ
  let m := (encLTL φ).length
  let d := m + 2^(2^(2^m)) * 2^m
  change test (encLTL φ,d) = true ↔ _
  rw [hans φ d]
  constructor
  · intro h
    obtain ⟨ψ,hψ⟩ := finiteSeparator r rfl φ d h
    exact ⟨ψ,h1 φ ψ hψ⟩
  · intro h
    let Γ := sub φ
    by_cases border : (∃ (z : ℕ → ℕ → Prop) (b t : ℕ), 0 < t ∧ b+t ≤ 2^Γ.length * 2^Γ.length ∧
        (∀ j ≥ b, z (j+t) = z j) ∧ ∀ l, ∃ u v, evalLTL φ u ∧ ¬evalLTL φ v ∧
          ∀ j < l, u j = z j ∧ v j = z j)
    case neg =>
      intro K L hk hl s t he
      constructor
      · intro hs
        by_contra ht
        exact border (boundaryOfGap sub rfl r rfl φ Γ rfl K L hk s t hs ht he)
      · intro ht
        by_contra hs
        exact border (boundaryOfGap sub rfl r rfl φ Γ rfl L K hl t s ht hs
          (fun p hp => (he p hp).symm))
    let mask := fun (K : Kripke) (s : K.S) =>
      {v : Fin Γ.length → Prop | ∃ π, IsPath K s π ∧
        ∀ j, v j ↔ evalLTL (Γ.get j) (fun i => K.val (π i))}
    let D := fun (n : ℕ) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          ∀ ψ, r ψ ≤ n → (evalCTL K ψ s ↔ evalCTL L ψ t)}
    let T := fun (S : Set CTL) => {B : Set (Set (Fin Γ.length → Prop)) |
      ∃ K : Kripke, Finite K.S ∧ ∃ s : K.S, ∀ a ∈ B,
        ∃ L : Kripke, Finite L.S ∧ ∃ t : L.S, mask L t = a ∧
          K.val s = L.val t ∧ ∀ ψ ∈ S, evalCTL K ψ s ↔ evalCTL L ψ t}
    let X := fun n => {u : CTL | ∃ p, r p ≤ n ∧ u = .ex p}
    let U := fun n => {u : CTL | ∃ p q, r p ≤ n ∧ r q ≤ n ∧ u = .eu p q}
    let F := fun n => {u : CTL | ∃ q, r q ≤ n ∧ u = .au .tt q}
    have bound : ∀ n, D d ⊆ D n :=
      profileBound sub rfl r rfl φ Γ rfl mask rfl D rfl T rfl X U F rfl rfl rfl (h3 φ border) (h4 φ border)
    exact agreement r Γ mask rfl D rfl φ (subData sub rfl φ).1 d bound h

end OMA.R_ltl_in_ctl_decidable_R1
