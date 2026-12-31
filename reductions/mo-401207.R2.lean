import OMAStatements.S_mo_401207

/-!
# A fixed conjugation equation for the uniform word problem

Source: https://mathoverflow.net/questions/401207
Credit: @winsid96

H1 asks for one finitely presented group U with distinct elements t and s.
For every nonidentity word w in every finitely presented simple group G,
some homomorphism f from G to U should satisfy f(w)t = s f(w). No such
homomorphism can exist for an identity word, even in the trivial group.

H2 is the routine enumeration step, not formalized here. Enumerate tuples
of target words as generator images. Dovetail searches for proofs that
each source relator and the extra equation hold on the tuple, by enumerating
products of conjugates of target relators and their inverses, with free
reduction. A successful tuple gives a homomorphism and conversely.
Use the same search with target G and markers 1,w for the positive answer.
The paired search in Lean also handles an empty alphabet. Compare the
triviality approach in @para1lel's PR 247776.

Why H1 is also necessary, on paper. Given a promised algorithm, list the
presentation-word pairs on which it returns false AND for which adding
the word to the relators provably kills every generator. Both conditions
can be recognized by dovetailing. Every nonidentity word of a nontrivial
simple group passes. Moreover no identity word can pass, even outside
the promise. If it did, adding it would leave the group unchanged, so
the original group would be trivial and the algorithm would have to
return true.

Take separate copies of all presentations on this list and add two shared
generators t,s with the relation w t = s w in each copy. The resulting
countable presentation is recursively enumerable. The lemma
simultaneousMarkers proves the two letters remain distinct. For each copy
use the regular action relabelled so that the identity is 1 and w is 2,
fixing 0 and all unused indices. Use the transpositions (0 1) and (0 2)
for t and s. Finally embed the resulting group in a finitely presented
one by Higman's embedding theorem, in its countably generated form
(see https://arxiv.org/abs/2002.09728, section 2.1). This gives H1.
The general existence of such a finite presentation remains open.
-/

namespace OMA.R_mo_401207_R2

open Equiv

section

/-- Move the identity and a specified nonidentity element to two prescribed
positive indices, reserving zero for a common fixed point. -/
lemma markPoints (G : Type) [Group G] [Countable G] (w : G) (hw : w ≠ 1) :
    ∃ e : G ↪ ℕ, e 1 = 1 ∧ e w = 2 ∧ 0 ∉ Set.range e := by
  classical
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat G
  let e := fun x : G => if x = 1 then 1 else if x = w then 2 else g x + 3
  have hi : Function.Injective e := by
    intro x y h
    unfold e at h
    split_ifs at h <;> first | subst_vars; rfl | omega | apply hg; omega
  refine ⟨⟨e,hi⟩, by simp [e], by simp [e,hw], ?_⟩
  rintro ⟨x,hx⟩
  change e x = 0 at hx
  unfold e at hx
  split_ifs at hx

/-- The same distinct transpositions work simultaneously for all marked
countable groups in the unrestricted symmetric group. -/
lemma commonTranspositions (G : Type) [Group G] [Countable G] (w : G) (hw : w ≠ 1) :
    ∃ f : G →* Perm ℕ, Function.Injective f ∧
      f w * swap 0 1 = swap 0 2 * f w := by
  obtain ⟨e,he,hw',h0⟩ := markPoints G w hw
  let f := (Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G)
  have act (g x : G) : f g (e x) = e (g*x) :=
    Perm.viaEmbedding_apply _ _ _
  have inj : Function.Injective f := by
    intro a b hab
    apply e.injective
    simpa only [act, mul_one] using congrArg (fun σ : Perm ℕ => σ (e 1)) hab
  have fixed : f w 0 = 0 := Perm.viaEmbedding_apply_of_notMem _ _ _ h0
  have moved : f w 1 = 2 := by simpa only [he, mul_one, hw'] using act w 1
  exact ⟨f,inj,by rw [mul_swap_eq_swap_mul, fixed, moved]⟩

lemma markersDistinct : (swap 0 1 : Perm ℕ) ≠ swap 0 2 := by
  intro eq
  have h := congrArg (fun σ : Perm ℕ => σ 0) eq
  simp at h

end

section

/-- An identity test and a test for moving a fixed pair of markers. -/
lemma identityTest {G : Type} [Group G] (x : G) :
    (∃ f : G →* G, f x * 1 = x * f x) ↔ x = 1 := by
  constructor
  · rintro ⟨f,hf⟩
    exact mul_right_cancel (by simpa using hf.symm : x * f x = 1 * f x)
  · intro h
    exact ⟨MonoidHom.id _, by simp [h]⟩

lemma moveTest {G U : Type} [Group G] [Group U] {t s : U} (diff : t ≠ s) (x : G)
    (moves : x ≠ 1 → ∃ f : G →* U, f x * t = s * f x) :
    (∃ f : G →* U, f x * t = s * f x) ↔ x ≠ 1 := by
  refine ⟨?_,moves⟩
  rintro ⟨f,hf⟩ rfl
  exact diff (by simpa using hf)

/-- Test two queries to a single recursively enumerable relation, interleaving
the stage searches. Correctness is required only when their answers differ. -/
lemma queryPair {X Y : Type} [Primcodable X] [Primcodable Y]
    (test : Y → ℕ → Bool) (ht : Computable₂ test)
    (p q : X → Y) (hp : Computable p) (hq : Computable q) :
    ∃ run : X → Part Bool, Partrec run ∧
      ∀ (x : X) (P : Prop),
        ((∃ i, test (p x) i = true) ↔ P) →
        ((∃ i, test (q x) i = true) ↔ ¬P) →
        ∃ b ∈ run x, (b = true ↔ P) := by
  let step (x : X) (i : ℕ) := bif test (p x) i then some true
    else bif test (q x) i then some false else none
  have comput : Computable₂ step := by
    exact Computable.cond (ht.comp (hp.comp Computable.fst) Computable.snd) (Computable.const _)
      (Computable.cond (ht.comp (hq.comp Computable.fst) Computable.snd)
        (Computable.const _) (Computable.const _))
  refine ⟨fun x => Nat.rfindOpt (step x), Partrec.rfindOpt comput, ?_⟩
  intro x P yes no
  have stop : (Nat.rfindOpt (step x)).Dom := by
    rw [Nat.rfindOpt_dom]
    by_cases h : P
    · obtain ⟨i,hi⟩ := yes.mpr h
      exact ⟨i,true,by simp [step,hi]⟩
    · obtain ⟨i,hi⟩ := no.mpr h
      have hn : test (p x) i ≠ true := fun hp => h (yes.mp ⟨i,hp⟩)
      exact ⟨i,false,by simp [step,hi,Bool.eq_false_iff.mpr hn]⟩
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp stop
  refine ⟨b,hb,?_⟩
  obtain ⟨i,hi⟩ := Nat.rfindOpt_spec hb
  cases ep : test (p x) i with
  | true =>
    have he : b = true := by simpa [step,ep,eq_comm] using hi
    simp [he,yes.mp ⟨i,ep⟩]
  | false =>
    cases eq : test (q x) i with
    | false => simp [step,ep,eq] at hi
    | true =>
      have hn := no.mp ⟨i,eq⟩
      have he : b = false := by simpa [step,ep,eq,eq_comm] using hi
      simp [he,hn]

end

section

/-- Add the same two letters t and s to disjoint copies of any family
of presentations. Requiring each marked word to conjugate t to s
keeps the letters distinct whenever every marked word is nonidentity. -/
lemma simultaneousMarkers {I : Type} (X : I → Type)
    (R : ∀ i, Set (FreeGroup (X i))) (w : ∀ i, FreeGroup (X i))
    [∀ i, Countable (PresentedGroup (R i))]
    (nonid : ∀ i, PresentedGroup.mk (R i) (w i) ≠ 1) :
    let A := Bool ⊕ (Σ i, X i)
    let ι : ∀ i, X i → A := fun i x => Sum.inr ⟨i,x⟩
    let t : A := Sum.inl false
    let s : A := Sum.inl true
    let W := fun i => FreeGroup.map (ι i) (w i)
    let rel : Set (FreeGroup A) := {r |
      (∃ i, ∃ v ∈ R i, r = FreeGroup.map (ι i) v) ∨
      ∃ i, r = (W i * FreeGroup.of t) * (FreeGroup.of s * W i)⁻¹}
    PresentedGroup.mk rel (FreeGroup.of t) ≠ PresentedGroup.mk rel (FreeGroup.of s) := by
  intro A ι t s W rel
  have hact := fun i => commonTranspositions _ _ (nonid i)
  choose f _inj eq using hact
  let a : A → Perm ℕ := Sum.elim (fun b => bif b then swap 0 2 else swap 0 1)
    (fun p => f p.1 (PresentedGroup.of p.2))
  have ev (i : I) (v : FreeGroup (X i)) :
      FreeGroup.lift a (FreeGroup.map (ι i) v) = f i (PresentedGroup.mk (R i) v) := by
    have e : (FreeGroup.lift a).comp (FreeGroup.map (ι i)) =
        (f i).comp (PresentedGroup.mk (R i)) := by
      ext x
      simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
      rfl
    exact DFunLike.congr_fun e v
  have ok : ∀ r ∈ rel, FreeGroup.lift a r = 1 := by
    rintro _ (⟨i,v,hv,rfl⟩ | ⟨i,rfl⟩)
    · rw [ev, PresentedGroup.one_of_mem hv, map_one]
    · rw [map_mul, map_inv, map_mul, map_mul, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, mul_inv_eq_one]
      unfold W
      rw [ev]
      exact eq i
  intro bad
  have he := congrArg (PresentedGroup.toGroup ok) bad
  change PresentedGroup.toGroup ok (PresentedGroup.of t) =
    PresentedGroup.toGroup ok (PresentedGroup.of s) at he
  rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at he
  exact markersDistinct he

end

open OMA.S_mo_401207

/-- One finite presentation with a fixed pair of distinct markers.
The homomorphism may depend on both the presentation and the word. -/
def H1 : Prop :=
  ∃ (m : ℕ) (S : List (Word m)) (t s : Word m),
    PresentedGroup.mk (relatorSet S) (FreeGroup.mk t) ≠
      PresentedGroup.mk (relatorSet S) (FreeGroup.mk s) ∧
    ∀ (n : ℕ) (R : List (Word n)), IsSimpleGroup (PresentedGroup (relatorSet R)) →
      ∀ w : Word n, PresentedGroup.mk (relatorSet R) (FreeGroup.mk w) ≠ 1 →
        ∃ f : PresentedGroup (relatorSet R) →* PresentedGroup (relatorSet S),
          f (PresentedGroup.mk (relatorSet R) (FreeGroup.mk w)) *
            PresentedGroup.mk (relatorSet S) (FreeGroup.mk t) =
          PresentedGroup.mk (relatorSet S) (FreeGroup.mk s) *
            f (PresentedGroup.mk (relatorSet R) (FreeGroup.mk w))

/-- Uniform enumeration of positive certificates for a homomorphism
satisfying one marked equation. No simplicity promise here. -/
def H2 : Prop :=
  ∃ test : (Input × Input × List (ℕ × Bool)) → ℕ → Bool, Computable₂ test ∧
    ∀ (n : ℕ) (R : List (Word n)) (w : Word n)
      (m : ℕ) (S : List (Word m)) (t s : Word m),
      (∃ i, test ((n,R.map encodeWord,encodeWord w),
        (m,S.map encodeWord,encodeWord t),encodeWord s) i = true) ↔
      ∃ f : PresentedGroup (relatorSet R) →* PresentedGroup (relatorSet S),
        f (PresentedGroup.mk (relatorSet R) (FreeGroup.mk w)) *
          PresentedGroup.mk (relatorSet S) (FreeGroup.mk t) =
        PresentedGroup.mk (relatorSet S) (FreeGroup.mk s) *
          f (PresentedGroup.mk (relatorSet R) (FreeGroup.mk w))

theorem main : H1 → H2 → type_of% @OMA.S_mo_401207.main := by
  rintro ⟨m,S,t,s,diff,move⟩ ⟨test,ht,spec⟩
  let pos := fun x : Input => (x, (x.1,x.2.1,([] : List (ℕ × Bool))), x.2.2)
  let neg := fun x : Input => (x, (m,S.map encodeWord,encodeWord t), encodeWord s)
  have hp : Computable pos := Computable.id.pair <|
    (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.const []))).pair (Computable.snd.comp Computable.snd)
  have hq : Computable neg := Computable.id.pair (Computable.const _)
  obtain ⟨run,hr,h⟩ := queryPair test ht pos neg hp hq
  refine ⟨run,hr,?_⟩
  intro n R w promise
  let g := PresentedGroup.mk (relatorSet R) (FreeGroup.mk w)
  refine h (n,R.map encodeWord,encodeWord w) (g = 1) ?_ ?_
  · refine (spec n R w n R [] w).trans ?_
    have e : FreeGroup.mk ([] : Word n) = 1 := rfl
    rw [e,map_one]
    exact identityTest g
  · refine (spec n R w m S t s).trans (moveTest diff g ?_)
    intro hg
    rcases promise with trivial | simple
    · exact (hg (trivial.elim _ _)).elim
    · exact move n R simple w hg

end OMA.R_mo_401207_R2
