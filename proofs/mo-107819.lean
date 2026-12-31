import OMAStatements.S_mo_107819

/-!
# The direct summand theorem under countable choice and well-ordered countable covers

First rank the indices of the original components so that each rank is
countable and an idempotent sends each component into ranks at most its
own. A piece at t consists of the fixed points through t killed by
projecting their strictly lower coordinates back into the summand.
The transformation x ↦ p x - p (c (p x)), with c the lower coordinate
cut, maps the exact rank onto that piece. The largest rank controls
independence and a least counterexample gives spanning.
-/

open Nat
namespace OMA.S_mo_107819

open OMA.S_mo_107819 renaming Sums → Su, Independent → ISm, Count → Ct, Ordered → WOd
private abbrev TestP := ∀ p : Prop, Decidable p
private abbrev SM (R M : Type) [Ring R] [AddCommGroup M] [Module R M] := Submodule R M

variable {R M I : Type} [Ring R] [AddCommGroup M] [Module R M]

section

lemma Sums.zero (F : I → SM R M) (S : I → Prop) : Su F S 0 :=
  λ _ h _ ↦ h

variable {F : I → SM R M} {S T : I → Prop} {x y : M}

lemma sgS {i : I} (hi : S i) (hx : x ∈ F i) : Su F S x := λ P p h ↦ by
  have a := h i hi _ hx _ p
  rwa [add_zero] at a

lemma Sums.add (hx : Su F S x) (hy : Su F S y) : Su F S (x+y) := λ P p h ↦ by
  apply hx (λ v ↦ P (v+y))
  · rw [zero_add]
    exact hy _ p h
  · intro i hi v hv u hu
    rw [add_assoc]
    exact h i hi v hv _ hu

lemma Sums.neg (hx : Su F S x) : Su F S (-x) := by
  apply hx (λ v ↦ Su F S (-v))
  · rw [neg_zero]
    exact .zero _ _
  · intro i hi v hv u hu
    rw [neg_add]
    exact (sgS hi ((F i).neg_mem hv)).add hu

lemma Sums.sub (hx : Su F S x) (hy : Su F S y) : Su F S (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Sums.smul (hx : Su F S x) (a : R) : Su F S (a • x) := by
  apply hx (λ v ↦ Su F S (a • v))
  · rw [smul_zero]
    exact .zero _ _
  · intro i hi v hv u hu
    rw [smul_add]
    exact (sgS hi ((F i).smul_mem a hv)).add hu

lemma Sums.mono (hx : Su F S x) (sub : ∀ i, S i → T i) : Su F T x :=
  λ P hp h ↦ hx P hp (λ i hi ↦ h i (sub i hi))

def block (F : I → SM R M) (S : I → Prop) : SM R M where
  carrier := {x | Su F S x}
  add_mem' := λ hx hy ↦ Sums.add hx hy
  zero_mem' := Sums.zero _ _
  smul_mem' := λ a _ hx ↦ Sums.smul hx a

lemma Sums.into (hx : Su F S x) {N : SM R M} (h : ∀ i, S i → F i ≤ N) :
    x ∈ N := hx (λ y ↦ y ∈ N) N.zero_mem
      (λ i hi _ hv _ hu ↦ N.add_mem (h i hi hv) hu)
end

open Sums renaming zero → szS, add → adS

lemma ctUnion (cc : CC) {I : Type} (S : ℕ → I → Prop)
    (small : ∀ n, Ct (S n)) : Ct (λ i ↦ ∃ n, S n i) := by
  have ⟨f,hf⟩ := cc (ℕ → Option I)
    (λ n g ↦ ∀ i, S n i → ∃ k, g k = some i) small
  refine ⟨λ t ↦ f (unpair t).1 (unpair t).2, ?_⟩
  rintro i ⟨n,hi⟩
  have ⟨k,hk⟩ := hf n i hi
  exact ⟨pair n k, by simpa only [unpair_pair] using hk⟩

lemma countBind (dec : TestP) (cc : CC) {I J : Type}
    {S : I → Prop} {F : I → J → Prop} (h : Ct S)
    (hs : ∀ i, S i → Ct (F i)) : Ct (λ j ↦ ∃ i, S i ∧ F i j) := by
  let inst (p : Prop) : Decidable p := dec p
  have ⟨f,hf⟩ := h
  let row := λ n j ↦ ∃ i, f n = some i ∧ S i ∧ F i j
  have small (n : ℕ) : Ct (row n) := by
    by_cases h : ∃ i, f n = some i ∧ S i
    · have ⟨i,hi,hS⟩ := h
      have ⟨g,hg⟩ := hs i hS
      refine ⟨g,?_⟩
      rintro j ⟨u,hu,_,huj⟩
      have e := Option.some.inj (hi.symm.trans hu)
      subst u
      exact hg j huj
    · refine ⟨λ _ ↦ none,?_⟩
      rintro j ⟨i,hi,hS,_⟩
      exact (h ⟨i,hi,hS⟩).elim
  have ⟨g,hg⟩ := ctUnion cc row small
  refine ⟨g,?_⟩
  rintro j ⟨i,hi,hij⟩
  have ⟨n,hn⟩ := hf i hi
  exact hg j ⟨n,i,hn,hi,hij⟩

/-- Use the least cover index from which a point is reachable by a
finite directed path. An edge can only decrease this index. -/
lemma ranking (dec : TestP) (uc : UC) (cc : CC)
    (cover : WCC) : Ranking := λ I D small ↦ by
  have ⟨T,le,b,order,fib⟩ := cover I
  let step := λ (S : I → Prop) j => ∃ i, S i ∧ D i j
  let layer := λ (t : T) (n : ℕ) =>
    Nat.rec (motive := λ _ ↦ I → Prop) (λ i ↦ b i = t) (λ _ S ↦ step S) n
  have bound (t : T) (n : ℕ) : Ct (layer t n) := by
    induction n with
    | zero => exact fib t
    | succ n ih => exact countBind dec cc (F := D) ih (λ i _ ↦ small i)
  let reach := λ i t ↦ ∃ n, layer t n i
  let least := λ i t ↦ reach i t ∧ ∀ s, reach i s → le t s
  have unique (i : I) : ∃! t, least i t := by
    have ⟨t,ht,hmin⟩ := order.2.2.2.2 (reach i) ⟨b i,0,rfl⟩
    refine ⟨t,⟨ht,hmin⟩,?_⟩
    exact λ s hs ↦ order.2.2.1 _ _ (hs.2 t ht) (hmin s hs.1)
  have ⟨r,hr⟩ := uc I T least unique
  refine ⟨T,le,r,order,?_,?_⟩
  · intro t
    have ⟨f,hf⟩ := ctUnion cc (layer t) (bound t)
    refine ⟨f,?_⟩
    rintro i rfl
    exact hf i (hr i).1
  · intro i j hij
    apply (hr j).2
    have ⟨n,hn⟩ := (hr i).1
    exact ⟨n+1,i,hn,hij⟩

section

section
variable {F : I → SM R M}

lemma uniqCut (ind : ISm F) {S : I → Prop} {x a b : M}
    (ha : Su F S a ∧ Su F (λ i ↦ ¬ S i) (x-a))
    (hb : Su F S b ∧ Su F (λ i ↦ ¬ S i) (x-b)) : a = b := by
  have he := hb.2.sub ha.2
  rw [sub_sub_sub_cancel_left] at he
  exact sub_eq_zero.1 (ind S _ (ha.1.sub hb.1) he)

/-- Split each finite sum according to its indices. Uniqueness assembles
these splittings into a family of linear maps using only functional
replacement. -/
lemma cuts (dec : TestP) (uc : UC) (ind : ISm F)
    (all : ∀ x, Su F (λ _ ↦ True) x) :
    ∃ c : (I → Prop) → M →ₗ[R] M, ∀ S x,
      Su F S (c S x) ∧ Su F (λ i ↦ ¬ S i) (x - c S x) := by
  let P (t : (I → Prop) × M) (a : M) :=
    Su F t.1 a ∧ Su F (λ i ↦ ¬ t.1 i) (t.2 - a)
  have ex (S : I → Prop) (x : M) : ∃ a, P (S,x) a := by
    apply all x (λ y ↦ ∃ a, P (S,y) a)
    · exact ⟨0,szS F S,by change Su F _ (0-0); rw [sub_self]; exact szS F _⟩
    · intro i _ v hv y hy
      have ⟨a,h1,h2⟩ := hy
      cases dec (S i) with
      | isTrue hi =>
        refine ⟨v+a,(sgS hi hv).add h1,?_⟩
        change Su F (λ i ↦ ¬ S i) (v+y - (v+a))
        rw [add_sub_add_left_eq_sub]
        exact h2
      | isFalse hi =>
        refine ⟨a,h1,?_⟩
        change Su F (λ i ↦ ¬ S i) (v+y-a)
        rw [add_sub_assoc]
        exact (sgS (S := λ i ↦ ¬ S i) hi hv).add h2
  have one (t : (I → Prop) × M) : ∃! a, P t a := by
    have ⟨a,ha⟩ := ex t.1 t.2
    exact ⟨a,ha,λ _ hb ↦ uniqCut ind hb ha⟩
  have ⟨f,hf⟩ := uc _ _ P one
  have add (S : I → Prop) (x y : M) : f (S,x+y) = f (S,x) + f (S,y) := by
    refine uniqCut ind (hf (S,x+y)) ⟨(hf (S,x)).1.add (hf (S,y)).1,?_⟩
    change Su F _ (x+y-(f (S,x)+f (S,y)))
    rw [← sub_add_sub_comm]
    exact (hf (S,x)).2.add (hf (S,y)).2
  have mul (S : I → Prop) (a : R) (x : M) : f (S,a • x) = a • f (S,x) := by
    refine uniqCut ind (hf (S,a • x)) ⟨(hf (S,x)).1.smul a,?_⟩
    change Su F _ (a • x - a • f (S,x))
    rw [← smul_sub]
    exact (hf (S,x)).2.smul a
  exact ⟨λ S ↦ { toFun := λ x ↦ f (S,x), map_add' := add S, map_smul' := mul S },
    λ S x ↦ hf (S,x)⟩

lemma onSum {S : I → Prop} {c : M →ₗ[R] M} (ind : ISm F)
    (h : ∀ x, Su F S (c x) ∧ Su F (λ i ↦ ¬ S i) (x - c x))
    {x : M} (hs : Su F S x) : c x = x :=
  uniqCut ind (h x) ⟨hs,by rw [sub_self]; exact szS _ _⟩

lemma offSum {S : I → Prop} {c : M →ₗ[R] M} (ind : ISm F)
    (h : ∀ x, Su F S (c x) ∧ Su F (λ i ↦ ¬ S i) (x - c x))
    {x : M} (hs : Su F (λ i ↦ ¬ S i) x) : c x = 0 := by
  have e := hs.sub (h x).2
  rw [sub_sub_cancel] at e
  exact ind S _ (h x).1 e

lemma sum_meet (dec : TestP)
    (ind : ISm F) {T : I → Prop} {c : M →ₗ[R] M}
    (h : ∀ x, Su F T (c x) ∧ Su F (λ i ↦ ¬ T i) (x - c x))
    {S : I → Prop} {x : M} (hs : Su F S x) (ht : Su F T x) :
    Su F (λ i ↦ S i ∧ T i) x := by
  rw [← onSum ind h ht]
  apply hs (λ y ↦ Su F (λ i ↦ S i ∧ T i) (c y))
  · rw [map_zero]
    exact .zero _ _
  · intro i hi v hv u hu
    rw [map_add]
    cases dec (T i) with
    | isTrue yes =>
      rw [onSum ind h (sgS yes hv)]
      exact (sgS (S := λ j ↦ S j ∧ T j) ⟨hi,yes⟩ hv).add hu
    | isFalse no =>
      rw [offSum ind h (sgS (S := λ j ↦ ¬ T j) no hv),zero_add]
      exact hu

/-- Adding one summand can change membership of only its own index
in the least support. Intersections remove that index on cancellation. -/
lemma support (dec : TestP) (uc : UC) (ind : ISm F)
    (all : ∀ x, Su F (λ _ ↦ True) x) (x : M) :
    ∃ S : I → Prop, Ct S ∧ Su F S x ∧ ∀ T, Su F T x → ∀ i, S i → T i := by
  have ⟨c,hc⟩ := cuts dec uc ind all
  apply all x (λ y ↦ ∃ S : I → Prop, Ct S ∧ Su F S y ∧
    ∀ T, Su F T y → ∀ i, S i → T i)
  · exact ⟨λ _ ↦ False,⟨λ _ ↦ none,λ _ e ↦ False.elim e⟩,
      szS _ _,λ _ _ _ e ↦ False.elim e⟩
  · intro i _ v hv u hu
    have ⟨S,⟨f,hf⟩,hs,minimal⟩ := hu
    let W (j : I) := j = i ∨ S j
    have hw : Su F W (v+u) :=
      (sgS (S := W) (i := i) (Or.inl rfl) hv).add (hs.mono λ _ e ↦ Or.inr e)
    have count : Ct W := by
      refine ⟨λ n ↦ Nat.casesOn n (some i) f,λ j hj ↦ ?_⟩
      rcases hj with rfl | h
      · exact ⟨0,rfl⟩
      · have ⟨n,hn⟩ := hf j h
        exact ⟨n+1,hn⟩
    have keep (T : I → Prop) (ht : Su F T (v+u)) (j : I) (hj : W j) (ne : j ≠ i) :
        T j := by
      let V (k : I) := k = i ∨ T k
      have a : Su F V (v+u) := ht.mono λ _ e ↦ Or.inr e
      have b := a.sub (sgS (S := V) (i := i) (Or.inl rfl) hv)
      rw [add_sub_cancel_left] at b
      exact (minimal V b j (hj.resolve_left ne)).resolve_left ne
    cases dec (∃ U : I → Prop, Su F U (v+u) ∧ ¬ U i) with
    | isTrue yes =>
      have ⟨U,hU,omitI⟩ := yes
      have ⟨g,hg⟩ := count
      refine ⟨λ j ↦ W j ∧ U j,⟨g,λ j hj ↦ hg j hj.1⟩,
        sum_meet dec ind (hc U) hw hU,?_⟩
      exact λ T ht j hj ↦ keep T ht j hj.1 (λ he ↦ omitI (he ▸ hj.2))
    | isFalse no =>
      refine ⟨W,count,hw,λ T ht j hj ↦ ?_⟩
      cases dec (j = i) with
      | isTrue e =>
        subst j
        cases dec (T i) with
        | isTrue yes => exact yes
        | isFalse h => exact False.elim (no ⟨T,ht,h⟩)
      | isFalse ne => exact keep T ht j hj ne
end

variable {F : I → SM R M} {S : I → Prop}

/-- Combine the generating lists only on a single countable level at a time. -/
lemma cgBlock (dec : TestP) (cc : CC)
    (cg : ∀ i, CG (F i)) (small : Ct S) : CG (block F S) := by
  have ⟨f,hf⟩ := small
  let valid := λ n (g : ℕ → M) => (∀ k, g k ∈ block F S) ∧
    ∀ i, S i → f n = some i → ∀ L : SM R M, (∀ k, g k ∈ L) → F i ≤ L
  have chooseOne (n : ℕ) : ∃ g, valid n g := by
    cases dec (∃ i, S i ∧ f n = some i) with
    | isFalse missing =>
      exact ⟨λ _ ↦ 0, λ _ ↦ (block F S).zero_mem,
        λ i hi e ↦ (missing ⟨i,hi,e⟩).elim⟩
    | isTrue ok =>
      have ⟨i,hi,eq⟩ := ok
      have ⟨g,mem,gen⟩ := cg i
      refine ⟨g,λ k ↦ sgS hi (mem k),λ j _ eq' ↦ ?_⟩
      have ij := Option.some.inj (eq.symm.trans eq')
      subst j
      exact gen
  have ⟨g,hg⟩ := cc _ valid chooseOne
  refine ⟨λ n ↦ g (unpair n).1 (unpair n).2, λ n ↦ (hg _).1 _, ?_⟩
  intro L hl x hx
  apply Sums.into (show Su F S x from hx)
  intro i hi
  have ⟨n,eq⟩ := hf i hi
  apply (hg n).2 i hi eq L
  intro k
  have h := hl (pair n k)
  change g (unpair (pair n k)).1 (unpair (pair n k)).2 ∈ L at h
  rw [unpair_pair] at h
  exact h

def pull (p : M →ₗ[R] M) (N : SM R M) : SM R M where
  carrier := {x | p x ∈ N}
  zero_mem' := by change p 0 ∈ N; rw [map_zero]; exact N.zero_mem
  add_mem' := λ {x y} hx hy ↦ by
    change p (x+y) ∈ N
    rw [map_add]
    exact N.add_mem hx hy
  smul_mem' := λ a x hx ↦ by
    change p (a • x) ∈ N
    rw [map_smul]
    exact N.smul_mem _ hx

lemma cgImage {L N : SM R M} (q : M →ₗ[R] M) (cg : CG L)
    (into : ∀ x, x ∈ L → q x ∈ N) (onto : ∀ y, y ∈ N → ∃ x ∈ L, q x = y) :
    CG N := by
  have ⟨f,mem,gen⟩ := cg
  refine ⟨λ n ↦ q (f n),λ n ↦ into _ (mem n),λ D hd y hy ↦ ?_⟩
  have ⟨x,hx,e⟩ := onto y hy
  rw [← e]
  exact gen (pull q D) hd hx

def coords (F : I → SM R M) (x : M) (i : I) : Prop :=
  ∀ T, Su F T x → T i

def edges (F : I → SM R M) (p : M →ₗ[R] M) (i j : I) : Prop :=
  ∃ x ∈ F i, coords F (p x) j

lemma cspec (dec : TestP) (uc : UC) (ind : ISm F)
    (all : ∀ x, Su F (λ _ ↦ True) x) (x : M) :
    Ct (coords F x) ∧ Su F (coords F x) x := by
  have ⟨S,⟨f,hf⟩,hx,minS⟩ := support dec uc ind all x
  exact ⟨⟨f,λ i hi ↦ hf i (hi S hx)⟩,hx.mono (λ i hi T hT ↦ minS T hT i hi)⟩

lemma countEdges (dec : TestP) (uc : UC) (cc : CC)
    (ind : ISm F) (all : ∀ x, Su F (λ _ ↦ True) x)
    (cg : ∀ i, CG (F i)) (p : M →ₗ[R] M) (i : I) : Ct (edges F p i) := by
  have ⟨g,_,gen⟩ := cg i
  let S := λ j ↦ ∃ n, coords F (p (g n)) j
  have cf := cspec dec uc ind all
  have ⟨f,hf⟩ := ctUnion cc (λ n ↦ coords F (p (g n))) (λ n ↦ (cf _).1)
  have sub : F i ≤ pull p (block F S) :=
    gen _ (λ n ↦ (cf (p (g n))).2.mono (λ _ hj ↦ ⟨n,hj⟩))
  refine ⟨f,?_⟩
  rintro j ⟨x,hx,hj⟩
  exact hf j (hj S (sub hx))

lemma invariant (dec : TestP) (uc : UC) (ind : ISm F)
    (all : ∀ x, Su F (λ _ ↦ True) x) (p : M →ₗ[R] M)
    (closed : ∀ i j, S i → edges F p i j → S j) (x : M) (hx : Su F S x) :
    Su F S (p x) := by
  change p x ∈ block F S
  apply hx.into (N := pull p (block F S))
  exact λ i hi y hy ↦ (cspec dec uc ind all (p y)).2.mono (λ j hj ↦ closed i j hi ⟨y,hy,hj⟩)
end

section
variable {T : Type}

variable {F : I → SM R M} {G : T → SM R M} {le : T → T → Prop}
  {S : I → Prop} {x : M} {t : T}

def LtW (le : T → T → Prop) (s t : T) : Prop := le s t ∧ s ≠ t

lemma down (o : WOd le) {a b c : T} (h : le a b) (lt : LtW le b c) :
    LtW le a c := by
  refine ⟨o.2.1 _ _ _ h lt.1, ?_⟩
  rintro rfl
  exact lt.2 (o.2.2.1 _ _ lt.1 h)

/-- A nonzero finite sum is bounded by a rank from its allowed indices. -/
lemma topIdx (o : WOd le) (b : I → T) (hx : Su F S x) (ne : x ≠ 0) :
    ∃ i, S i ∧ Su F (λ j ↦ S j ∧ le (b j) (b i)) x := by
  have main : x = 0 ∨ ∃ i, S i ∧ Su F (λ j ↦ S j ∧ le (b j) (b i)) x := by
    apply hx (λ y ↦ y = 0 ∨ ∃ i, S i ∧ Su F (λ j ↦ S j ∧ le (b j) (b i)) y)
    · exact .inl rfl
    · rintro i hi v hv u (hu|⟨k,hk,hu⟩)
      · rw [hu,add_zero]
        exact .inr ⟨i,hi,sgS ⟨hi,o.1 _⟩ hv⟩
      · rcases o.2.2.2.1 (b i) (b k) with ik|ki
        · exact .inr ⟨k,hk,(sgS (S := λ j ↦ S j ∧ le (b j) (b k))
            ⟨hi,ik⟩ hv).add hu⟩
        · refine Or.inr ⟨i,hi,adS (sgS ⟨hi,o.1 _⟩ hv) ?_⟩
          exact hu.mono (λ j hj ↦ ⟨hj.1,o.2.1 _ _ _ hj.2 ki⟩)
  exact main.resolve_left ne

lemma splitSums (d : TestP) (hx : Su F S x)
    (P : I → Prop) :
    ∃ v u, Su F (λ i ↦ S i ∧ P i) v ∧
      Su F (λ i ↦ S i ∧ ¬ P i) u ∧ x = v+u := by
  apply hx (λ x ↦ ∃ v u, Su F (λ i ↦ S i ∧ P i) v ∧
      Su F (λ i ↦ S i ∧ ¬ P i) u ∧ x = v+u)
  · exact ⟨0,0,.zero _ _,.zero _ _,(zero_add _).symm⟩
  · rintro i hi w hw _ ⟨v,u,hv,hu,rfl⟩
    cases d (P i) with
    | isTrue yes =>
      exact ⟨w+v,u,adS (sgS ⟨hi,yes⟩ hw) hv,hu,(add_assoc _ _ _).symm⟩
    | isFalse no =>
      exact ⟨v,w+u,hv,adS (sgS ⟨hi,no⟩ hw) hu,add_left_comm _ _ _⟩

def Thin (F : I → SM R M) (G : T → SM R M)
    (le : T → T → Prop) (b : I → T) : Prop :=
  ∀ t, (∀ x, x ∈ G t → Su F (λ i ↦ le (b i) t) x) ∧
    ∀ x, x ∈ G t → Su F (λ i ↦ LtW le (b i) t) x → x = 0

variable {b : I → T} {U V : T → Prop}

/-- A sum of strictly lower levels has only strictly lower coordinates. -/
lemma lower (o : WOd le) (h : Thin F G le b)
    (hx : Su G U x) (lt : ∀ i, U i → LtW le i t) :
    Su F (λ i ↦ LtW le (b i) t) x := by
  apply hx (λ y ↦ Su F (λ i ↦ LtW le (b i) t) y) (szS _ _)
  exact λ i hi v hv u hu ↦ adS (((h i).1 v hv).mono (λ _ a ↦ down o a (lt i hi))) hu

lemma lower2 (d : TestP) (o : WOd le) (h : Thin F G le b)
    (hx : Su G (λ i ↦ U i ∧ le i t) x)
    (hy : Su G (λ i ↦ V i ∧ le i t) x) (miss : ¬ V t) :
    Su G (λ i ↦ U i ∧ LtW le i t) x ∧ Su G (λ i ↦ V i ∧ LtW le i t) x := by
  have lo : Su G (λ i ↦ V i ∧ LtW le i t) x :=
    hy.mono (λ _ a ↦ ⟨a.1,a.2,λ e ↦ miss (e ▸ a.1)⟩)
  have ⟨v,u,hv,hu,eq⟩ := splitSums d hx (λ i ↦ i = t)
  have hu' : Su G (λ i ↦ U i ∧ LtW le i t) u :=
    hu.mono (λ _ a ↦ ⟨a.1.1,a.1.2,a.2⟩)
  have vg : v ∈ G t := hv.into (λ _ a ↦ a.2 ▸ le_rfl)
  have xv := lower o h lo (λ _ a ↦ a.2)
  have uv := lower o h hu' (λ _ a ↦ a.2)
  have sub := xv.sub uv
  rw [eq,add_sub_cancel_right] at sub
  have vz := (h t).2 v vg sub
  rw [vz,zero_add] at eq
  exact ⟨eq.symm ▸ hu',lo⟩

lemma indLevels (d : TestP) (o : WOd le)
    (h : Thin F G le b) : ISm G := λ S x a z ↦ by
  cases d (x = 0) with
  | isTrue e => exact e
  | isFalse ne =>
    let V := λ i ↦ ¬ S i
    let common := λ t ↦ Su G (λ i ↦ S i ∧ le i t) x ∧
      Su G (λ i ↦ V i ∧ le i t) x
    have merge {i j : T} (ai : Su G (λ s ↦ S s ∧ le s i) x)
        (zj : Su G (λ s ↦ V s ∧ le s j) x) : common i ∨ common j := by
      rcases o.2.2.2.1 i j with ij|ji
      · exact .inr ⟨ai.mono (λ _ f ↦ ⟨f.1,o.2.1 _ _ _ f.2 ij⟩),zj⟩
      · exact .inl ⟨ai,zj.mono (λ _ f ↦ ⟨f.1,o.2.1 _ _ _ f.2 ji⟩)⟩
    have occ : ∃ t, common t := by
      have ⟨i,_,ai⟩ := topIdx o id a ne
      have ⟨j,_,zj⟩ := topIdx o id z ne
      rcases merge ai zj with yes|yes
      · exact ⟨i,yes⟩
      · exact ⟨j,yes⟩
    have ⟨t,⟨atop,ztop⟩,mn⟩ := o.2.2.2.2 common occ
    have low : Su G (λ i ↦ S i ∧ LtW le i t) x ∧
        Su G (λ i ↦ V i ∧ LtW le i t) x := by
      cases d (S t) with
      | isTrue st => exact lower2 d o h atop ztop (λ ns ↦ ns st)
      | isFalse ns => exact (lower2 d o h ztop atop ns).symm
    have ⟨i,hi,ai⟩ := topIdx o id low.1 ne
    have ⟨j,hj,zj⟩ := topIdx o id low.2 ne
    rcases merge (i := i) (j := j) (ai.mono (λ _ f ↦ ⟨f.1.1,f.2⟩))
      (zj.mono (λ _ f ↦ ⟨f.1.1,f.2⟩)) with ci|cj
    · exact (hi.2.2 (o.2.2.1 _ _ hi.2.1 (mn _ ci))).elim
    · exact (hj.2.2 (o.2.2.1 _ _ hj.2.1 (mn _ cj))).elim
end

section

variable {F : I → SM R M} {A B : I → Prop} {p c : M →ₗ[R] M}

/-- Fixed vectors through the current level, killed by the projected lower cut. -/
def piece (F : I → SM R M) (A : I → Prop) (p c : M →ₗ[R] M) :
    SM R M where
  carrier := {x | Su F A x ∧ p x = x ∧ p (c x) = 0}
  zero_mem' := ⟨szS _ _,map_zero _,by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,px,cx⟩ ⟨hy,py,cy⟩
    exact ⟨hx.add hy,by rw [map_add,px,py],by rw [map_add,map_add,cx,cy,zero_add]⟩
  smul_mem' := by
    rintro a x ⟨hx,px,cx⟩
    exact ⟨hx.smul a,by rw [map_smul,px],by rw [map_smul,map_smul,cx,smul_zero]⟩

def transform (p c : M →ₗ[R] M) : M →ₗ[R] M where
  toFun x := p x - p (c (p x))
  map_add' x y := by rw [map_add,map_add,map_add,add_sub_add_comm]
  map_smul' a x := by
    change p (a • x) - p (c (p (a • x))) = a • (p x - p (c (p x)))
    rw [map_smul,map_smul,map_smul,smul_sub]

def Stb (F : I → SM R M) (p : M →ₗ[R] M) (A : I → Prop) : Prop :=
  ∀ x, Su F A x → Su F A (p x)

lemma linearSub (q : M →ₗ[R] M) (x y : M) : q (x-y) = q x - q y := by
  apply eq_sub_of_add_eq
  rw [← map_add,sub_add_cancel]

lemma mapInto (idem : ∀ x, p (p x) = p x) (sub : ∀ i, B i → A i)
    (upper : Stb F p A) (low : Stb F p B) (cutL : ∀ x, Su F B (c x))
    (onL : ∀ x, Su F B x → c x = x) {x : M} (hx : Su F A x) :
    transform p c x ∈ piece F A p c := by
  have hl := low _ (cutL (p x))
  change p x - p (c (p x)) ∈ piece F A p c
  refine ⟨(upper x hx).sub (hl.mono sub),?_,?_⟩
  · rw [linearSub,idem,idem]
  · rw [linearSub,onL _ hl,linearSub,idem,sub_self]

lemma cgPiece (d : TestP) (idem : ∀ x, p (p x) = p x)
    (sub : ∀ i, B i → A i) (upper : Stb F p A) (low : Stb F p B)
    (cutL : ∀ x, Su F B (c x)) (onL : ∀ x, Su F B x → c x = x)
    (cg : CG (block F (λ i ↦ A i ∧ ¬ B i))) : CG (piece F A p c) := by
  apply cgImage (transform p c) cg
  · exact λ x hx ↦ mapInto idem sub upper low cutL onL
      (Sums.mono (show Su F (λ i ↦ A i ∧ ¬ B i) x from hx) (λ _ a ↦ a.1))
  · rintro y ⟨hy,py,cy⟩
    have ⟨v,u,hv,hu,eq⟩ := splitSums d hy B
    have z : transform p c v = 0 := by
      change p v - p (c (p v)) = 0
      rw [onL _ (low v (hv.mono (λ _ a ↦ a.2))),idem,sub_self]
    have e : transform p c y = y := by
      change p y - p (c (p y)) = y
      rw [py,cy,sub_zero]
    rw [eq,map_add,z,zero_add,← eq] at e
    exact ⟨u,hu,e⟩
end

section
variable {T : Type}

variable {F : I → SM R M} {G : T → SM R M} {p : M →ₗ[R] M}
  {le : T → T → Prop} {b : I → T}

/-- No nonzero fixed vector can be a counterexample with least upper rank. -/
lemma spanLevels (d : TestP) (o : WOd le)
    (all : ∀ x, Su F (λ _ ↦ True) x)
    (reduce : ∀ t x, Su F (λ i ↦ le (b i) t) x → p x = x →
      ∃ w, Su F (λ i ↦ LtW le (b i) t) w ∧ p w = w ∧ x - w ∈ G t)
    (x : M) (px : p x = x) : Su G (λ _ ↦ True) x := by
  let Good := λ y ↦ Su G (λ _ ↦ True) y
  let Bad := λ t ↦ ∃ y, Su F (λ i ↦ le (b i) t) y ∧ p y = y ∧ ¬ Good y
  have nz (y : M) (hy : ¬ Good y) : y ≠ 0 := by
    rintro rfl
    exact hy (szS _ _)
  cases d (Good x) with
  | isTrue yes => exact yes
  | isFalse no =>
    have ⟨k,_,bound⟩ := topIdx o b (all x) (nz x no)
    have bad : Bad (b k) := ⟨x,bound.mono (λ _ a ↦ a.2),px,no⟩
    have ⟨t,⟨y,hy,py,fail⟩,mn⟩ := o.2.2.2.2 Bad ⟨b k,bad⟩
    have ⟨w,low,pw,step⟩ := reduce t y hy py
    have nw : ¬ Good w := λ hw ↦ by
      have g := adS (sgS (S := λ _ ↦ True) trivial step) hw
      rw [sub_add_cancel] at g
      exact fail g
    have ⟨i,hi,ib⟩ := topIdx o b low (nz w nw)
    have small : Bad (b i) := ⟨w,ib.mono (λ _ h ↦ h.2),pw,nw⟩
    exact (hi.2 (o.2.2.1 _ _ hi.1 (mn _ small))).elim
end

end OMA.S_mo_107819

open OMA.S_mo_107819
open OMA.S_mo_107819 renaming Sums → Su

theorem OMA.solution : type_of% @OMA.S_mo_107819.main := λ d uc cc cover R M I _ _ _ F hF all p idem ↦ by
  obtain ⟨T,le,b,o,small,weak⟩ :=
    ranking d uc cc cover I (edges F p) (countEdges d uc cc hF.1 all hF.2 p)
  have ⟨proj,hc⟩ := cuts d uc hF.1 all
  let A := λ t i ↦ le (b i) t
  let B := λ t i ↦ LtW le (b i) t
  let c := λ t ↦ proj (B t)
  let G := λ t ↦ piece F (A t) p (c t)
  have sub (t : T) : ∀ i, B t i → A t i := λ _ h ↦ h.1
  have upper (t : T) : Stb F p (A t) :=
    invariant d uc hF.1 all p (λ i j a e ↦ o.2.1 _ _ _ (weak i j e) a)
  have low (t : T) : Stb F p (B t) :=
    invariant d uc hF.1 all p (λ i j a e ↦ down o (weak i j e) a)
  have cutL (t : T) (x : M) : Su F (B t) (c t x) := (hc (B t) x).1
  have onL (t : T) (x : M) (hx : Su F (B t) x) : c t x = x :=
    onSum hF.1 (hc (B t)) hx
  have thin : Thin F G le b := λ t ↦ by
    refine ⟨λ _ h ↦ h.1,?_⟩
    rintro x ⟨_,px,cx⟩ hx
    rw [onL t x hx,px] at cx
    exact cx
  refine ⟨T,G,⟨indLevels d o thin,?_⟩,?_⟩
  · intro t
    apply cgPiece d idem (sub t) (upper t) (low t) (cutL t) (onL t)
    apply cgBlock d cc hF.2
    have ⟨f,hf⟩ := small t
    refine ⟨f,?_⟩
    rintro i ⟨hi,hn⟩
    apply hf i
    cases d (b i = t) with
    | isTrue eq => exact eq
    | isFalse ne => exact (hn ⟨hi,ne⟩).elim
  · intro x
    constructor
    · intro hx
      apply hx (λ y ↦ p y = y) (map_zero p)
      intro t _ v hv u hu
      rw [map_add,hv.2.1,hu]
    · apply spanLevels (b := b) d o all _ x
      intro t y hy py
      have step := mapInto idem (sub t) (upper t) (low t) (cutL t) (onL t) hy
      change p y - p (c t (p y)) ∈ G t at step
      rw [py] at step
      exact ⟨p (c t y),low t _ (cutL t y),idem _,step⟩
