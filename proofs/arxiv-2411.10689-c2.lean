import OMAStatements.S_arxiv_2411_10689_c2
import Mathlib

namespace OMA.MG
open FirstOrder FirstOrder.Language CategoryTheory OMA.S_arxiv_2411_10689_c2


section basic
variable {L : FirstOrder.Language.{0, 0}} {C : Cls L}

lemma strong_comp_equiv {A : Bundled.{0} L.Structure} {M N : Type} [L.Structure M] [L.Structure N] (f : A ↪[L] M)
    (e : M ≃[L] N) (h : C.Strong f) : C.Strong (e.toEmbedding.comp f) := by
  intro φ hφ
  have := h φ hφ
  rw [← StrongHomClass.realize_formula e] at this
  exact this

/-- Strongness passes to intermediate structures. -/
lemma strong_of_comp (hC : C.IsSmooth) {A : Bundled.{0} L.Structure} {M N : Type} [L.Structure M] [L.Structure N]
    (f : A ↪[L] M) (g : M ↪[L] N) (h : C.Strong (g.comp f)) : C.Strong f := by
  intro φ hφ
  have := h φ hφ
  refine (hC.universal A φ hφ).realize_embedding g (v := f) (xs := default) ?_
  unfold Formula.Realize at this
  rw [Subsingleton.elim (g ∘ (default : Fin 0 → M)) default]
  exact this

/-- Strongness for an isomorphic copy of the smaller structure. -/
lemma strong_equiv_left (hC : C.IsSmooth) {A B : Bundled.{0} L.Structure} {M : Type} [L.Structure M] (e : A ≃[L] B)
    (f : B ↪[L] M) (h : C.Strong f) : C.Strong (f.comp e.toEmbedding) := by
  intro φ hφ
  have := h _ ((hC.formulas_iso A B e φ).mp hφ)
  exact BoundedFormula.realize_relabelEquiv.mp this

lemma strong_equiv_left' (hC : C.IsSmooth) {A B : Bundled.{0} L.Structure} {M : Type} [L.Structure M] (e : A ≃[L] B)
    (f : A ↪[L] M) (h : C.Strong f) : C.Strong (f.comp e.symm.toEmbedding) :=
  strong_equiv_left hC e.symm f h

lemma strong_refl_of (hC : C.IsSmooth) {A : Bundled.{0} L.Structure} {M : Type} [L.Structure M] (f : A ↪[L] M)
    (h : C.Strong f) : C.Strong (Embedding.refl L A) :=
  strong_of_comp hC (Embedding.refl L A) f (by simpa using h)

/-- A universal formula holds in the union of a chain if it holds in cofinally many members. -/
lemma univ_union {M : Type} [L.Structure M] (S : ℕ → L.Substructure M) (hS : Monotone S) (hU : ∀ x, ∃ n, x ∈ S n)
    {α : Type} [Finite α] {n : ℕ} (φ : L.BoundedFormula α n) (h : φ.IsUniversal) :
    ∀ (v : α → M) (xs : Fin n → M),
      (∀ m, ∃ k, m ≤ k ∧ ∃ (v' : α → S k) (xs' : Fin n → S k), (∀ a, (v' a : M) = v a) ∧ (∀ a, (xs' a : M) = xs a) ∧
        φ.Realize v' xs') → φ.Realize v xs := by
  induction h with
  | of_isQF hq =>
    intro v xs h
    obtain ⟨k, -, v', xs', h1, h2, h3⟩ := h 0
    have := (hq.realize_embedding (S k).subtype (v := v') (xs := xs')).mpr h3
    convert this using 1
    · funext a; exact (h1 a).symm
    · funext a; exact (h2 a).symm
  | @all n φ h ih =>
    intro v xs h
    rw [BoundedFormula.realize_all]
    intro x
    refine ih v (Fin.snoc xs x) fun m => ?_
    obtain ⟨j, hj⟩ := hU x
    obtain ⟨k, hk, v', xs', h1, h2, h3⟩ := h (max m j)
    have hx : x ∈ S k := hS ((le_max_right _ _).trans hk) hj
    refine ⟨k, (le_max_left _ _).trans hk, v', Fin.snoc xs' ⟨x, hx⟩, h1, ?_, ?_⟩
    · intro a
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp
      · simp [h2]
    · rw [BoundedFormula.realize_all] at h3
      exact h3 _


/-- The union-of-a-chain half of being generic. -/
structure Chain (C : Cls L) {M : Type} [L.Structure M] (S : ℕ → L.Substructure M) : Prop where
  cover : ∀ x, ∃ n, x ∈ S n
  mem : ∀ n, (⟨S n, inferInstance⟩ : Bundled.{0} L.Structure) ∈ C.K
  strong : ∀ m n, m ≤ n → ∃ h : S m ≤ S n, C.Strong (A := ⟨S m, inferInstance⟩) (Substructure.inclusion h)

variable {M N : Type} [L.Structure M] [L.Structure N] {S : ℕ → L.Substructure M}

lemma Chain.mono (h : Chain C S) : Monotone S := fun m n hmn => (h.strong m n hmn).1

lemma Chain.of_cofinal (hC : C.IsSmooth) (h : Chain C S) {A : Bundled.{0} L.Structure} (hA : A ∈ C.K) (f : A ↪[L] M)
    (hf : ∀ m, ∃ k, m ≤ k ∧ ∃ f' : A ↪[L] S k, C.Strong f' ∧ (S k).subtype.comp f' = f) : C.Strong f := by
  intro φ hφ
  haveI := hC.finite A hA
  refine univ_union S h.mono h.cover φ (hC.universal A φ hφ) f default fun m => ?_
  obtain ⟨k, hk, f', h1, h2⟩ := hf m
  refine ⟨k, hk, f', default, fun a => ?_, fun a => a.elim0, h1 φ hφ⟩
  rw [← h2]; rfl

lemma Chain.sub (hC : C.IsSmooth) (h : Chain C S) (n : ℕ) : C.Strong (A := ⟨S n, inferInstance⟩) (S n).subtype := by
  refine h.of_cofinal hC (h.mem n) _ fun m => ?_
  obtain ⟨h1, h2⟩ := h.strong n (max m n) (le_max_right _ _)
  exact ⟨_, le_max_left _ _, _, h2, by ext; rfl⟩

lemma Chain.range_le (h : Chain C S) {A : Type} [Finite A] (f : A → M) : ∃ n, ∀ k, n ≤ k → ∀ a, f a ∈ S k := by
  choose g hg using fun a => h.cover (f a)
  obtain ⟨n, hn⟩ := (Set.finite_range g).bddAbove
  exact ⟨n, fun k hk a => h.mono ((hn ⟨a, rfl⟩).trans hk) (hg a)⟩

lemma Chain.lift (hC : C.IsSmooth) (h : Chain C S) {A : Bundled.{0} L.Structure} (hA : A ∈ C.K) (f : A ↪[L] M)
    (hf : C.Strong f) : ∃ n, ∀ k, n ≤ k → ∃ f' : A ↪[L] S k, C.Strong f' ∧ (S k).subtype.comp f' = f := by
  haveI := hC.finite A hA
  obtain ⟨n, hn⟩ := h.range_le f
  refine ⟨n, fun k hk => ⟨Embedding.codRestrict (S k) f (hn k hk), ?_, by ext; rfl⟩⟩
  exact strong_of_comp hC _ (S k).subtype hf

lemma Chain.trans (hC : C.IsSmooth) (h : Chain C S) {A B : Bundled.{0} L.Structure} (hA : A ∈ C.K) (hB : B ∈ C.K)
    (f : A ↪[L] B) (g : B ↪[L] M) (hf : C.Strong f) (hg : C.Strong g) : C.Strong (g.comp f) := by
  obtain ⟨n, hn⟩ := h.lift hC hB g hg
  refine h.of_cofinal hC hA _ fun m => ?_
  obtain ⟨g', h1, h2⟩ := hn (max m n) (le_max_right _ _)
  exact ⟨_, le_max_left _ _, g'.comp f, hC.trans A hA B hB _ (h.mem _) f g' hf h1, by rw [← h2]; ext; rfl⟩

lemma emb_empty_eq {A : Type} [L.Structure A] [IsEmpty A] (f g : A ↪[L] M) : f = g := by
  ext a; exact isEmptyElim a

lemma Chain.empty (hC : C.IsSmooth) (h : Chain C S) : ∃ E ∈ C.K, IsEmpty E ∧ ∃ f : E ↪[L] M, C.Strong f := by
  obtain ⟨E, hE, he, hs⟩ := hC.empty
  haveI := he
  obtain ⟨f, -⟩ := hs _ (h.mem 0)
  refine ⟨E, hE, he, (S 0).subtype.comp f, h.of_cofinal hC hE _ fun m => ?_⟩
  obtain ⟨g, hg⟩ := hs _ (h.mem m)
  exact ⟨m, le_rfl, g, hg, emb_empty_eq _ _⟩

lemma IsGeneric.chain (h : C.IsGeneric M) : ∃ S : ℕ → L.Substructure M, Chain C S := by
  obtain ⟨⟨S, h1, h2, h3⟩, -⟩ := h
  exact ⟨S, h1, h2, h3⟩

lemma IsGeneric.exists_emb (hC : C.IsSmooth) (h : C.IsGeneric M) {B : Bundled.{0} L.Structure} (hB : B ∈ C.K) :
    ∃ g : B ↪[L] M, C.Strong g := by
  obtain ⟨S, hS⟩ := IsGeneric.chain h
  obtain ⟨E, hE, he, f, hf⟩ := hS.empty hC
  obtain ⟨E', hE', he', hs⟩ := hC.empty
  haveI := he; haveI := he'
  obtain ⟨u, hu⟩ := hs E hE
  obtain ⟨g, hg⟩ := hs B hB
  obtain ⟨k, hk, -⟩ := h.2 E' hE' B hB (f.comp u) g (hS.trans hC hE' hE u f hu hf) hg
  exact ⟨k, hk⟩

lemma generic_AP (hC : C.IsSmooth) (h : C.IsGeneric M) : C.AP := by
  intro A hA B hB D hD f g hf hg
  obtain ⟨S, hS⟩ := IsGeneric.chain h
  obtain ⟨b, hb⟩ := IsGeneric.exists_emb hC h hB
  obtain ⟨d, hd, hd2⟩ := h.2 A hA D hD (b.comp f) g (hS.trans hC hA hB f b hf hb) hg
  obtain ⟨n₁, h1⟩ := hS.lift hC hB b hb
  obtain ⟨n₂, h2⟩ := hS.lift hC hD d hd
  obtain ⟨u, hu, hu2⟩ := h1 (max n₁ n₂) (le_max_left _ _)
  obtain ⟨v, hv, hv2⟩ := h2 (max n₁ n₂) (le_max_right _ _)
  refine ⟨_, hS.mem _, u, v, hu, hv, ?_⟩
  refine (Embedding.comp_injective (S (max n₁ n₂)).subtype) ?_
  change (S _).subtype.comp (u.comp f) = (S _).subtype.comp (v.comp g)
  rw [← Embedding.comp_assoc, ← Embedding.comp_assoc, hu2, hv2, hd2]

lemma chain_countable (hC : C.IsSmooth) (h : Chain C S) : Countable M := by
  have : (Set.univ : Set M) = ⋃ n, (S n : Set M) := by
    ext x; simpa using h.cover x
  rw [← Set.countable_univ_iff, this]
  refine Set.countable_iUnion fun n => ?_
  haveI : Finite (S n) := hC.finite _ (h.mem n)
  exact (Set.toFinite (S n : Set M)).countable

lemma generic_types (hC : C.IsSmooth) (h : C.IsGeneric M) : C.CountablyManyTypes := by
  obtain ⟨S, hS⟩ := IsGeneric.chain h
  haveI := chain_countable hC hS
  obtain ⟨t, ht⟩ := exists_surjective_nat (Finset M)
  refine ⟨fun n => ⟨Substructure.closure L (t n : Set M), inferInstance⟩, fun A hA => ?_⟩
  obtain ⟨g, -⟩ := IsGeneric.exists_emb hC h hA
  haveI := hC.finite A hA
  obtain ⟨n, hn⟩ := ht (Set.finite_range g).toFinset
  refine ⟨n, ?_⟩
  have : Substructure.closure L (t n : Set M) = g.toHom.range := by
    rw [hn, Set.Finite.coe_toFinset]
    exact Substructure.closure_eq g.toHom.range
  have key : ∀ T : L.Substructure M, T = g.toHom.range → Nonempty (A ≃[L] T) := by
    rintro _ rfl; exact ⟨g.equivRange⟩
  exact key _ this
end basic


section unique
variable {L : FirstOrder.Language.{0, 0}} {C : Cls L} {M N : Type} [L.Structure M] [L.Structure N]

/-- A finite strong partial isomorphism. -/
structure PI (C : Cls L) (M N : Type) [L.Structure M] [L.Structure N] where
  A : Bundled.{0} L.Structure
  mem : A ∈ C.K
  f : A ↪[L] M
  g : A ↪[L] N
  sf : C.Strong f
  sg : C.Strong g

def PI.Le (P Q : PI C M N) : Prop := ∃ j : P.A ↪[L] Q.A, Q.f.comp j = P.f ∧ Q.g.comp j = P.g

lemma PI.Le.trans {P Q R : PI C M N} (h : P.Le Q) (h' : Q.Le R) : P.Le R := by
  obtain ⟨j, h1, h2⟩ := h
  obtain ⟨k, h3, h4⟩ := h'
  exact ⟨k.comp j, by rw [← Embedding.comp_assoc, h3, h1], by rw [← Embedding.comp_assoc, h4, h2]⟩

def PI.swap (P : PI C M N) : PI C N M := ⟨P.A, P.mem, P.g, P.f, P.sg, P.sf⟩

lemma PI.fwd (hC : C.IsSmooth) {S : ℕ → L.Substructure M} (hS : Chain C S) (hN : C.IsGeneric N) (P : PI C M N) (n : ℕ) :
    ∃ Q : PI C M N, P.Le Q ∧ ∀ x ∈ S n, x ∈ Set.range Q.f := by
  obtain ⟨k, hk⟩ := hS.lift hC P.mem P.f P.sf
  obtain ⟨f', h1, h2⟩ := hk (max k n) (le_max_left _ _)
  obtain ⟨h, h3, h4⟩ := hN.2 P.A P.mem _ (hS.mem (max k n)) P.g f' P.sg h1
  exact ⟨⟨_, hS.mem _, (S _).subtype, h, hS.sub hC _, h3⟩, ⟨f', h2, h4⟩,
    fun x hx => ⟨⟨x, hS.mono (le_max_right _ _) hx⟩, rfl⟩⟩

lemma PI.step (hC : C.IsSmooth) (hM : C.IsGeneric M) (hN : C.IsGeneric N) {S : ℕ → L.Substructure M} (hS : Chain C S)
    {T : ℕ → L.Substructure N} (hT : Chain C T) (P : PI C M N) (n : ℕ) :
    ∃ Q : PI C M N, P.Le Q ∧ (∀ x ∈ S n, x ∈ Set.range Q.f) ∧ ∀ y ∈ T n, y ∈ Set.range Q.g := by
  obtain ⟨Q, h1, h2⟩ := PI.fwd hC hS hN P n
  obtain ⟨R, ⟨j, h3, h4⟩, h5⟩ := PI.fwd hC hT hM Q.swap n
  refine ⟨R.swap, h1.trans ⟨j, h4, h3⟩, fun x hx => ?_, h5⟩
  obtain ⟨a, ha⟩ := h2 x hx
  exact ⟨j a, by rw [← ha]; exact DFunLike.congr_fun h4 a⟩

theorem generic_unique [L.IsRelational] (hC : C.IsSmooth) (hM : C.IsGeneric M) (hN : C.IsGeneric N) : Nonempty (M ≃[L] N) := by
  obtain ⟨S, hS⟩ := IsGeneric.chain hM
  obtain ⟨T, hT⟩ := IsGeneric.chain hN
  obtain ⟨P₀⟩ : Nonempty (PI C M N) := by
    obtain ⟨E, hE, he, hs⟩ := hC.empty
    obtain ⟨f, hf⟩ := IsGeneric.exists_emb hC hM hE
    obtain ⟨g, hg⟩ := IsGeneric.exists_emb hC hN hE
    exact ⟨⟨E, hE, f, g, hf, hg⟩⟩
  choose nx h1 h2 h3 using fun P : PI C M N => fun n => PI.step hC hM hN hS hT P n
  let st : ℕ → PI C M N := fun n => Nat.rec P₀ (fun n P => nx P n) n
  have hst : ∀ n, st (n + 1) = nx (st n) n := fun _ => rfl
  have hle : ∀ m n, m ≤ n → (st m).Le (st n) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨Embedding.refl L _, by ext; rfl, by ext; rfl⟩
    | succ n _ ih => exact ih.trans (h1 _ _)
  have cS : ∀ x, ∃ n, ∃ a : (st n).A, (st n).f a = x := fun x => by
    obtain ⟨n, hn⟩ := hS.cover x
    exact ⟨n + 1, h2 _ _ x hn⟩
  have cT : ∀ y, ∃ n, ∃ a : (st n).A, (st n).g a = y := fun y => by
    obtain ⟨n, hn⟩ := hT.cover y
    exact ⟨n + 1, h3 _ _ y hn⟩
  choose nM aM hM' using cS
  choose nN aN hN' using cT
  have up : ∀ m n, m ≤ n → ∀ a : (st m).A, ∃ b : (st n).A, (st n).f b = (st m).f a ∧ (st n).g b = (st m).g a := by
    intro m n hmn a
    obtain ⟨j, j1, j2⟩ := hle m n hmn
    exact ⟨j a, DFunLike.congr_fun j1 a, DFunLike.congr_fun j2 a⟩
  have key : ∀ m n (a : (st m).A) (b : (st n).A), (st m).f a = (st n).f b ↔ (st m).g a = (st n).g b := by
    intro m n a b
    obtain ⟨a', a1, a2⟩ := up m (max m n) (le_max_left _ _) a
    obtain ⟨b', b1, b2⟩ := up n (max m n) (le_max_right _ _) b
    rw [← a1, ← a2, ← b1, ← b2, (st _).f.injective.eq_iff, (st _).g.injective.eq_iff]
  let e : M ≃ N :=
    { toFun := fun x => (st (nM x)).g (aM x)
      invFun := fun y => (st (nN y)).f (aN y)
      left_inv := fun x => by
        have := (key (nN ((st (nM x)).g (aM x))) (nM x) (aN _) (aM x)).mpr (hN' _)
        exact this.trans (hM' x)
      right_inv := fun y => by
        have := (key (nM ((st (nN y)).f (aN y))) (nN y) (aM _) (aN y)).mp (hM' _)
        exact this.trans (hN' y) }
  refine ⟨⟨e, fun {n} F => isEmptyElim F, fun {k} r xs => ?_⟩⟩
  obtain ⟨n, hn⟩ := (Set.finite_range fun i => nM (xs i)).bddAbove
  choose as h5 h6 using fun i => up (nM (xs i)) n (hn ⟨i, rfl⟩) (aM (xs i))
  have e1 : xs = (st n).f ∘ as := by funext i; exact ((h5 i).trans (hM' _)).symm
  have e2 : e ∘ xs = (st n).g ∘ as := by funext i; exact (h6 i).symm
  change Structure.RelMap r (e ∘ xs) ↔ _
  rw [e2, (st n).g.map_rel]
  conv_rhs => rw [e1]
  exact ((st n).f.map_rel r as).symm
end unique


section exist
variable {L : FirstOrder.Language.{0, 0}} {C : Cls L}

lemma AP_refl (hC : C.IsSmooth) (hAP : C.AP) {A : Bundled.{0} L.Structure} (hA : A ∈ C.K) :
    C.Strong (Embedding.refl L A) := by
  obtain ⟨E, hE, he, hs⟩ := hC.empty
  obtain ⟨f, hf⟩ := hs A hA
  obtain ⟨D, -, u, -, hu, -⟩ := hAP E hE A hA A hA f f hf hf
  exact strong_refl_of hC u hu

lemma many_tasks (hC : C.IsSmooth) (hAP : C.AP) {ι : Type} [Finite ι] {A : Bundled.{0} L.Structure} (hA : A ∈ C.K)
    (X Y : ι → Bundled.{0} L.Structure) (hX : ∀ i, X i ∈ C.K) (hY : ∀ i, Y i ∈ C.K) (g : ∀ i, X i ↪[L] Y i) (u : ∀ i, X i ↪[L] A)
    (hg : ∀ i, C.Strong (g i)) (hu : ∀ i, C.Strong (u i)) :
    ∃ D ∈ C.K, ∃ j : A ↪[L] D, C.Strong j ∧ ∀ i, ∃ h : Y i ↪[L] D, C.Strong h ∧ h.comp (g i) = j.comp (u i) := by
  classical
  haveI := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ D ∈ C.K, ∃ j : A ↪[L] D, C.Strong j ∧ ∀ i ∈ s, ∃ h : Y i ↪[L] D, C.Strong h ∧
      h.comp (g i) = j.comp (u i) by
    obtain ⟨D, h1, j, h2, h3⟩ := H Finset.univ
    exact ⟨D, h1, j, h2, fun i => h3 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨A, hA, Embedding.refl L A, AP_refl hC hAP hA, by simp⟩
  | insert i s _ ih =>
    obtain ⟨D, h1, j, h2, h3⟩ := ih
    obtain ⟨D', h4, h, j', h5, h6, h7⟩ := hAP (X i) (hX i) (Y i) (hY i) D h1 (g i) (j.comp (u i)) (hg i)
      (hC.trans _ (hX i) _ hA _ h1 _ _ (hu i) h2)
    refine ⟨D', h4, j'.comp j, hC.trans _ hA _ h1 _ h4 _ _ h2 h6, fun i' hi' => ?_⟩
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact ⟨h, h5, h7⟩
    · obtain ⟨k, h8, h9⟩ := h3 i' hi'
      exact ⟨j'.comp k, hC.trans _ (hY i') _ h1 _ h4 _ _ h8 h6, by
        rw [Embedding.comp_assoc, h9, Embedding.comp_assoc]⟩

/-- One stage of the construction: all tasks between the first `n` types. -/
lemma stage (hC : C.IsSmooth) (hAP : C.AP) (T : ℕ → Bundled.{0} L.Structure) (n : ℕ) {A : Bundled.{0} L.Structure}
    (hA : A ∈ C.K) : ∃ D ∈ C.K, ∃ j : A ↪[L] D, C.Strong j ∧ ∀ a b, a < n → b < n → T a ∈ C.K → T b ∈ C.K →
      ∀ (g : T a ↪[L] T b) (u : T a ↪[L] A), C.Strong g → C.Strong u →
        ∃ h : T b ↪[L] D, C.Strong h ∧ h.comp g = j.comp u := by
  classical
  let I := Σ p : {p : Fin n × Fin n // T p.1 ∈ C.K ∧ T p.2 ∈ C.K},
    {gu : (T p.1.1 ↪[L] T p.1.2) × (T p.1.1 ↪[L] A) // C.Strong gu.1 ∧ C.Strong gu.2}
  haveI := hC.finite A hA
  have fe : ∀ X Y : Bundled.{0} L.Structure, Finite X → Finite Y → Finite (X ↪[L] Y) := fun X Y _ _ =>
    Finite.of_injective (fun f => (f : X → Y)) DFunLike.coe_injective
  haveI : ∀ p : {p : Fin n × Fin n // T p.1 ∈ C.K ∧ T p.2 ∈ C.K},
      Finite {gu : (T p.1.1 ↪[L] T p.1.2) × (T p.1.1 ↪[L] A) // C.Strong gu.1 ∧ C.Strong gu.2} := fun p => by
    haveI := hC.finite _ p.2.1
    haveI := hC.finite _ p.2.2
    haveI := fe (T p.1.1) (T p.1.2) inferInstance inferInstance
    haveI := fe (T p.1.1) A inferInstance inferInstance
    infer_instance
  haveI : Finite I := inferInstance
  obtain ⟨D, h1, j, h2, h3⟩ := many_tasks hC hAP (ι := I) hA (fun i => T i.1.1.1) (fun i => T i.1.1.2) (fun i => i.1.2.1)
    (fun i => i.1.2.2) (fun i => i.2.1.1) (fun i => i.2.1.2) (fun i => i.2.2.1) (fun i => i.2.2.2)
  refine ⟨D, h1, j, h2, fun a b ha hb hTa hTb g u hg hu => ?_⟩
  exact h3 ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), hTa, hTb⟩, ⟨(g, u), hg, hu⟩⟩

theorem generic_exists (hC : C.IsSmooth) (hAP : C.AP) (hT : C.CountablyManyTypes) : C.HasGeneric := by
  obtain ⟨T, hT⟩ := hT
  obtain ⟨E₀, hE₀, -⟩ := hC.empty
  choose nx nxK j hj ht using fun (n : ℕ) (A : {A // A ∈ C.K}) => stage hC hAP T n A.2
  let st : ℕ → {A // A ∈ C.K} := fun n => Nat.rec ⟨E₀, hE₀⟩ (fun n A => ⟨nx n A, nxK n A⟩) n
  let G : ℕ → Type := fun n => (st n).1
  let f' : ∀ n, G n ↪[L] G (n + 1) := fun n => j n (st n)
  have hf' : ∀ n, C.Strong (A := (st n).1) (f' n) := fun n => hj n (st n)
  let F : ∀ m n, m ≤ n → G m ↪[L] G n := fun m n h => DirectedSystem.natLERec f' m n h
  have hF : ∀ m n (h : m ≤ n), C.Strong (A := (st m).1) (F m n h) := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base =>
      have : F m m le_rfl = Embedding.refl L (G m) := by
        ext x
        simp only [F, DirectedSystem.coe_natLERec]
        exact Nat.leRecOn_self x
      rw [this]; exact AP_refl hC hAP (st m).2
    | succ n h ih =>
      have : F m (n + 1) (h.trans (Nat.le_succ n)) = (f' n).comp (F m n h) := by
        ext x
        simp only [F, DirectedSystem.coe_natLERec, Embedding.comp_apply]
        exact Nat.leRecOn_succ h x
      rw [this]
      exact hC.trans _ (st m).2 _ (st n).2 _ (st (n + 1)).2 _ _ ih (hf' n)
  let M := FirstOrder.Language.DirectLimit G F
  let o : ∀ n, G n ↪[L] M := fun n => FirstOrder.Language.DirectLimit.of L ℕ G F n
  have ho : ∀ m n (h : m ≤ n), (o n).comp (F m n h) = o m := fun m n h => by
    ext x; exact FirstOrder.Language.DirectLimit.of_f
  let S : ℕ → L.Substructure M := fun n => (o n).toHom.range
  have hSK : ∀ n, (⟨S n, inferInstance⟩ : Bundled.{0} L.Structure) ∈ C.K := fun n =>
    hC.iso (st n).1 _ ⟨(o n).equivRange⟩ (st n).2
  have hle : ∀ m n, m ≤ n → S m ≤ S n := by
    rintro m n h _ ⟨x, rfl⟩
    exact ⟨F m n h x, DFunLike.congr_fun (ho m n h) x⟩
  have hS : Chain C S := by
    refine ⟨fun x => ?_, hSK, fun m n h => ⟨hle m n h, ?_⟩⟩
    · obtain ⟨n, y, hy⟩ := FirstOrder.Language.DirectLimit.exists_of x
      exact ⟨n, y, hy⟩
    · have h1 := strong_equiv_left' hC (A := (st m).1) (B := ⟨S m, inferInstance⟩) ((o m).equivRange) _
        (strong_comp_equiv _ ((o n).equivRange) (hF m n h))
      convert h1 using 1
      ext x
      obtain ⟨y, rfl⟩ := (o m).equivRange.surjective x
      have := DFunLike.congr_fun (ho m n h) y
      have e : (o m).equivRange.symm ((o m).equivRange y) = y := FirstOrder.Language.Equiv.symm_apply_apply _ y
      change o m y = o n (F m n h ((o m).equivRange.symm ((o m).equivRange y)))
      rw [e]; exact this.symm
  refine ⟨M, inferInstance, ⟨S, hS.cover, hS.mem, hS.strong⟩, fun A hA B hB f g hf hg => ?_⟩
  obtain ⟨a, ⟨eA⟩⟩ := hT A hA
  obtain ⟨b, ⟨eB⟩⟩ := hT B hB
  have hTa := hC.iso _ _ ⟨eA⟩ hA
  have hTb := hC.iso _ _ ⟨eB⟩ hB
  obtain ⟨n₀, hn₀⟩ := hS.lift hC hA f hf
  set n := max n₀ (max (a + 1) (b + 1)) with hn
  obtain ⟨f₁, h1, h2⟩ := hn₀ n (le_max_left _ _)
  -- the task at stage `n`
  let g' : T a ↪[L] T b := (eB.toEmbedding.comp g).comp eA.symm.toEmbedding
  have hg' : C.Strong g' := strong_equiv_left' hC eA _ (strong_comp_equiv _ eB hg)
  let u : T a ↪[L] (st n).1 := ((o n).equivRange.symm.toEmbedding.comp f₁).comp eA.symm.toEmbedding
  have hu : C.Strong u := strong_equiv_left' hC eA _ (strong_comp_equiv _ (o n).equivRange.symm h1)
  obtain ⟨h, h3, h4⟩ := ht n (st n) a b (by omega) (by omega) hTa hTb g' u hg' hu
  have h5 : C.Strong (A := (st (n + 1)).1) (o (n + 1)) := by
    have := strong_equiv_left hC (A := (st (n + 1)).1) (B := ⟨S (n + 1), inferInstance⟩) ((o (n + 1)).equivRange) _
      (hS.sub hC (n + 1))
    rwa [Embedding.subtype_equivRange] at this
  refine ⟨((o (n + 1)).comp h).comp eB.toEmbedding, ?_, ?_⟩
  · exact strong_equiv_left hC eB _ (hS.trans hC hTb (st (n + 1)).2 h (o (n + 1)) h3 h5)
  · ext x
    have e1 : h (g' (eA x)) = f' n (u (eA x)) := DFunLike.congr_fun h4 (eA x)
    have e2 : g' (eA x) = eB (g x) := by simp [g']
    have e3 : o n (u (eA x)) = f x := by
      have : u (eA x) = (o n).equivRange.symm (f₁ x) := by simp [u]
      rw [this, ← h2]
      have h6 := (o n).equivRange_apply ((o n).equivRange.symm (f₁ x))
      rw [FirstOrder.Language.Equiv.apply_symm_apply] at h6
      exact h6.symm
    have e4 : o (n + 1) (f' n (u (eA x))) = o n (u (eA x)) := by
      have h7 := DFunLike.congr_fun (ho n (n + 1) (Nat.le_succ n)) (u (eA x))
      have h8 : F n (n + 1) (Nat.le_succ n) (u (eA x)) = f' n (u (eA x)) := by
        simp only [F, DirectedSystem.coe_natLERec]
        exact Nat.leRecOn_succ' _
      rw [← h7, ← h8]; rfl
    change o (n + 1) (h (eB (g x))) = f x
    rw [← e2, e1, e4, e3]

theorem generic_iff (hC : C.IsSmooth) : C.HasGeneric ↔ C.AP ∧ C.CountablyManyTypes := by
  constructor
  · rintro ⟨M, _, h⟩
    exact ⟨generic_AP hC h, generic_types hC h⟩
  · rintro ⟨h1, h2⟩
    exact generic_exists hC h1 h2
end exist


section merge
variable {ι : Type} {L : ι → FirstOrder.Language.{0, 0}} {C : ∀ i, Cls (L i)}

lemma onTerm_relabel {L₁ L₂ : FirstOrder.Language.{0, 0}} (p : L₁ →ᴸ L₂) {α β : Type} (g : α → β) (t : L₁.Term α) :
    p.onTerm (t.relabel g) = (p.onTerm t).relabel g := by
  induction t with
  | var => rfl
  | func f ts ih => simp only [Term.relabel, LHom.onTerm, ih]

lemma onFormula_relabel {L₁ L₂ : FirstOrder.Language.{0, 0}} (p : L₁ →ᴸ L₂) {α β : Type} (g : α ≃ β) {n : ℕ}
    (φ : L₁.BoundedFormula α n) :
    p.onBoundedFormula (BoundedFormula.relabelEquiv g φ) = BoundedFormula.relabelEquiv g (p.onBoundedFormula φ) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk, BoundedFormula.mapTermRel,
      LHom.onBoundedFormula, BoundedFormula.mapTermRelEquiv_apply, Term.relabelEquiv, onTerm_relabel, Term.bdEqual]
  | rel R ts =>
    simp only [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk, BoundedFormula.mapTermRel,
      LHom.onBoundedFormula, BoundedFormula.mapTermRelEquiv_apply, Term.relabelEquiv, Relations.boundedFormula,
      Function.comp_def, onTerm_relabel]
    rfl
  | imp _ _ ih1 ih2 =>
    simp only [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv_apply, BoundedFormula.mapTermRel,
      LHom.onBoundedFormula] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | all _ ih =>
    simp only [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv_apply, BoundedFormula.mapTermRel,
      LHom.onBoundedFormula, id] at ih ⊢
    rw [ih]

lemma onFormula_qf {L₁ L₂ : FirstOrder.Language.{0, 0}} (p : L₁ →ᴸ L₂) {α : Type} {n : ℕ} (φ : L₁.BoundedFormula α n)
    (h : φ.IsQF) : (p.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 => exact ih1.imp ih2

lemma onFormula_univ {L₁ L₂ : FirstOrder.Language.{0, 0}} (p : L₁ →ᴸ L₂) {α : Type} {n : ℕ} (φ : L₁.BoundedFormula α n)
    (h : φ.IsUniversal) : (p.onBoundedFormula φ).IsUniversal := by
  induction h with
  | of_isQF h => exact (onFormula_qf p _ h).isUniversal
  | all _ ih => exact ih.all

lemma merge_strong {A B : Bundled.{0} (union L).Structure} (f : A ↪[union L] B) :
    (merge C).Strong f ↔ ∀ i, (C i).Strong (redEmb L i f) := by
  have key : ∀ i (ψ : (L i).Formula A), ((part L i).onFormula ψ).Realize f ↔
      @Formula.Realize (L i) (red L i B) (red L i B).str A ψ f := fun i ψ => by
    letI : (L i).Structure B := (red L i B).str
    haveI : (part L i).IsExpansionOn B := LHom.isExpansionOn_reduct _ _
    exact LHom.realize_onFormula _ ψ
  constructor
  · intro h i ψ hψ
    exact (key i ψ).mp (h _ ⟨i, ψ, hψ, rfl⟩)
  · rintro h _ ⟨i, ψ, hψ, rfl⟩
    exact (key i ψ).mpr (h i ψ hψ)

/-- An isomorphism gives isomorphisms of the reducts. -/
def redEquiv (i : ι) {A B : Bundled.{0} (union L).Structure} (e : A ≃[union L] B) : red L i A ≃[L i] red L i B where
  toEquiv := e.toEquiv
  map_fun' F x := e.map_fun ((part L i).onFunction F) x
  map_rel' R x := e.map_rel ((part L i).onRelation R) x

/-- A structure from structures for all the languages. -/
def glue (N : Type) (S : ∀ i, (L i).Structure N) : Bundled.{0} (union L).Structure :=
  ⟨N, { funMap := fun {_} F => (S F.1).funMap F.2, RelMap := fun {_} R => (S R.1).RelMap R.2 }⟩

lemma red_glue (N : Type) (S : ∀ i, (L i).Structure N) (i : ι) : red L i (glue N S) = ⟨N, S i⟩ := rfl

/-- A map that is an embedding for all the languages is an embedding. -/
def glueEmb [Nonempty ι] {A B : Bundled.{0} (union L).Structure} (f : A → B)
    (h : ∀ i, ∃ g : red L i A ↪[L i] red L i B, ⇑g = f) : A ↪[union L] B where
  toFun := f
  inj' := by
    obtain ⟨g, hg⟩ := h (Classical.arbitrary ι)
    have := g.injective
    rwa [hg] at this
  map_fun' := by
    rintro n ⟨i, F⟩ x
    obtain ⟨g, hg⟩ := h i
    have := g.map_fun F x
    rw [hg] at this
    exact this
  map_rel' := by
    rintro n ⟨i, R⟩ x
    obtain ⟨g, hg⟩ := h i
    have := g.map_rel R x
    rw [hg] at this
    exact this

lemma glueEmb_strong [Nonempty ι] {A B : Bundled.{0} (union L).Structure} (f : A → B)
    (h : ∀ i, ∃ g : red L i A ↪[L i] red L i B, ⇑g = f ∧ (C i).Strong g) :
    ∃ g : A ↪[union L] B, ⇑g = f ∧ (merge C).Strong g := by
  refine ⟨glueEmb f fun i => ⟨(h i).choose, (h i).choose_spec.1⟩, rfl, merge_strong _ |>.mpr fun i => ?_⟩
  obtain ⟨g, h1, h2⟩ := h i
  convert h2 using 1
  ext x
  rw [h1]; rfl

theorem merge_smooth [Nonempty ι] (hC : ∀ i, (C i).IsSmooth) : (merge C).IsSmooth where
  finite A hA := (hC (Classical.arbitrary ι)).finite _ (hA _)
  iso := by
    rintro A B ⟨e⟩ hA i
    exact (hC i).iso _ _ ⟨redEquiv i e⟩ (hA i)
  universal := by
    rintro A _ ⟨i, ψ, hψ, rfl⟩
    exact onFormula_univ _ _ ((hC i).universal _ ψ hψ)
  formulas_iso A B e φ := by
    constructor
    · rintro ⟨i, ψ, hψ, rfl⟩
      exact ⟨i, _, ((hC i).formulas_iso _ _ (redEquiv i e) ψ).mp hψ, (onFormula_relabel _ _ ψ).symm⟩
    · rintro ⟨i, ψ, hψ, h⟩
      refine ⟨i, (BoundedFormula.relabelEquiv e.toEquiv).symm ψ, ((hC i).formulas_iso _ _ (redEquiv i e) _).mpr ?_, ?_⟩
      · have : BoundedFormula.relabelEquiv (redEquiv i e).toEquiv ((BoundedFormula.relabelEquiv e.toEquiv).symm ψ) = ψ :=
          (BoundedFormula.relabelEquiv e.toEquiv).apply_symm_apply ψ
        rwa [this]
      · refine (BoundedFormula.relabelEquiv e.toEquiv).injective ?_
        rw [h]
        have := onFormula_relabel (part L i) e.toEquiv ((BoundedFormula.relabelEquiv e.toEquiv).symm ψ)
        have h2 : BoundedFormula.relabelEquiv e.toEquiv ((BoundedFormula.relabelEquiv e.toEquiv).symm ψ) = ψ :=
          (BoundedFormula.relabelEquiv e.toEquiv).apply_symm_apply ψ
        exact (congrArg _ h2).symm.trans this
  trans A hA B hB D hD f g hf hg := by
    rw [merge_strong] at hf hg ⊢
    intro i
    exact (hC i).trans _ (hA i) _ (hB i) _ (hD i) _ _ (hf i) (hg i)
  empty := by
    choose E hE he hs using fun i => (hC i).empty
    let ε : ∀ i, E i ≃ Empty := fun i => haveI := he i; Equiv.equivOfIsEmpty _ _
    let S : ∀ i, (L i).Structure Empty := fun i => (ε i).inducedStructure
    refine ⟨glue Empty S, fun i => ?_, inferInstanceAs (IsEmpty Empty), fun A hA => ?_⟩
    · exact (hC i).iso (E i) _ ⟨letI := S i; (ε i).inducedStructureEquiv⟩ (hE i)
    · obtain ⟨g, -, hg⟩ := glueEmb_strong (C := C) (A := glue Empty S) (B := A) (fun x : Empty => x.elim) fun i => by
        obtain ⟨f, hf⟩ := hs i _ (hA i)
        letI := S i
        exact ⟨f.comp (ε i).inducedStructureEquiv.symm.toEmbedding, funext fun x : Empty => x.elim,
          strong_equiv_left (hC i) (A := ⟨Empty, S i⟩) _ f hf⟩
      exact ⟨g, hg⟩
end merge


section amalgam

/-- Two maps with the same kernel into finite types of the same size differ by a bijection. -/
lemma same_ker {X P Q : Type} [Finite P] [Finite Q] (hc : Nat.card P = Nat.card Q) (s : X → P) (t : X → Q)
    (h : ∀ x y, s x = s y ↔ t x = t y) : ∃ σ : P ≃ Q, ∀ x, σ (s x) = t x := by
  classical
  obtain ⟨ε⟩ : Nonempty (P ≃ Q) := ⟨(Finite.equivFin P).trans ((finCongr hc).trans (Finite.equivFin Q).symm)⟩
  haveI := Fintype.ofFinite Q
  let F : {y // y ∈ Set.range fun x => ε (s x)} → {y // y ∈ Set.range t} := fun y => ⟨t y.2.choose, _, rfl⟩
  have hF : ∀ x, F ⟨ε (s x), x, rfl⟩ = ⟨t x, x, rfl⟩ := fun x => by
    refine Subtype.ext ?_
    have := (⟨x, rfl⟩ : ε (s x) ∈ Set.range fun x => ε (s x)).choose_spec
    exact (h _ _).mp (ε.injective this)
  have hb : Function.Bijective F := by
    constructor
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ hxy
      have := hF x
      have h2 := hF y
      simp only at hxy
      rw [hxy, h2] at this
      have h3 := (h y x).mpr (Subtype.ext_iff.mp this)
      simp [h3]
    · rintro ⟨_, x, rfl⟩
      exact ⟨_, hF x⟩
  refine ⟨ε.trans (Equiv.ofBijective F hb).extendSubtype, fun x => ?_⟩
  exact (Equiv.extendSubtype_apply_of_mem (Equiv.ofBijective F hb) (ε (s x)) ⟨x, rfl⟩).trans (Subtype.ext_iff.mp (hF x))

variable {ι : Type} {L : ι → FirstOrder.Language.{0, 0}} {C : ∀ i, Cls (L i)}

lemma kernel_eq {M : FirstOrder.Language.{0, 0}} {K : Cls M} {A B D E : Bundled.{0} M.Structure} {f : A ↪[M] B}
    {g : A ↪[M] D} {u : B ↪[M] E} {v : D ↪[M] E} (h : K.IsDisjointAmalgam f g u v) (b : B) (d : D) :
    u b = v d ↔ ∃ a, f a = b ∧ g a = d := by
  obtain ⟨-, -, h3, h4⟩ := h
  constructor
  · intro hb
    have : u b ∈ Set.range (u.comp f) := h4 ▸ ⟨⟨b, rfl⟩, ⟨d, hb.symm⟩⟩
    obtain ⟨a, ha⟩ := this
    refine ⟨a, u.injective ha, v.injective ?_⟩
    rw [← hb, ← ha, h3]; rfl
  · rintro ⟨a, rfl, rfl⟩
    exact DFunLike.congr_fun h3 a

lemma glue_amalgam [Nonempty ι] (hC : ∀ i, (C i).IsSmooth) {A B D : Bundled.{0} (union L).Structure}
    (f : A ↪[union L] B) (g : A ↪[union L] D) (E : ∀ i, Bundled.{0} (L i).Structure) (hE : ∀ i, E i ∈ (C i).K)
    (u : ∀ i, red L i B ↪[L i] E i) (v : ∀ i, red L i D ↪[L i] E i)
    (h : ∀ i, (C i).IsDisjointAmalgam (redEmb L i f) (redEmb L i g) (u i) (v i))
    (hc : ∀ i j, Nat.card (E i) = Nat.card (E j)) :
    ∃ E' ∈ (merge C).K, ∃ (u' : B ↪[union L] E') (v' : D ↪[union L] E'), (merge C).IsDisjointAmalgam f g u' v' := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  haveI := fun i => (hC i).finite _ (hE i)
  have key : ∀ i, ∃ σ : E i ≃ E o, (∀ b, σ (u i b) = u o b) ∧ ∀ d, σ (v i d) = v o d := fun i => by
    obtain ⟨σ, hσ⟩ := same_ker (hc i o) (Sum.elim (fun b : B => u i b) fun d : D => v i d)
      (Sum.elim (fun b : B => u o b) fun d : D => v o d) (by
        rintro (x | x) (y | y)
        · exact (u i).injective.eq_iff.trans (u o).injective.eq_iff.symm
        · exact (kernel_eq (h i) x y).trans (kernel_eq (h o) x y).symm
        · exact eq_comm.trans (((kernel_eq (h i) y x).trans (kernel_eq (h o) y x).symm).trans eq_comm)
        · exact (v i).injective.eq_iff.trans (v o).injective.eq_iff.symm)
    exact ⟨σ, fun b => hσ (Sum.inl b), fun d => hσ (Sum.inr d)⟩
  choose σ h1 h2 using key
  have h5 : (Set.range fun b : B => u o b) ∩ (Set.range fun d : D => v o d) = Set.range fun a : A => u o (f a) := (h o).2.2.2
  let S : ∀ i, (L i).Structure (E o) := fun i => (σ i).inducedStructure
  haveI : Nonempty ι := ⟨o⟩
  obtain ⟨u', hu, hu'⟩ := glueEmb_strong (C := C) (A := B) (B := glue (E o) S) (fun b => u o b) fun i => by
    letI := S i
    exact ⟨(σ i).inducedStructureEquiv.toEmbedding.comp (u i), funext fun b => h1 i b, strong_comp_equiv _ _ (h i).1⟩
  obtain ⟨v', hv, hv'⟩ := glueEmb_strong (C := C) (A := D) (B := glue (E o) S) (fun b => v o b) fun i => by
    letI := S i
    exact ⟨(σ i).inducedStructureEquiv.toEmbedding.comp (v i), funext fun b => h2 i b, strong_comp_equiv _ _ (h i).2.1⟩
  obtain ⟨-, -, h3, -⟩ := h o
  refine ⟨glue (E o) S, fun i => ?_, u', v', hu', hv', ?_, ?_⟩
  · exact (hC i).iso (E i) _ ⟨letI := S i; (σ i).inducedStructureEquiv⟩ (hE i)
  · refine DFunLike.ext _ _ fun a => ?_
    have := DFunLike.congr_fun h3 a
    exact (congrFun hu (f a)).trans (this.trans (congrFun hv (g a)).symm)
  · rw [hu, hv]
    exact h5.trans (congrArg Set.range (funext fun a => (congrFun hu (f a)).symm))

lemma merge_DAP_uniform [Nonempty ι] (hC : ∀ i, (C i).IsSmooth) (h : UniformDAP C) : (merge C).DAP := by
  intro A hA B hB D hD f g hf hg
  rw [merge_strong] at hf hg
  obtain ⟨e, -, he⟩ := h.2 (Nat.card A) (Nat.card B) (Nat.card D) (fun i => ⟨_, hA i, rfl⟩) (fun i => ⟨_, hB i, rfl⟩)
    fun i => ⟨_, hD i, rfl⟩
  choose E hE hc u v hu using fun i => he i _ (hA i) _ (hB i) _ (hD i) rfl rfl rfl _ _ (hf i) (hg i)
  exact glue_amalgam hC f g E hE u v hu fun i j => (hc i).trans (hc j).symm

/-- In a relational language every set carries a substructure. -/
def subOf {M : FirstOrder.Language.{0, 0}} [M.IsRelational] {E : Type} [M.Structure E] (s : Set E) : M.Substructure E :=
  ⟨s, fun {_} F => isEmptyElim F⟩

/-- An embedding with values in a set, as an embedding into the substructure. -/
def corestrict {M : FirstOrder.Language.{0, 0}} [M.IsRelational] {B E : Type} [M.Structure B] [M.Structure E]
    (s : Set E) (u : B ↪[M] E) (h : ∀ b, u b ∈ s) : B ↪[M] (subOf s : M.Substructure E) :=
  u.codRestrict (subOf s) h

/-- In a class closed under substructures an amalgam can be cut down to the union of the two parts. -/
lemma cut_amalgam {M : FirstOrder.Language.{0, 0}} [M.IsRelational] {K : Cls M} (hK : K.IsSmooth) (hH : K.Hereditary)
    {A B D E : Bundled.{0} M.Structure} (hE : E ∈ K.K) {f : A ↪[M] B} {g : A ↪[M] D} {u : B ↪[M] E} {v : D ↪[M] E}
    (h : K.IsDisjointAmalgam f g u v) :
    ∃ E' ∈ K.K, ∃ (u' : B ↪[M] E') (v' : D ↪[M] E'), K.IsDisjointAmalgam f g u' v' ∧
      ∀ x : E', (∃ b, u' b = x) ∨ ∃ d, v' d = x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  let s : Set E := Set.range u ∪ Set.range v
  let W : M.Substructure E := subOf s
  let u' : B ↪[M] W := corestrict s u fun b => Or.inl ⟨b, rfl⟩
  let v' : D ↪[M] W := corestrict s v fun b => Or.inr ⟨b, rfl⟩
  refine ⟨⟨W, inferInstance⟩, hH _ E hE ⟨W.subtype⟩, u', v', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact strong_of_comp hK u' W.subtype (by have e : W.subtype.comp u' = u := by ext; rfl
                                             rwa [e])
  · exact strong_of_comp hK v' W.subtype (by have e : W.subtype.comp v' = v := by ext; rfl
                                             rwa [e])
  · refine DFunLike.ext _ _ fun a => ?_
    exact Subtype.ext (a1 := u' (f a)) (a2 := v' (g a)) (DFunLike.congr_fun h3 a)
  · ext x
    constructor
    · rintro ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
      have : (x : E) ∈ Set.range (u.comp f) := h4 ▸ ⟨⟨b, Subtype.ext_iff.mp hb⟩, ⟨d, Subtype.ext_iff.mp hd⟩⟩
      obtain ⟨a, ha⟩ := this
      exact ⟨a, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨f a, rfl⟩, ⟨g a, Subtype.ext (DFunLike.congr_fun h3 a).symm⟩⟩
  · rintro ⟨x, ⟨b, hb⟩ | ⟨d, hd⟩⟩
    · exact Or.inl ⟨b, Subtype.ext hb⟩
    · exact Or.inr ⟨d, Subtype.ext hd⟩

lemma card_eq_of_ker {X P Q : Type} (s : X → P) (t : X → Q) (hs : s.Surjective) (ht : t.Surjective)
    (h : ∀ x y, s x = s y ↔ t x = t y) : Nat.card P = Nat.card Q := by
  have : Setoid.ker s = Setoid.ker t := Setoid.ext fun x y => h x y
  rw [← Nat.card_congr (Setoid.quotientKerEquivOfSurjective s hs), this,
    Nat.card_congr (Setoid.quotientKerEquivOfSurjective t ht)]

lemma merge_DAP_hereditary [Nonempty ι] [∀ i, (L i).IsRelational] (hC : ∀ i, (C i).IsSmooth)
    (h : ∀ i, (C i).Hereditary ∧ (C i).DAP) : (merge C).DAP := by
  intro A hA B hB D hD f g hf hg
  rw [merge_strong] at hf hg
  have key : ∀ i, ∃ E' ∈ (C i).K, ∃ (u' : red L i B ↪[L i] E') (v' : red L i D ↪[L i] E'),
      (C i).IsDisjointAmalgam (redEmb L i f) (redEmb L i g) u' v' ∧ ∀ x : E', (∃ b, u' b = x) ∨ ∃ d, v' d = x := fun i => by
    obtain ⟨E, hE, u, v, hu⟩ := (h i).2 _ (hA i) _ (hB i) _ (hD i) _ _ (hf i) (hg i)
    exact cut_amalgam (hC i) (h i).1 hE hu
  choose E hE u v hu hs using key
  refine glue_amalgam hC f g E hE u v hu fun i j => ?_
  refine card_eq_of_ker (Sum.elim (fun b : B => u i b) fun d : D => v i d) (Sum.elim (fun b : B => u j b) fun d : D => v j d)
    ?_ ?_ ?_
  · intro x
    rcases hs i x with ⟨b, hb⟩ | ⟨b, hb⟩
    exacts [⟨Sum.inl b, hb⟩, ⟨Sum.inr b, hb⟩]
  · intro x
    rcases hs j x with ⟨b, hb⟩ | ⟨b, hb⟩
    exacts [⟨Sum.inl b, hb⟩, ⟨Sum.inr b, hb⟩]
  · rintro (x | x) (y | y)
    · exact (u i).injective.eq_iff.trans (u j).injective.eq_iff.symm
    · exact (kernel_eq (hu i) x y).trans (kernel_eq (hu j) x y).symm
    · exact eq_comm.trans (((kernel_eq (hu i) y x).trans (kernel_eq (hu j) y x).symm).trans eq_comm)
    · exact (v i).injective.eq_iff.trans (v j).injective.eq_iff.symm

lemma DAP_AP {M : FirstOrder.Language.{0, 0}} {K : Cls M} (h : K.DAP) : K.AP := by
  intro A hA B hB D hD f g hf hg
  obtain ⟨E, hE, u, v, h1, h2, h3, -⟩ := h A hA B hB D hD f g hf hg
  exact ⟨E, hE, u, v, h1, h2, h3⟩

lemma types_of_countable {M : FirstOrder.Language.{0, 0}} {K : Cls M} {X : Type} [Countable X]
    (T : X → Bundled.{0} M.Structure) (hK : ∃ E, E ∈ K.K) (h : ∀ A ∈ K.K, ∃ x, Nonempty (A ≃[M] T x)) :
    K.CountablyManyTypes := by
  obtain ⟨E, hE⟩ := hK
  haveI : Nonempty X := ⟨(h E hE).choose⟩
  obtain ⟨e, he⟩ := exists_surjective_nat X
  refine ⟨fun n => T (e n), fun A hA => ?_⟩
  obtain ⟨x, hx⟩ := h A hA
  obtain ⟨n, rfl⟩ := he x
  exact ⟨n, hx⟩

lemma structures_countable {M : FirstOrder.Language.{0, 0}} {K : Cls M} (h : K.CountablyManyTypes) (n : ℕ) :
    {S : M.Structure (Fin n) | (⟨Fin n, S⟩ : Bundled.{0} M.Structure) ∈ K.K}.Countable := by
  obtain ⟨T, hT⟩ := h
  have : {S : M.Structure (Fin n) | (⟨Fin n, S⟩ : Bundled.{0} M.Structure) ∈ K.K} ⊆
      ⋃ m, Set.range fun e : Fin n ≃ T m => e.symm.inducedStructure (L := M) := by
    intro S hS
    obtain ⟨m, ⟨e⟩⟩ := hT _ hS
    refine Set.mem_iUnion.mpr ⟨m, e.toEquiv, ?_⟩
    refine Structure.ext ?_ ?_
    · funext k F x
      exact (e.toEquiv.symm_apply_eq).mpr (e.map_fun F x).symm
    · funext k R x
      exact propext (e.map_rel R x)
  refine (Set.countable_iUnion fun m => ?_).mono this
  by_cases hm : Nonempty (Fin n ≃ T m)
  · obtain ⟨e⟩ := hm
    haveI := Finite.of_equiv _ e
    exact Set.countable_range _
  · haveI := not_nonempty_iff.mp hm
    exact Set.countable_range _

lemma merge_types [Nonempty ι] [Finite ι] (hC : ∀ i, (C i).IsSmooth) (h : ∀ i, (C i).CountablyManyTypes) :
    (merge C).CountablyManyTypes := by
  haveI := fun i n => (structures_countable (h i) n).to_subtype
  obtain ⟨E, hE, -⟩ := (merge_smooth hC).empty
  refine types_of_countable (X := Σ n, ∀ i, {S : (L i).Structure (Fin n) | (⟨Fin n, S⟩ : Bundled.{0} (L i).Structure) ∈ (C i).K})
    (fun x => glue (Fin x.1) fun i => (x.2 i).1) ⟨E, hE⟩ fun A hA => ?_
  haveI := (merge_smooth hC).finite A hA
  let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
  letI S : (union L).Structure (Fin (Nat.card A)) := e.inducedStructure
  let ee : A ≃[union L] (⟨Fin (Nat.card A), S⟩ : Bundled.{0} (union L).Structure) := e.inducedStructureEquiv
  exact ⟨⟨Nat.card A, fun i => ⟨(red L i ⟨_, S⟩).str, (merge_smooth hC).iso A ⟨_, S⟩ ⟨ee⟩ hA i⟩⟩, ⟨ee⟩⟩

end amalgam


theorem merge_part {ι : Type} [Nonempty ι] (L : ι → FirstOrder.Language.{0, 0}) [∀ i, (L i).IsRelational]
    (C : ∀ i, Cls (L i)) (hC : ∀ i, (C i).IsSmooth) :
      (merge C).IsSmooth ∧
      (∀ (A B : Bundled.{0} (union L).Structure) (f : A ↪[union L] B),
        (merge C).Strong f ↔ ∀ i, (C i).Strong (redEmb L i f)) ∧
      (UniformDAP C ∨ (∀ i, (C i).Hereditary ∧ (C i).DAP) →
        (merge C).DAP ∧ ((merge C).HasGeneric ↔ (merge C).CountablyManyTypes)) ∧
      (Finite ι → (∀ i, (C i).HasGeneric) → ((merge C).HasGeneric ↔ (merge C).AP) ∧
        (UniformDAP C ∨ (∀ i, (C i).Hereditary ∧ (C i).DAP) → (merge C).HasGeneric)) := by
  have hm := merge_smooth hC
  have hd : UniformDAP C ∨ (∀ i, (C i).Hereditary ∧ (C i).DAP) → (merge C).DAP := by
    rintro (h | h)
    · exact merge_DAP_uniform hC h
    · exact merge_DAP_hereditary hC h
  refine ⟨hm, fun A B f => merge_strong f, fun h => ⟨hd h, ?_⟩, fun _ hg => ?_⟩
  · rw [generic_iff hm]
    exact ⟨fun h => h.2, fun h' => ⟨DAP_AP (hd h), h'⟩⟩
  · have ht : (merge C).CountablyManyTypes := merge_types hC fun i => ((generic_iff (hC i)).mp (hg i)).2
    have hi : (merge C).HasGeneric ↔ (merge C).AP := by
      rw [generic_iff hm]
      exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
    exact ⟨hi, fun h => hi.mpr (DAP_AP (hd h))⟩

section unary

/-- One relation symbol, unary. -/
inductive UR : ℕ → Type
  | P : UR 1

/-- The language with one unary relation. -/
def U : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, UR⟩

instance : U.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The structure given by a predicate. -/
def ustr {A : Type} (p : A → Prop) : U.Structure A where
  funMap {_} F := isEmptyElim F
  RelMap {_} R := match R with
    | UR.P => fun x => p (x 0)

/-- The predicate of a structure. -/
def pr {A : Type} [U.Structure A] (a : A) : Prop := Structure.RelMap (L := U) UR.P ![a]

lemma rel_pr {A : Type} [U.Structure A] (x : Fin 1 → A) : Structure.RelMap (L := U) UR.P x ↔ pr (x 0) := by
  unfold pr
  rw [show x = ![x 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
  rfl

/-- An injective map that respects the predicates is an embedding. -/
def uemb {A B : Type} [U.Structure A] [U.Structure B] (f : A → B) (hf : Function.Injective f)
    (h : ∀ a, pr (f a) ↔ pr a) : A ↪[U] B where
  toFun := f
  inj' := hf
  map_fun' {_} F := isEmptyElim F
  map_rel' {_} R x := by
    cases R
    exact (rel_pr (f ∘ x)).trans ((h (x 0)).trans (rel_pr x).symm)

lemma emb_pr {A B : Type} [U.Structure A] [U.Structure B] (f : A ↪[U] B) (a : A) : pr (f a) ↔ pr a := by
  have := f.map_rel UR.P ![a]
  rw [rel_pr] at this
  exact this

/-- All finite sets with a unary relation; every embedding is strong. -/
def CU : Cls U := ⟨{A | Finite A}, fun _ => ∅⟩

lemma CU_strong {A : Bundled.{0} U.Structure} {M : Type} [U.Structure M] (f : A ↪[U] M) : CU.Strong f :=
  fun _ h => h.elim

lemma CU_smooth : CU.IsSmooth where
  finite _ h := h
  iso A B := fun ⟨e⟩ h => haveI : Finite A := h; Finite.of_equiv A e.toEquiv
  universal _ _ h := h.elim
  formulas_iso _ _ _ _ := ⟨fun h => h.elim, fun h => h.elim⟩
  trans _ _ _ _ _ _ _ _ _ _ := CU_strong _
  empty := ⟨⟨Empty, ustr fun _ => True⟩, inferInstanceAs (Finite Empty), inferInstanceAs (IsEmpty Empty), fun A _ =>
    ⟨letI := ustr fun _ : Empty => True; uemb (fun x : Empty => x.elim) (fun x : Empty => x.elim) fun x : Empty => x.elim,
      CU_strong _⟩⟩

lemma CU_types : CU.CountablyManyTypes := by
  refine types_of_countable (X := Σ n : ℕ, Fin n → Prop) (fun x => ⟨Fin x.1, ustr x.2⟩)
    ⟨⟨Empty, ustr fun _ => True⟩, inferInstanceAs (Finite Empty)⟩ fun A hA => ?_
  haveI : Finite A := hA
  let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
  letI := ustr fun i => pr (e.symm i)
  refine ⟨⟨Nat.card A, fun i => pr (e.symm i)⟩, ⟨⟨e, fun {_} F => isEmptyElim F, ?_⟩⟩⟩
  rintro _ R x
  cases R
  change pr (e.symm (e (x 0))) ↔ _
  rw [Equiv.symm_apply_apply, rel_pr]

lemma CU_amalgam {A B D : Bundled.{0} U.Structure} [Finite A] [Finite B] [Finite D] (f : A ↪[U] B) (g : A ↪[U] D) :
    ∃ E ∈ CU.K, Nat.card E = Nat.card B + (Nat.card D - Nat.card A) ∧
      ∃ (u : B ↪[U] E) (v : D ↪[U] E), CU.IsDisjointAmalgam f g u v := by
  classical
  let E := B ⊕ {d : D // d ∉ Set.range g}
  letI S : U.Structure E := ustr (Sum.elim (fun b => pr b) fun d => pr d.1)
  let u : B ↪[U] E := uemb Sum.inl Sum.inl_injective fun b => Iff.rfl
  let v₀ : D → E := fun d => if h : d ∈ Set.range g then Sum.inl (f h.choose) else Sum.inr ⟨d, h⟩
  have hv1 : ∀ a, v₀ (g a) = Sum.inl (f a) := fun a => by
    have h : g a ∈ Set.range g := ⟨a, rfl⟩
    have h2 : h.choose = a := g.injective h.choose_spec
    simp only [v₀, dif_pos h, h2]
  have hv2 : ∀ d (h : d ∉ Set.range g), v₀ d = Sum.inr ⟨d, h⟩ := fun d h => by simp only [v₀, dif_neg h]
  have hvi : Function.Injective v₀ := by
    intro x y hxy
    by_cases hx : x ∈ Set.range g <;> by_cases hy : y ∈ Set.range g
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      rw [hv1, hv1] at hxy
      rw [f.injective (Sum.inl_injective hxy)]
    · obtain ⟨a, rfl⟩ := hx
      rw [hv1, hv2 _ hy] at hxy
      cases hxy
    · obtain ⟨a, rfl⟩ := hy
      rw [hv1, hv2 _ hx] at hxy
      cases hxy
    · rw [hv2 _ hx, hv2 _ hy] at hxy
      exact Subtype.ext_iff.mp (Sum.inr_injective hxy)
  let v : D ↪[U] E := uemb v₀ hvi fun d => by
    by_cases hd : d ∈ Set.range g
    · obtain ⟨a, rfl⟩ := hd
      rw [hv1]
      exact (emb_pr f a).trans (emb_pr g a).symm
    · rw [hv2 _ hd]
      exact Iff.rfl
  refine ⟨⟨E, S⟩, inferInstanceAs (Finite E), ?_, u, v, CU_strong _, CU_strong _, ?_, ?_⟩
  · change Nat.card (B ⊕ {d : D // d ∉ Set.range g}) = _
    rw [Nat.card_sum]
    congr 1
    haveI := Fintype.ofFinite D
    haveI := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    congr 1
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofInjective g g.injective)).symm
  · refine DFunLike.ext _ _ fun a => ?_
    exact (hv1 a).symm
  · ext x
    constructor
    · rintro ⟨⟨b, rfl⟩, ⟨d, hd⟩⟩
      by_cases h : d ∈ Set.range g
      · obtain ⟨a, rfl⟩ := h
        exact ⟨a, (hv1 a).symm.trans hd⟩
      · have := (hv2 _ h).symm.trans hd
        cases this
    · rintro ⟨a, rfl⟩
      exact ⟨⟨f a, rfl⟩, ⟨g a, hv1 a⟩⟩

lemma CU_DAP : CU.DAP := by
  intro A hA B hB D hD f g _ _
  haveI : Finite A := hA
  haveI : Finite B := hB
  haveI : Finite D := hD
  obtain ⟨E, hE, -, u, v, h⟩ := CU_amalgam f g
  exact ⟨E, hE, u, v, h⟩

lemma CU_size (n : ℕ) : CU.HasSize n :=
  ⟨⟨Fin n, ustr fun _ => True⟩, inferInstanceAs (Finite (Fin n)), Nat.card_fin n⟩

theorem infinite_family : ∃ (L : ℕ → FirstOrder.Language.{0, 0}) (_ : ∀ i, (L i).IsRelational) (C : ∀ i, Cls (L i)),
      (∀ i, (C i).IsSmooth ∧ (C i).HasGeneric) ∧ UniformDAP C ∧ ¬ (merge C).HasGeneric := by
  refine ⟨fun _ => U, fun _ => inferInstance, fun _ => CU,
    fun _ => ⟨CU_smooth, (generic_iff CU_smooth).mpr ⟨DAP_AP CU_DAP, CU_types⟩⟩, ⟨fun _ _ _ => Iff.rfl, ?_⟩, ?_⟩
  · intro a b d _ _ _
    refine ⟨b + (d - a), fun _ => CU_size _, ?_⟩
    rintro _ A hA B hB D hD rfl rfl rfl f g _ _
    haveI : Finite A := hA
    haveI : Finite B := hB
    haveI : Finite D := hD
    exact CU_amalgam f g
  · rintro ⟨M, _, h⟩
    obtain ⟨T, hT⟩ := generic_types (merge_smooth fun _ => CU_smooth) h
    let P : ∀ i : ℕ, (union fun _ : ℕ => U).Relations 1 := fun i => ⟨i, UR.P⟩
    let s : ℕ → Prop := fun n => ¬ ∃ x : T n, Structure.RelMap (P n) ![x]
    let Q : Bundled.{0} (union fun _ : ℕ => U).Structure := glue Unit fun i => ustr fun _ => s i
    have hQ : ∀ i, Structure.RelMap (P i) (![()] : Fin 1 → Q) ↔ s i := fun i => Iff.rfl
    obtain ⟨n, ⟨e⟩⟩ := hT Q fun i => inferInstanceAs (Finite Unit)
    have key : ∀ y : T n, Structure.RelMap (P n) ![y] ↔ s n := fun y => by
      have h1 := e.map_rel (P n) ![()]
      have h2 : (⇑e ∘ ![()] : Fin 1 → T n) = ![y] := by
        funext i
        rw [Subsingleton.elim i 0]
        change e () = y
        exact (e.apply_eq_iff_eq_symm_apply ).mpr rfl
      rw [h2] at h1
      exact h1.trans (hQ n)
    by_cases hs : s n
    · exact hs ⟨e (), (key _).mpr hs⟩
    · obtain ⟨x, hx⟩ := not_not.mp hs
      exact hs ((key x).mp hx)

end unary


section orders

lemma relabelEquiv_qf {L : FirstOrder.Language.{0, 0}} {α β : Type} (e : α ≃ β) {n : ℕ} (φ : L.BoundedFormula α n)
    (h : φ.IsQF) : (BoundedFormula.relabelEquiv e φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 => exact ih1.imp ih2

lemma relabelEquiv_univ {L : FirstOrder.Language.{0, 0}} {α β : Type} (e : α ≃ β) {n : ℕ} (φ : L.BoundedFormula α n)
    (h : φ.IsUniversal) : (BoundedFormula.relabelEquiv e φ).IsUniversal := by
  induction h with
  | of_isQF h => exact (relabelEquiv_qf e _ h).isUniversal
  | all _ ih => exact ih.all

/-- The order relation of a structure. -/
def le' {A : Type} [Language.order.Structure A] (x y : A) : Prop :=
  Structure.RelMap (L := Language.order) (leSymb : Language.order.Relations 2) ![x, y]

lemma qf_or {A : Type} (l : List A) : ∃ ψ : Language.order.BoundedFormula A 1, ψ.IsQF ∧
    ∀ (M : Type) [Language.order.Structure M] (v : A → M) (xs : Fin 1 → M), ψ.Realize v xs ↔ ∃ a ∈ l, v a = xs 0 := by
  induction l with
  | nil => exact ⟨⊥, BoundedFormula.IsQF.falsum, fun M _ v xs => by simp⟩
  | cons a l ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    refine ⟨Term.bdEqual (Term.var (Sum.inl a)) (Term.var (Sum.inr 0)) ⊔ ψ, ?_, fun M _ v xs => ?_⟩
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF.sup h1
    · rw [BoundedFormula.realize_sup, h2, BoundedFormula.realize_bdEqual]
      simp

lemma initial_formula {A : Type} [Finite A] (a : A) : ∃ φ : Language.order.Formula A, φ.IsUniversal ∧
    ∀ (M : Type) [Language.order.Structure M] (v : A → M), φ.Realize v ↔ ∀ y, le' y (v a) → ∃ a', v a' = y := by
  haveI := Fintype.ofFinite A
  obtain ⟨ψ, h1, h2⟩ := qf_or (Finset.univ : Finset A).toList
  let R : Language.order.BoundedFormula A 1 :=
    Relations.boundedFormula₂ (leSymb : Language.order.Relations 2) (Term.var (Sum.inr 0)) (Term.var (Sum.inl a))
  refine ⟨(R.imp ψ).all, ?_, fun M _ v => ?_⟩
  · exact (((BoundedFormula.IsAtomic.rel _ _).isQF).imp h1).isUniversal.all
  · unfold Formula.Realize
    rw [BoundedFormula.realize_all]
    refine forall_congr' fun y => ?_
    rw [BoundedFormula.realize_imp, h2, BoundedFormula.realize_rel₂]
    simp [le', Fin.snoc]

/-- The image of a map is an initial segment. -/
def Ini {A M : Type} [Language.order.Structure M] (f : A → M) : Prop := ∀ a y, le' y (f a) → ∃ a', f a' = y

/-- Finite linear orders with initial segments. -/
def CO : Cls Language.order where
  K := {A | Finite A ∧ A ⊨ Language.order.linearOrderTheory}
  Φ A := {φ | φ.IsUniversal ∧ ∀ (M : Type) [Language.order.Structure M] (f : A ↪[Language.order] M), Ini f → φ.Realize f}

lemma CO_strong {A : Bundled.{0} Language.order.Structure} [Finite A] {M : Type} [Language.order.Structure M]
    (f : A ↪[Language.order] M) : CO.Strong f ↔ Ini f := by
  constructor
  · intro h a
    obtain ⟨φ, h1, h2⟩ := initial_formula a
    exact (h2 M f).mp (h φ ⟨h1, fun M _ g hg => (h2 M g).mpr (hg a)⟩)
  · intro h φ hφ
    exact hφ.2 M f h

/-- The order structure pulled back from the natural numbers. -/
def ostr {A : Type} (k : A → ℕ) : Language.order.Structure A :=
  letI : LE A := ⟨fun x y => k x ≤ k y⟩
  orderStructure A

lemma ostr_le {A : Type} (k : A → ℕ) (x y : A) : @le' A (ostr k) x y ↔ k x ≤ k y := Iff.rfl

lemma ostr_mem {A : Type} [Finite A] (k : A → ℕ) (hk : Function.Injective k) :
    (⟨A, ostr k⟩ : Bundled.{0} Language.order.Structure) ∈ CO.K := by
  refine ⟨inferInstanceAs (Finite A), ?_⟩
  letI : LinearOrder A := LinearOrder.lift' k hk
  letI := orderStructure A
  haveI : Language.order.OrderedStructure A := ⟨fun x => Iff.rfl⟩
  exact (inferInstance : A ⊨ Language.order.linearOrderTheory)

/-- The linear order of a structure in the class. -/
lemma exists_order {A : Bundled.{0} Language.order.Structure} (hA : A ∈ CO.K) :
    ∃ _ : LinearOrder A, ∀ x y : A, x ≤ y ↔ le' x y := by
  classical
  haveI := hA.2
  exact ⟨Language.order.linearOrderOfModels A, fun x y => Iff.rfl⟩

lemma le_rel {A : Type} [Language.order.Structure A] (x : Fin 2 → A) :
    Structure.RelMap (L := Language.order) (leSymb : Language.order.Relations 2) x ↔ le' (x 0) (x 1) := by
  unfold le'
  rw [show x = ![x 0, x 1] from funext fun i => by fin_cases i <;> rfl]
  rfl

/-- An injective map that respects the orders is an embedding. -/
def oemb {A B : Type} [Language.order.Structure A] [Language.order.Structure B] (f : A → B) (hf : Function.Injective f)
    (h : ∀ a b, le' (f a) (f b) ↔ le' a b) : A ↪[Language.order] B where
  toFun := f
  inj' := hf
  map_fun' {_} F := isEmptyElim F
  map_rel' {_} R x := by
    cases R
    exact (le_rel (f ∘ x)).trans ((h (x 0) (x 1)).trans (le_rel x).symm)

lemma emb_le {A B : Type} [Language.order.Structure A] [Language.order.Structure B] (f : A ↪[Language.order] B) (a b : A) :
    le' (f a) (f b) ↔ le' a b := by
  have := f.map_rel (leSymb : Language.order.Relations 2) ![a, b]
  rw [le_rel] at this
  exact this

lemma ini_unique {A B : Bundled.{0} Language.order.Structure} (hA : A ∈ CO.K) (hB : B ∈ CO.K) (f g : A ↪[Language.order] B)
    (hf : Ini f) (hg : Ini g) : f = g := by
  obtain ⟨oA, h1⟩ := exists_order hA
  obtain ⟨oB, h2⟩ := exists_order hB
  haveI : Finite B := hB.1
  have key : ∀ f : A ↪[Language.order] B, Ini f → ∃ i : InitialSeg ((· < ·) : A → A → Prop) ((· < ·) : B → B → Prop), ⇑i = f :=
    fun f hf => by
      have hle : ∀ a b, f a ≤ f b ↔ a ≤ b := fun a b => by rw [h1, h2, emb_le]
      exact ⟨⟨⟨⟨f, f.injective⟩, fun {a b} => lt_iff_lt_of_le_iff_le (hle b a)⟩,
        fun a b hb => hf a b ((h2 _ _).mp (le_of_lt hb))⟩, rfl⟩
  obtain ⟨i, hi⟩ := key f hf
  obtain ⟨j, hj⟩ := key g hg
  refine DFunLike.coe_injective ?_
  rw [← hi, ← hj, Subsingleton.elim i j]

lemma ini_total {A B : Bundled.{0} Language.order.Structure} (hA : A ∈ CO.K) (hB : B ∈ CO.K) :
    (∃ f : A ↪[Language.order] B, Ini f) ∨ ∃ f : B ↪[Language.order] A, Ini f := by
  obtain ⟨oA, h1⟩ := exists_order hA
  obtain ⟨oB, h2⟩ := exists_order hB
  haveI : Finite A := hA.1
  haveI : Finite B := hB.1
  rcases InitialSeg.total ((· < ·) : A → A → Prop) ((· < ·) : B → B → Prop) with i | i
  · refine Or.inl ⟨oemb i i.injective fun a b => ?_, fun a y hy => ?_⟩
    · rw [← h1, ← h2]
      exact le_iff_le_iff_lt_iff_lt.mpr i.map_rel_iff
    · rcases ((h2 _ _).mpr hy).lt_or_eq with h | h
      · exact i.mem_range_of_rel h
      · exact ⟨a, h.symm⟩
  · refine Or.inr ⟨oemb i i.injective fun a b => ?_, fun a y hy => ?_⟩
    · rw [← h1, ← h2]
      exact le_iff_le_iff_lt_iff_lt.mpr i.map_rel_iff
    · rcases ((h1 _ _).mpr hy).lt_or_eq with h | h
      · exact i.mem_range_of_rel h
      · exact ⟨a, h.symm⟩

lemma ini_comp {A B M : Type} [Language.order.Structure B] [Language.order.Structure M] (f : A → B)
    (g : B ↪[Language.order] M) (hf : Ini f) (hg : Ini g) : Ini fun a => g (f a) := by
  intro a y hy
  obtain ⟨b, rfl⟩ := hg _ _ hy
  obtain ⟨a', rfl⟩ := hf _ _ ((emb_le g _ _).mp hy)
  exact ⟨a', rfl⟩

lemma CO_smooth : CO.IsSmooth where
  finite _ h := h.1
  iso A B := fun ⟨e⟩ h => by
    haveI := h.1
    haveI := h.2
    exact ⟨Finite.of_equiv A e.toEquiv, StrongHomClass.theory_model (L := Language.order) e⟩
  universal _ _ h := h.1
  formulas_iso A B e φ := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨relabelEquiv_univ _ _ h1, fun M _ f hf => ?_⟩
      refine BoundedFormula.realize_relabelEquiv.mpr (h2 M (f.comp e.toEmbedding) fun a y hy => ?_)
      obtain ⟨b, hb⟩ := hf _ _ hy
      exact ⟨e.symm b, by rw [← hb]; exact congrArg f (e.apply_symm_apply b)⟩
    · rintro ⟨h1, h2⟩
      have h3 : BoundedFormula.relabelEquiv e.toEquiv.symm (BoundedFormula.relabelEquiv e.toEquiv φ) = φ :=
        (BoundedFormula.relabelEquiv e.toEquiv).symm_apply_apply φ
      refine ⟨h3 ▸ relabelEquiv_univ _ _ h1, fun M _ f hf => ?_⟩
      have := BoundedFormula.realize_relabelEquiv.mp (h2 M (f.comp e.symm.toEmbedding) fun a y hy => by
        obtain ⟨b, hb⟩ := hf _ _ hy
        exact ⟨e b, by rw [← hb]; exact congrArg f (e.symm_apply_apply b)⟩)
      have h4 : (⇑(f.comp e.symm.toEmbedding) ∘ ⇑e.toEquiv) = ⇑f := funext fun a => congrArg f (e.symm_apply_apply a)
      rw [h4] at this
      exact this
  trans A hA B hB D hD f g hf hg := by
    haveI := hA.1
    haveI := hB.1
    rw [CO_strong] at hf hg ⊢
    exact ini_comp f g hf hg
  empty := by
    refine ⟨⟨Empty, ostr fun x => x.elim⟩, ostr_mem _ fun x => x.elim, inferInstanceAs (IsEmpty Empty), fun A _ => ?_⟩
    letI := ostr fun x : Empty => x.elim
    haveI : Finite (⟨Empty, ostr fun x => x.elim⟩ : Bundled.{0} Language.order.Structure) := inferInstanceAs (Finite Empty)
    exact ⟨oemb (fun x : Empty => x.elim) (fun x : Empty => x.elim) fun x : Empty => x.elim,
      (CO_strong _).mpr fun x : Empty => x.elim⟩

lemma ini_id {A : Type} [Language.order.Structure A] : Ini fun a : A => a := fun _ y _ => ⟨y, rfl⟩

lemma CO_AP : CO.AP := by
  intro A hA B hB D hD f g hf hg
  haveI := hA.1
  haveI := hB.1
  haveI := hD.1
  rw [CO_strong] at hf hg
  rcases ini_total hB hD with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨D, hD, i, Embedding.refl _ D, (CO_strong _).mpr hi, (CO_strong _).mpr ini_id,
      ini_unique hA hD _ _ (ini_comp f i hf hi) hg⟩
  · exact ⟨B, hB, Embedding.refl _ B, i, (CO_strong _).mpr ini_id, (CO_strong _).mpr hi,
      ini_unique hA hB _ _ hf (ini_comp g i hg hi)⟩

lemma equiv_of_surj {L : FirstOrder.Language.{0, 0}} {A B : Type} [L.Structure A] [L.Structure B] (f : A ↪[L] B)
    (hf : Function.Surjective f) : Nonempty (A ≃[L] B) :=
  ⟨⟨Equiv.ofBijective f ⟨f.injective, hf⟩, fun F x => f.map_fun F x, fun R x => f.map_rel R x⟩⟩

lemma types_by_size {L : FirstOrder.Language.{0, 0}} {C : Cls L} (hK : ∃ E, E ∈ C.K)
    (h : ∀ A ∈ C.K, ∀ B ∈ C.K, Nat.card A = Nat.card B → Nonempty (A ≃[L] B)) : C.CountablyManyTypes := by
  classical
  obtain ⟨E, hE⟩ := hK
  refine ⟨fun n => if h : ∃ A ∈ C.K, Nat.card A = n then h.choose else E, fun A hA => ⟨Nat.card A, ?_⟩⟩
  have h1 : ∃ B ∈ C.K, Nat.card B = Nat.card A := ⟨A, hA, rfl⟩
  have h3 := h A hA _ h1.choose_spec.1 h1.choose_spec.2.symm
  rw [← dif_pos (c := ∃ B ∈ C.K, Nat.card B = Nat.card A) (t := fun h => h.choose) (e := fun _ => E) h1] at h3
  exact h3

lemma CO_types : CO.CountablyManyTypes := by
  obtain ⟨E, hE, -⟩ := CO_smooth.empty
  refine types_by_size ⟨E, hE⟩ fun A hA B hB hc => ?_
  haveI := hA.1
  haveI := hB.1
  rcases ini_total hA hB with ⟨i, -⟩ | ⟨i, -⟩
  · exact equiv_of_surj i (i.injective.bijective_of_nat_card_le hc.ge).2
  · obtain ⟨e⟩ := equiv_of_surj i (i.injective.bijective_of_nat_card_le hc.le).2
    exact ⟨e.symm⟩

lemma CO_not_DAP : ¬ CO.DAP := by
  intro h
  obtain ⟨E, hE, he, hs⟩ := CO_smooth.empty
  let O : Bundled.{0} Language.order.Structure := ⟨Unit, ostr fun _ => 0⟩
  have hO : O ∈ CO.K := ostr_mem _ fun _ _ _ => rfl
  haveI := hO.1
  obtain ⟨f, hf⟩ := hs O hO
  obtain ⟨D, hD, u, v, h1, h2, -, h4⟩ := h E hE O hO O hO f f hf hf
  rw [CO_strong] at h1 h2
  have := ini_unique hO hD u v h1 h2
  subst this
  have h5 : u () ∈ Set.range u ∩ Set.range u := ⟨⟨(), rfl⟩, ⟨(), rfl⟩⟩
  rw [h4] at h5
  obtain ⟨a, -⟩ := h5
  exact he.elim a

end orders


section remark
variable {L₂ : FirstOrder.Language.{0, 0}} {C₂ : Cls L₂}

lemma pair_smooth (h₂ : C₂.IsSmooth) : ∀ b, (pair CO C₂ b).IsSmooth
  | false => CO_smooth
  | true => h₂

/-- Structures for the two languages on one set. -/
def both {A : Type} (S : Language.order.Structure A) (T : L₂.Structure A) : ∀ b, (two Language.order L₂ b).Structure A
  | false => S
  | true => T

/-- The two reducts. -/
def rd0 (A : Bundled.{0} (union (two Language.order L₂)).Structure) : Bundled.{0} Language.order.Structure :=
  red (two Language.order L₂) false A

/-- The second reduct. -/
def rd1 (A : Bundled.{0} (union (two Language.order L₂)).Structure) : Bundled.{0} L₂.Structure :=
  red (two Language.order L₂) true A

/-- An embedding of the first reducts. -/
def re0 {A B : Bundled.{0} (union (two Language.order L₂)).Structure} (f : A ↪[union (two Language.order L₂)] B) :
    rd0 A ↪[Language.order] rd0 B := redEmb (two Language.order L₂) false f

/-- An embedding of the second reducts. -/
def re1 {A B : Bundled.{0} (union (two Language.order L₂)).Structure} (f : A ↪[union (two Language.order L₂)] B) :
    rd1 A ↪[L₂] rd1 B := redEmb (two Language.order L₂) true f

lemma merge_backward (h₂ : C₂.IsSmooth)
    (h : ∀ A ∈ C₂.K, ∀ B ∈ C₂.K, ∀ h : A → B, Function.Injective h → ∃ f : A ↪[L₂] B, ⇑f = h ∧ C₂.Strong f) :
    (merge (pair CO C₂)).HasGeneric := by
  have hp := pair_smooth h₂
  rw [generic_iff (merge_smooth hp)]
  constructor
  · intro A hA B hB D hD f g hf hg
    rw [merge_strong] at hf hg
    have hA0 : rd0 A ∈ CO.K := hA false
    have hB0 : rd0 B ∈ CO.K := hB false
    have hD0 : rd0 D ∈ CO.K := hD false
    haveI : Finite (rd0 A) := hA0.1
    haveI : Finite (rd0 B) := hB0.1
    haveI : Finite (rd0 D) := hD0.1
    have hf0 := (CO_strong (A := rd0 A) (re0 f)).mp (hf false)
    have hg0 := (CO_strong (A := rd0 A) (re0 g)).mp (hg false)
    -- the smaller structure maps to the larger one
    have key : ∀ X ∈ (merge (pair CO C₂)).K, ∀ Y ∈ (merge (pair CO C₂)).K,
        ∀ i : rd0 X ↪[Language.order] rd0 Y, Ini i →
        ∃ j : X ↪[union (two Language.order L₂)] Y, ⇑j = i ∧ (merge (pair CO C₂)).Strong j := by
      intro X hX Y hY i hi
      refine glueEmb_strong (C := pair CO C₂) (A := X) (B := Y) i fun b => ?_
      cases b with
      | false =>
        haveI : Finite (rd0 X) := (hX false).1
        exact ⟨i, rfl, (CO_strong (A := rd0 X) i).mpr hi⟩
      | true => exact h _ (hX true) _ (hY true) i i.injective
    rcases ini_total hB0 hD0 with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨u, hu, hu'⟩ := key B hB D hD i hi
      obtain ⟨v, hv, hv'⟩ := key D hD D hD (Embedding.refl _ _) ini_id
      refine ⟨D, hD, u, v, hu', hv', DFunLike.ext _ _ fun a => ?_⟩
      have := DFunLike.congr_fun (ini_unique hA0 hD0 (i.comp (re0 f)) (re0 g) (ini_comp _ i hf0 hi) hg0) a
      exact ((congrFun hu (f a)).trans this).trans (congrFun hv (g a)).symm
    · obtain ⟨u, hu, hu'⟩ := key D hD B hB i hi
      obtain ⟨v, hv, hv'⟩ := key B hB B hB (Embedding.refl _ _) ini_id
      refine ⟨B, hB, v, u, hv', hu', DFunLike.ext _ _ fun a => ?_⟩
      have := DFunLike.congr_fun (ini_unique hA0 hB0 (i.comp (re0 g)) (re0 f) (ini_comp _ i hg0 hi) hf0) a
      exact ((congrFun hv (f a)).trans this.symm).trans (congrFun hu (g a)).symm
  · refine merge_types hp fun b => ?_
    cases b with
    | false => exact CO_types
    | true =>
      obtain ⟨E, hE, -⟩ := h₂.empty
      refine types_by_size ⟨E, hE⟩ fun A hA B hB hc => ?_
      haveI := h₂.finite A hA
      haveI := h₂.finite B hB
      let e : A ≃ B := (Finite.equivFin A).trans ((finCongr hc).trans (Finite.equivFin B).symm)
      obtain ⟨f, hf, -⟩ := h A hA B hB e e.injective
      exact equiv_of_surj f (hf ▸ e.surjective)

lemma merge_forward [L₂.IsRelational] (h₂ : C₂.IsSmooth) (hG : (merge (pair CO C₂)).HasGeneric) :
    ∀ A ∈ C₂.K, ∀ B ∈ C₂.K, ∀ h : A → B, Function.Injective h → ∃ f : A ↪[L₂] B, ⇑f = h ∧ C₂.Strong f := by
  classical
  intro A hA B hB h hh
  have hp := pair_smooth h₂
  have hm := merge_smooth hp
  have hAP := ((generic_iff hm).mp hG).1
  haveI := h₂.finite A hA
  haveI := h₂.finite B hB
  -- orders for which `h` is the inclusion of an initial segment
  let kA : A → ℕ := fun a => Finite.equivFin A a
  have hkA : Function.Injective kA := fun x y hxy => (Finite.equivFin A).injective (Fin.ext hxy)
  let kB : B → ℕ := fun b => if hb : ∃ a, h a = b then kA hb.choose else Nat.card A + Finite.equivFin B b
  have hB1 : ∀ a, kB (h a) = kA a := fun a => by
    have hb : ∃ a', h a' = h a := ⟨a, rfl⟩
    have h1 : hb.choose = a := hh hb.choose_spec
    simp only [kB, dif_pos hb, h1]
  have hB2 : ∀ b, (¬ ∃ a, h a = b) → kB b = Nat.card A + Finite.equivFin B b := fun b hb => by simp only [kB, dif_neg hb]
  have hlt : ∀ a, kA a < Nat.card A := fun a => (Finite.equivFin A a).2
  have hkB : Function.Injective kB := by
    intro x y hxy
    by_cases hx : ∃ a, h a = x <;> by_cases hy : ∃ a, h a = y
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      rw [hB1, hB1] at hxy
      rw [hkA hxy]
    · obtain ⟨a, rfl⟩ := hx
      rw [hB1, hB2 _ hy] at hxy
      have := hlt a
      omega
    · obtain ⟨a, rfl⟩ := hy
      rw [hB1, hB2 _ hx] at hxy
      have := hlt a
      omega
    · rw [hB2 _ hx, hB2 _ hy] at hxy
      exact (Finite.equivFin B).injective (Fin.ext (by omega))
  let A' : Bundled.{0} (union (two Language.order L₂)).Structure := glue A (both (ostr kA) A.str)
  let B' : Bundled.{0} (union (two Language.order L₂)).Structure := glue B (both (ostr kB) B.str)
  have hA' : A' ∈ (merge (pair CO C₂)).K := fun b => match b with
    | false => ostr_mem kA hkA
    | true => hA
  have hB' : B' ∈ (merge (pair CO C₂)).K := fun b => match b with
    | false => ostr_mem kB hkB
    | true => hB
  obtain ⟨E, hE, -, hs⟩ := hm.empty
  obtain ⟨p, hp1⟩ := hs A' hA'
  obtain ⟨q, hq1⟩ := hs B' hB'
  obtain ⟨D, hD, u, v, hu, hv, -⟩ := hAP E hE A' hA' B' hB' p q hp1 hq1
  rw [merge_strong] at hu hv
  have hA0 : rd0 A' ∈ CO.K := hA' false
  have hB0 : rd0 B' ∈ CO.K := hB' false
  have hD0 : rd0 D ∈ CO.K := hD false
  haveI : Finite (rd0 A') := hA0.1
  haveI : Finite (rd0 B') := hB0.1
  have hu0 := (CO_strong (A := rd0 A') (re0 u)).mp (hu false)
  have hv0 := (CO_strong (A := rd0 B') (re0 v)).mp (hv false)
  let h0 : rd0 A' ↪[Language.order] rd0 B' :=
    letI := ostr kA
    letI := ostr kB
    oemb (A := A) (B := B) h hh fun a b => by rw [ostr_le, ostr_le, hB1, hB1]
  have hh0 : Ini (A := A) (M := rd0 B') h0 := by
    intro a y hy
    have h1 : kB y ≤ kB (h a) := hy
    by_contra hc
    rw [hB1, hB2 y hc] at h1
    have := hlt a
    omega
  have huv := ini_unique hA0 hD0 (re0 u) ((re0 v).comp h0) hu0
    (ini_comp (A := A) _ (re0 v) hh0 hv0)
  have huv' : ∀ a : A, u a = v (h a) := fun a => DFunLike.congr_fun huv a
  let u₂ : A ↪[L₂] rd1 D := re1 u
  let v₂ : B ↪[L₂] rd1 D := re1 v
  have huv₂ : ∀ a : A, u₂ a = v₂ (h a) := huv'
  let f : A ↪[L₂] B :=
    { toFun := h
      inj' := hh
      map_fun' := fun {_} F => isEmptyElim F
      map_rel' := fun {_} R x => by
        have h1 := v₂.map_rel R (h ∘ x)
        have h2 := u₂.map_rel R x
        have h3 : (⇑u₂ ∘ x) = ⇑v₂ ∘ h ∘ x := funext fun i => huv₂ (x i)
        rw [h3] at h2
        exact h1.symm.trans h2 }
  refine ⟨f, rfl, strong_of_comp h₂ f v₂ ?_⟩
  have h4 : v₂.comp f = u₂ := DFunLike.ext _ _ fun a => (huv₂ a).symm
  rw [h4]
  exact hu true

theorem order_part : ∃ C₁ : Cls FirstOrder.Language.order, C₁.IsSmooth ∧
      (∀ A, A ∈ C₁.K ↔ Finite A ∧ A ⊨ FirstOrder.Language.order.linearOrderTheory) ∧
      (∀ A ∈ C₁.K, ∀ B ∈ C₁.K, ∀ f : A ↪[FirstOrder.Language.order] B,
        C₁.Strong f ↔ ∀ (a : A) (b : B),
          Structure.RelMap (L := FirstOrder.Language.order) (M := B) leSymb ![b, f a] → b ∈ Set.range f) ∧
      C₁.HasGeneric ∧ ¬ C₁.DAP ∧
      ∀ (L₂ : FirstOrder.Language.{0, 0}) [L₂.IsRelational] (C₂ : Cls L₂), C₂.IsSmooth →
        ((merge (pair C₁ C₂)).HasGeneric ↔
          ∀ A ∈ C₂.K, ∀ B ∈ C₂.K, ∀ h : A → B, Function.Injective h → ∃ f : A ↪[L₂] B, ⇑f = h ∧ C₂.Strong f) :=
  ⟨CO, CO_smooth, fun _ => Iff.rfl, fun _ hA _ _ f => haveI := hA.1; CO_strong f,
    (generic_iff CO_smooth).mpr ⟨CO_AP, CO_types⟩, CO_not_DAP,
    fun _ _ _ h₂ => ⟨merge_forward h₂, merge_backward h₂⟩⟩
end remark


end OMA.MG


theorem OMA.solution : type_of% @OMA.S_arxiv_2411_10689_c2.main :=
  ⟨fun _ _ _ hC => ⟨OMA.MG.generic_iff hC, fun _ _ _ _ hM hN => OMA.MG.generic_unique hC hM hN⟩,
    fun _ _ L _ C hC => OMA.MG.merge_part L C hC, OMA.MG.infinite_family, OMA.MG.order_part⟩
