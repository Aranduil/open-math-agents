import OMAReductions.R_mix_not_indexed_R1
import Mathlib

/-!
# Primitive MIX words, finite suffix tests and planar obstructions

Source: Marsh's conjecture, arXiv:2609.13871, Section 1.1.4
Credit: @kumagi

This treats H3 of @Ethant35's reduction #371690. We prove a statewise
span bound, remove arc markings, and study the first genuine subdivision.
-/

namespace OMA.R_mix_not_indexed_R1_H3_R1
open OMA.S_mix_not_indexed Relation ReflTransGen Symbol Module
open scoped Classical

/-- The initial vector contributes the first dimension. Thus words
strictly shorter than the sum of the state dimensions suffice. -/
def H1 : Prop :=
  ∀ (F Q E : Type) [Finite Q] [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (o : Q) (δ : F → Q → Q) (b : E) (m : F → E →ₗ[ℚ] E)
    (q : Q) (φ : E →ₗ[ℚ] ℚ),
    (∀ τ : List F, τ.length < finrank ℚ E * Nat.card Q → τ.foldr δ o = q →
      φ (τ.foldr (fun f x => m f x) b) = 0) →
    ∀ σ : List F, σ.foldr δ o = q → φ (σ.foldr (fun f x => m f x) b) = 0

theorem cutoff : H1 := by
  intro F Q E _ _ _ _ o δ b m q φ test
  let := Fintype.ofFinite Q
  let val (σ : List F) := σ.foldr (fun f x => m f x) b
  let D (n : ℕ) (r : Q) := Submodule.span ℚ
    {x | ∃ σ : List F, σ.length < n ∧ σ.foldr δ o = r ∧ val σ = x}
  have mono (n : ℕ) (r : Q) : D n r ≤ D (n+1) r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,h,e,rfl⟩
    exact Submodule.subset_span ⟨σ,by omega,e,rfl⟩
  let rank (n : ℕ) := ∑ r, finrank ℚ (D n r)
  let N := finrank ℚ E * Nat.card Q
  have bound (n) : rank n ≤ N := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun r _ => (D n r).finrank_le)).trans ?_
    simp [N,Nat.card_eq_fintype_card,Nat.mul_comm]
  obtain ⟨n,le,stable⟩ : ∃ n ≤ N, ∀ r, D (n+1) r ≤ D n r := by
    by_contra! no
    have rise (n) (hn : n ≤ N) : rank n < rank (n+1) := by
      obtain ⟨r,hr⟩ := no n hn
      exact Finset.sum_lt_sum (fun s _ => Submodule.finrank_mono (mono n s))
        ⟨r,Finset.mem_univ _,Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (mono n r) hr)⟩
    have growth (n : ℕ) (h : n ≤ N+1) : n ≤ rank n := by
      induction n with
      | zero => omega
      | succ n ih =>
        have := rise n (by omega)
        have := ih (by omega)
        omega
    exact Nat.not_succ_le_self N ((growth _ le_rfl).trans (bound _))
  have reach (σ : List F) : val σ ∈ D n (σ.foldr δ o) := by
    induction σ with
    | nil => exact stable _ (Submodule.subset_span ⟨[],by simp,rfl,rfl⟩)
    | cons f σ ih =>
      have step : D n (σ.foldr δ o) ≤
          (D (n+1) (δ f (σ.foldr δ o))).comap (m f) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨τ,h,e,rfl⟩
        exact Submodule.subset_span ⟨f::τ,by simpa using h,by simp [e],rfl⟩
      exact stable _ (step ih)
  have vanish : D n q ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨τ,h,e,rfl⟩
    exact test τ (lt_of_lt_of_le h le) e
  intro σ h
  have e := reach σ
  rw [h] at e
  exact vanish e

variable {X F Q : Type} {d : ℕ}

/-- Work in one coordinate at a time and homogenize the terminal
contribution. Even (d+1) times the state count, strictly, suffices. -/
theorem extend (h : H1) [Finite Q] (o : Q) (δ : F → Q → Q)
    (i : X → Fin d) (b : Fin d → ℤ × ℤ) (m : F → Fin d → List (Fin d))
    (c : Fin 3 → ℤ × ℤ) (A : X) (u v : List F) (t : List (Symbol (Fin 3) X)) (q : Q) :
    let V := fun A (σ : List F) =>
      (σ.foldr (fun f v j => ((m f j).map v).sum) b) (i A)
    let W := fun z : Symbol (Fin 3) (X × List F) => z.casesOn c (fun p => V p.1 p.2)
    (∀ τ : List F, τ.length < (d + 1) * Nat.card Q → τ.foldr δ o = q →
      V A (u ++ τ) = ((attach (v ++ τ) t).map W).sum) →
    ∀ σ : List F, σ.foldr δ o = q →
      V A (u ++ σ) = ((attach (v ++ σ) t).map W).sum := by
  intro V W short σ hs
  let E := (Fin d → ℚ) × ℚ
  let L (f : F) : E →ₗ[ℚ] E :=
    { toFun := fun x => (fun j => ((m f j).map x.1).sum,x.2)
      map_add' := by
        intro x y
        refine Prod.ext ?_ (by rfl)
        funext j
        exact List.sum_map_add
      map_smul' := by
        intro a x
        refine Prod.ext ?_ (by rfl)
        funext j
        change ((m f j).map (fun k => a • x.1 k)).sum = a • ((m f j).map x.1).sum
        rw [List.smul_sum,List.map_map]
        rfl }
  let run (l : List F) : E →ₗ[ℚ] E :=
    l.foldr (fun f M => (L f).comp M) LinearMap.id
  have ev (l : List F) (x : E) :
      run l x = l.foldr (fun f z => L f z) x := by
    induction l with
    | nil => rfl
    | cons f l ih => exact congrArg (L f) ih
  have comp (l r : List F) (x : E) : run (l ++ r) x = run l (run r x) := by
    simp only [ev,List.foldr_append]
  let read (B : X) := (LinearMap.proj (R := ℚ) (φ := fun _ : Fin d => ℚ) (i B)).comp
    (LinearMap.fst ℚ (Fin d → ℚ) ℚ)
  have coord (e : ℤ × ℤ →+ ℚ) :
      e (V A (u ++ σ)) = e (((attach (v ++ σ) t).map W).sum) := by
    let x : E := (fun j => e (b j),1)
    have enc (l : List F) :
        run l x = ((fun j => e ((l.foldr (fun f z k => ((m f k).map z).sum) b) j)),1) := by
      rw [ev]
      induction l with
      | nil => rfl
      | cons f l ih =>
        rw [List.foldr_cons,List.foldr_cons,ih]
        refine Prod.ext ?_ (by rfl)
        funext j
        simp [L,map_list_sum,Function.comp_def]
    let sym : Symbol (Fin 3) X → E →ₗ[ℚ] ℚ
      | terminal a => e (c a) • LinearMap.snd ℚ (Fin d → ℚ) ℚ
      | nonterminal B => read B
    have val (l : List F) :
        (t.map sym).sum (run l x) = e (((attach l t).map W).sum) := by
      clear short
      induction t with
      | nil => simp [attach]
      | cons a t ih =>
        simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,ih]
        unfold attach at *
        rw [List.map_cons,List.map_cons,List.sum_cons,map_add]
        congr 1
        rw [enc]
        cases a with
        | terminal z =>
          change e (c z) • (1 : ℚ) = e (c z)
          simp
        | nonterminal B => rfl
    let φ : E →ₗ[ℚ] ℚ := (read A).comp (run u) - (t.map sym).sum.comp (run v)
    have eq (l : List F) :
        φ (l.foldr (fun f z => L f z) x) = e (V A (u ++ l)) -
          e (((attach (v ++ l) t).map W).sum) := by
      rw [← ev]
      simp only [φ,LinearMap.sub_apply,LinearMap.comp_apply]
      rw [← comp,← comp,val,enc]
      rfl
    have z := h F Q E o δ x L q φ (by
      intro τ ht he
      have dim : finrank ℚ E = d + 1 := by simp [E,finrank_prod]
      rw [dim] at ht
      rw [eq,short τ ht he,sub_self]) σ hs
    rwa [eq,sub_eq_zero] at z
  apply Prod.ext
  · simpa using coord ((Int.castAddHom ℚ).comp (AddMonoidHom.fst ℤ ℤ))
  · simpa using coord ((Int.castAddHom ℚ).comp (AddMonoidHom.snd ℤ ℤ))


open List (replicate)

/-- Locate a cut of the triangle with the first run split across the ends. -/
theorem locate {U V Z : Fin 3} {n : ℕ} {l r : List (Fin 3)}
    (e : l ++ r = (replicate n U ++ replicate (2*n) V) ++
      (replicate (2*n) Z ++ replicate n U)) :
    (∃ i, l = replicate i U) ∨
    (∃ j ≤ 2*n, l = replicate n U ++ replicate j V) ∨
    (∃ j ≤ 2*n, r = replicate j Z ++ replicate n U) ∨
    (∃ i, r = replicate i U) := by
  rcases List.append_eq_append_iff.mp e with ⟨a,h,_⟩ | ⟨a,_,h⟩
  · rcases List.append_eq_append_iff.mp h.symm with ⟨b,t,_⟩ | ⟨b,t,s⟩
    · exact .inl ⟨_,(List.append_eq_replicate_iff.mp t.symm).2.1⟩
    · obtain ⟨le,hb,_⟩ := List.append_eq_replicate_iff.mp s.symm
      exact .inr (.inl ⟨b.length,by omega,by rw [t,← hb]⟩)
  · rcases List.append_eq_append_iff.mp h.symm with ⟨b,t,s⟩ | ⟨b,_,s⟩
    · obtain ⟨le,_,hb⟩ := List.append_eq_replicate_iff.mp t.symm
      exact .inr (.inr (.inl ⟨b.length,by omega,by rw [s,← hb]⟩))
    · exact .inr (.inr (.inr ⟨_,(List.append_eq_replicate_iff.mp s.symm).2.2⟩))

theorem primitive (ρ : Equiv.Perm (Fin 3)) (n : ℕ) (hn : 0 < n) :
    let w := (replicate n (ρ 0) ++ replicate (2*n) (ρ 1)) ++
      (replicate (2*n) (ρ 2) ++ replicate n (ρ 0))
    w ∈ MIX ∧ 1 < w.length ∧
      ∀ l h r, w = l ++ h ++ r → h ∈ MIX → h = [] ∨ h = w := by
  intro w
  have cnt (i : Fin 3) : w.count i = 2*n := by
    obtain ⟨j,rfl⟩ := ρ.surjective i
    fin_cases j <;> simp [w,List.count_replicate]; omega
  refine ⟨⟨(cnt 0).trans (cnt 1).symm,(cnt 1).trans (cnt 2).symm⟩,
    by simp [w]; omega,?_⟩
  intro l h r e bal
  by_cases empty : h = []
  · exact .inl empty
  right
  have same (i : Fin 3) : h.count i = h.count 0 := by
    change h.count 0 = h.count 1 ∧ h.count 1 = h.count 2 at bal
    fin_cases i <;> simp <;> omega
  have pos : 0 < h.count 0 := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
    rw [← same a]
    exact List.count_pos_iff.mpr ha
  have tot (i : Fin 3) : l.count i + h.count 0 + r.count i = 2*n := by
    simpa only [e,List.count_append,same i] using cnt i
  have left : l.count (ρ 2) = 0 ∧ (l.count (ρ 1) = 0 ∨ l.count (ρ 0) ≥ n) := by
    have cut := e.symm
    rw [List.append_assoc] at cut
    unfold w at cut
    have p := (same (ρ 1)).symm ▸ pos
    rcases locate cut with ⟨i,eq⟩ | ⟨j,_,eq⟩ | ⟨j,_,eq⟩ | ⟨i,eq⟩
    · simp [eq,List.count_replicate]
    · simp [eq,List.count_replicate]
    · have := congrArg (List.count (ρ 1)) eq
      simp [List.count_replicate] at this
      omega
    · have := congrArg (List.count (ρ 1)) eq
      simp [List.count_replicate] at this
      omega
  have right : r.count (ρ 1) = 0 ∧ (r.count (ρ 2) = 0 ∨ r.count (ρ 0) ≥ n) := by
    unfold w at e
    have p := (same (ρ 2)).symm ▸ pos
    rcases locate e.symm with ⟨i,eq⟩ | ⟨j,_,eq⟩ | ⟨j,_,eq⟩ | ⟨i,eq⟩
    · have := congrArg (List.count (ρ 2)) eq
      simp [List.count_replicate] at this
      omega
    · have := congrArg (List.count (ρ 2)) eq
      simp [List.count_replicate] at this
      omega
    · simp [eq,List.count_replicate]
    · simp [eq,List.count_replicate]
  have h0 := tot (ρ 0)
  have h1 := tot (ρ 1)
  have h2 := tot (ρ 2)
  have nil (x : List (Fin 3)) (hx : ∀ i, x.count i = 0) : x = [] := by
    by_contra ne
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
    exact List.count_eq_zero.mp (hx a) ha
  have hl := nil l (fun i => by have := tot i; omega)
  have hr := nil r (fun i => by have := tot i; omega)
  simpa [hl,hr] using e.symm

variable {Y : Type}

/-- A cut which has not reached the central two runs on either side
can be advanced until only a single middle piece remains. -/
theorem middle (U : Fin 3) (k : List (Y × List (Fin 3))) (a : List (Fin 3))
    (ha : ∃ i, a = replicate i U)
    (hn : ¬ ∃ i, k.flatMap Prod.snd = replicate i U)
    (cut : ∀ p s, k = p ++ s →
      (∃ i, a ++ p.flatMap Prod.snd = replicate i U) ∨
      (∃ i, s.flatMap Prod.snd = replicate i U)) :
    ∃ e ∈ k, ∃ i j, a ++ k.flatMap Prod.snd = replicate i U ++ e.2 ++ replicate j U := by
  induction k generalizing a with
  | nil => exact (hn ⟨0,rfl⟩).elim
  | cons e k ih =>
    by_cases h : ∃ i, k.flatMap Prod.snd = replicate i U
    · obtain ⟨i,rfl⟩ := ha
      obtain ⟨j,hj⟩ := h
      exact ⟨e,by simp,i,j,by simp [hj]⟩
    have h' := (cut [e] k rfl).resolve_right h
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at h'
    obtain ⟨f,hf,i,j,he⟩ := ih (a ++ e.2) h' h (by
      intro l r eq
      simpa using cut (e::l) r (by rw [eq]; rfl))
    exact ⟨f,List.mem_cons_of_mem _ hf,i,j,by simpa using he⟩

theorem tally (c : Fin 3 → ℤ × ℤ) (W : Y → ℤ × ℤ)
    (k : List (Y × List (Fin 3))) (ok : ∀ e ∈ k, W e.1 = (e.2.map c).sum) :
    ((k.map Prod.fst).map W).sum = ((k.flatMap Prod.snd).map c).sum := by
  induction k with
  | nil => simp
  | cons e k ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    rw [ok e (by simp),ih (fun f hf => ok f (by simp [hf]))]

/-- The first genuine split of a triangular word forces either an exact
negative ray hit by one child, or a cut on one of two distant segments.
No finiteness, determinism, or non-erasing assumption on the pieces. -/
theorem corner (c : Fin 3 → ℤ × ℤ) (W : Y → ℤ × ℤ)
    (ρ : Equiv.Perm (Fin 3)) (n : ℕ) (hn : 0 < n)
    (k : List (Y × List (Fin 3))) (ok : ∀ e ∈ k, W e.1 = (e.2.map c).sum)
    (w : List (Fin 3)) (hw : w = (replicate n (ρ 0) ++ replicate (2*n) (ρ 1)) ++
      (replicate (2*n) (ρ 2) ++ replicate n (ρ 0)))
    (zero : (w.map c).sum = 0) (eq : k.flatMap Prod.snd = w)
    (split : ¬ ∃ e ∈ k, e.2 = w) :
    let U := c (ρ 0)
    let z := k.map Prod.fst
    (∃ e ∈ z, ∃ i ∈ Set.Icc 1 (2*n), W e + i • U = 0) ∨
      ∃ l r, z = l ++ r ∧ ∃ j ≤ 2*n,
        (l.map W).sum = n • U + j • c (ρ 1) ∨
        (r.map W).sum = j • c (ρ 2) + n • U := by
  intro U z
  apply or_iff_not_imp_right.mpr
  intro bad
  have non : ¬ ∃ i, k.flatMap Prod.snd = replicate i (ρ 0) := by
    rintro ⟨i,e⟩
    have h := congrArg (List.count (ρ 1)) (e.symm.trans (eq.trans hw))
    simp [List.count_replicate] at h
    omega
  obtain ⟨e,he,i,j,h⟩ := middle (ρ 0) k [] ⟨0,rfl⟩ non (by
    intro l r el
    have cut := eq.trans hw
    rw [el,List.flatMap_append] at cut
    rcases locate cut with a | ⟨j,hj,b⟩ | ⟨j,hj,b⟩ | a
    · exact .inl (by simpa using a)
    · exfalso
      apply bad
      refine ⟨l.map Prod.fst,r.map Prod.fst,by simp [z,el],j,hj,.inl ?_⟩
      rw [tally c W l (fun f hf => ok f (by simp [el,hf])),b]
      simp [List.sum_replicate,U]
    · exfalso
      apply bad
      refine ⟨l.map Prod.fst,r.map Prod.fst,by simp [z,el],j,hj,.inr ?_⟩
      rw [tally c W r (fun f hf => ok f (by simp [el,hf])),b]
      simp [List.sum_replicate,U]
    · exact .inr a)
  rw [List.nil_append,eq] at h
  have size := congrArg (List.count (ρ 0)) (h.symm.trans hw)
  simp [List.count_replicate] at size
  have pos : 1 ≤ i+j := by
    by_contra! h'
    exact split ⟨e,he,by simpa [show i = 0 by omega,show j = 0 by omega] using h.symm⟩
  refine ⟨e.1,List.mem_map.mpr ⟨e,he,rfl⟩,i+j,⟨pos,by omega⟩,?_⟩
  rw [ok e he,add_smul]
  rw [h] at zero
  simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate] at zero
  exact (by unfold U; rw [← zero]; abel)

/-- Unmarked universal guards. Only systems satisfying the reachable
corner condition at every scale and orientation remain to be treated. -/
def H2 : Prop :=
  ∀ (X F Q : Type) [Finite Q] (o : Q) (δ : F → Q → Q) (a : X)
    (T : List (X × List F × List F × List (Symbol (Fin 3) X)))
    (d : ℕ) (i : X → Fin d) (b : Fin d → ℤ × ℤ) (m : F → Fin d → List (Fin d)),
    let V := fun A (σ : List F) =>
      (σ.foldr (fun f v j => ((m f j).map v).sum) b) (i A)
    let c := fun t : Fin 3 => if t = 0 then ((1, 0) : ℤ × ℤ)
                            else if t = 1 then (0, 1) else (-1, -1)
    let W := fun z : Symbol (Fin 3) (X × List F) => z.casesOn c (fun p => V p.1 p.2)
    let S := fun x y => ∃ A u v t σ p s,
      (A,u,v,t) ∈ T ∧ x = p ++ nonterminal (A,u ++ σ) :: s ∧
      y = p ++ attach (v ++ σ) t ++ s ∧
      ∀ τ : List F, τ.foldr δ o = σ.foldr δ o →
        V A (u ++ τ) = ((attach (v ++ τ) t).map W).sum
    V a [] = 0 →
    (∀ (ρ : Equiv.Perm (Fin 3)) (n : ℕ), 0 < n →
      let U := c (ρ 0)
      ∃ p : List (Symbol (Fin 3) (X × List F)), ∃ x s z, ReflTransGen S [nonterminal (a,[])] (p ++ x :: s) ∧
        W x = 0 ∧ S [x] z ∧ (z.map W).sum = 0 ∧
        ((∃ e ∈ z, ∃ i ∈ Set.Icc 1 (2*n), W e + i • U = 0) ∨
         ∃ l r : List (Symbol (Fin 3) (X × List F)), z = l ++ r ∧ ∃ j ≤ 2*n,
           (l.map W).sum = n • U + j • c (ρ 1) ∨
           (r.map W).sum = j • c (ρ 2) + n • U)) →
    ∃ w : List (Fin 3), (w.map c).sum = 0 ∧ w ≠ [] ∧
      (∀ l h r, w = l ++ h ++ r → (h.map c).sum = 0 → h = [] ∨ h = w) ∧
      ¬ ReflTransGen S [nonterminal (a,[])] (w.map terminal)

theorem main : H1 → H2 → OMA.R_mix_not_indexed_R1.H3 := by
  intro h solve X F Q _ o δ a T d i b m V c W R init
  let S := fun x y => ∃ A u v t σ p s,
    (A,u,v,t) ∈ T ∧ x = p ++ nonterminal (A,u ++ σ) :: s ∧
    y = p ++ attach (v ++ σ) t ++ s ∧
    ∀ τ : List F, τ.foldr δ o = σ.foldr δ o →
      V A (u ++ τ) = ((attach (v ++ τ) t).map W).sum
  have liftGuard (A : X) (u v : List F) (t : List (Symbol (Fin 3) X)) (σ : List F)
      (short : ∀ τ : List F, τ.length ≤ (2*d+1) * Nat.card Q →
        τ.foldr δ o = σ.foldr δ o → V A (u ++ τ) = ((attach (v ++ τ) t).map W).sum) :
      ∀ τ : List F, τ.foldr δ o = σ.foldr δ o →
        V A (u ++ τ) = ((attach (v ++ τ) t).map W).sum := by
    exact extend h o δ i b m c A u v t (σ.foldr δ o) (fun τ le =>
      short τ (le.le.trans (Nat.mul_le_mul_right _ (by omega))))
  have project {x y} (path : ReflTransGen R x y) :
      ReflTransGen S (x.map Prod.fst) (y.map Prod.fst) := by
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      apply ih.tail
      obtain ⟨A,u,v,t,σ,p,k,s,mem,rfl,rfl,hk,_,test⟩ := step
      exact ⟨A,u,v,t,σ,p.map Prod.fst,s.map Prod.fst,mem,by simp,by simp [hk],
        liftGuard A u v t σ test⟩
  by_contra fail
  have cover (w : List (Fin 3)) (z : (w.map c).sum = 0) (ne : w ≠ [])
      (pr : ∀ l h r, w = l ++ h ++ r → (h.map c).sum = 0 → h = [] ∨ h = w) :
      ReflTransGen R [(nonterminal (a,[]),w)] (w.map (fun j => (terminal j,[j]))) :=
    Classical.byContradiction (fun no => fail ⟨w,z,ne,pr,no⟩)
  apply fail
  have charge := OMA.R_mix_not_indexed_R1.charge_zero c rfl rfl rfl
  have missing := solve X F Q o δ a T d i b m init
  have ready : ∀ (ρ : Equiv.Perm (Fin 3)) (n : ℕ), 0 < n →
      let U := c (ρ 0)
      ∃ p : List (Symbol (Fin 3) (X × List F)), ∃ x s z, ReflTransGen S [nonterminal (a,[])] (p ++ x :: s) ∧
        W x = 0 ∧ S [x] z ∧ (z.map W).sum = 0 ∧
        ((∃ e ∈ z, ∃ i ∈ Set.Icc 1 (2*n), W e + i • U = 0) ∨
         ∃ l r : List (Symbol (Fin 3) (X × List F)), z = l ++ r ∧ ∃ j ≤ 2*n,
           (l.map W).sum = n • U + j • c (ρ 1) ∨
           (r.map W).sum = j • c (ρ 2) + n • U) := by
    intro ρ n hn U
    let w := (replicate n (ρ 0) ++ replicate (2*n) (ρ 1)) ++
      (replicate (2*n) (ρ 2) ++ replicate n (ρ 0))
    obtain ⟨bal,len,pr⟩ := primitive ρ n hn
    change 1 < w.length at len
    have zero := (charge w).mpr bal
    have path := cover w zero (by intro e; simp [e] at len)
      (fun l y r e z => pr l y r e ((charge y).mp z))
    by_contra absent
    have keep {x} (g : ReflTransGen R [(nonterminal (a,[]),w)] x) :
        ∃ e ∈ x, e.2 = w ∧ W e.1 = 0 := by
      induction g with
      | refl => exact ⟨_,List.mem_singleton_self _,rfl,init⟩
      | tail prev step ih =>
        obtain ⟨A,u,v,t,σ,p,k,s,mem,rfl,rfl,hk,ok,test⟩ := step
        obtain ⟨e,he,full,good⟩ := ih
        rw [List.mem_append,List.mem_cons] at he
        rcases he with hp | rfl | hs
        · exact ⟨e,by simp [hp],full,good⟩
        · change k.flatMap Prod.snd = w at full
          by_cases child : ∃ f ∈ k, f.2 = w
          · obtain ⟨f,hf,eq⟩ := child
            exact ⟨f,by simp [hf],eq,by rw [ok f hf,eq,zero]⟩
          exfalso
          apply absent
          refine ⟨p.map Prod.fst,nonterminal (A,u ++ σ),s.map Prod.fst,k.map Prod.fst,
            by simpa using project prev,good,?_,?_,corner c W ρ n hn k ok w rfl zero full child⟩
          · exact ⟨A,u,v,t,σ,[],[],mem,rfl,by simp [hk],liftGuard A u v t σ test⟩
          · rw [tally c W k ok,full,zero]
        · exact ⟨e,by simp [hs],full,good⟩
    obtain ⟨e,he,eq,_⟩ := keep path
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    rw [← eq] at len
    simp at len
  obtain ⟨w,z,ne,pr,no⟩ := missing ready
  refine ⟨w,z,ne,pr,fun path => no ?_⟩
  change ReflTransGen S [nonterminal (a,[])] (w.map terminal)
  simpa [Function.comp_def] using project path

/-- Conversely, unmarked paths satisfying the universal test always
admit the required arc labelling. This keeps the reduction exact. -/
theorem exact_split : OMA.R_mix_not_indexed_R1.H3 ↔ H1 ∧ H2 := by
  refine ⟨fun orig => ⟨cutoff,?_⟩,fun h => main h.1 h.2⟩
  intro X F Q _ o δ a T d i b m V c W S init _
  obtain ⟨w,z,ne,pr,no⟩ := orig X F Q o δ a T d i b m init
  refine ⟨w,z,ne,pr,fun path => no ?_⟩
  refine OMA.R_mix_not_indexed_R1.label_path W c path ?_ _ ?_ ?_ ?_
  · rintro x y _ ⟨A,u,v,t,σ,p,s,ht,hx,hy,all⟩ _
    exact ⟨p,s,nonterminal (A,u ++ σ),attach (v ++ σ) t,hx,hy,all σ rfl,
      fun p' k s' hk good => ⟨A,u,v,t,σ,p',k,s',ht,rfl,rfl,hk,good,fun τ _ he => all τ he⟩⟩
  · simp [Function.comp_def]
  · simp [List.flatMap_map]
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    change c j = ([j].map c).sum
    simp

end OMA.R_mix_not_indexed_R1_H3_R1
