import OMAStatements.S_mo_513412
import Mathlib

noncomputable section

namespace SkewExample
open OMA.S_mo_513412 Function

variable {K A R : Type} [Field K] [Ring A] [Ring R]

def Forward (s : K ≃+* K) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ p : (Fin n → K) → Fin n → K,
    (∀ i, ∃ q : MvPolynomial (Fin n) K, ∀ x, p x i = MvPolynomial.eval x q) →
    Surjective p → ∃ x, x ≠ 0 ∧ ∀ i, s (x i) = p x i

def dyn (h s : K ≃+* K) (c x : K) : K := s (c * (h (h x) - h x))

structure Family (h s : K ≃+* K) where
  sets : ℝ → Set K
  inhabited : ∀ i, (sets i).Nonempty
  nz : ∀ {i c}, c ∈ sets i → c ≠ 0
  separate : ∀ {i j c}, c ∈ sets i → c ∈ sets j → i = j
  shift : ∀ {i c}, c ∈ sets i → s.symm c ∈ sets i
  root : ∀ {i c}, c ∈ sets i → h c ∈ sets i
  free : ∀ {i c}, c ∈ sets i → ∀ {m : ℕ}, 0 < m →
    ∀ {x}, (dyn h s c)^[m] x = x → x = 0

def fixes (Z : Set K) (e : K ≃+* K) : Prop := ∀ a ∈ Z, e a = a

def images (Z : Set K) (y : K) : Set K :=
  {z | ∃ e : K ≃+* K, fixes Z e ∧ e y = z}

def Homogeneous (Z : Set K) : Prop :=
  ∀ a b, (images Z a).Infinite → (images Z b).Infinite →
    ∃ e : K ≃+* K, fixes Z e ∧ e a = b

def Stable (Z : Set K) (s : K ≃+* K) : Prop :=
  ∀ e, fixes Z e → ∀ a ∈ Z, e (s a) = s a

def steps (s : K ≃+* K) : ℕ → K ≃+* K
  | 0 => RingEquiv.refl K
  | n+1 => (steps s n).trans s

def pull (s e : K ≃+* K) := s.trans (e.trans s.symm)

theorem pull_val (s e : K ≃+* K) (a : K) :
    pull s e a = s.symm (e (s a)) := rfl

theorem fixes_pull {Z : Set K} {s e : K ≃+* K} (hs : Stable Z s)
    (he : fixes Z e) : fixes Z (pull s e) := by
  intro a ha
  rw [pull_val, hs e he a ha, RingEquiv.symm_apply_apply]

theorem pull_steps (s e : K ≃+* K) (n : ℕ) :
    pull (steps s (n+1)) e = pull (steps s n) (pull s e) := by
  ext a
  rfl

theorem fixes_steps {Z : Set K} {s e : K ≃+* K} (hs : Stable Z s)
    (he : fixes Z e) (n : ℕ) : fixes Z (pull (steps s n) e) := by
  induction n generalizing e with
  | zero => exact he
  | succ n ih =>
    rw [pull_steps]
    exact ih (fixes_pull hs he)

theorem root_comm {d : K ≃+* K} (hd : ∀ x, d x = x ^ 2) (e : K ≃+* K) (x : K) :
    e (d.symm x) = d.symm (e x) := by
  apply d.injective
  rw [RingEquiv.apply_symm_apply, hd, ← map_pow, ← hd, RingEquiv.apply_symm_apply]

theorem dyn_pull {d : K ≃+* K} (hd : ∀ x, d x = x ^ 2)
    (s e : K ≃+* K) {c : K} (hc : e (s c) = s c) (x : K) :
    e (dyn d.symm s c x) = dyn d.symm s c (pull s e x) := by
  have h : pull s e c = c := by rw [pull_val, hc, RingEquiv.symm_apply_apply]
  apply s.symm.injective
  change pull s e (c * (d.symm (d.symm x) - d.symm x)) = s.symm (s _)
  rw [RingEquiv.symm_apply_apply, map_mul, h, map_sub, root_comm hd, root_comm hd]

theorem dyn_steps {d : K ≃+* K} (hd : ∀ x, d x = x ^ 2)
    {s : K ≃+* K} {c : K} (n : ℕ) (e : K ≃+* K)
    (he : ∀ k, e (steps s k c) = steps s k c) (x : K) :
    e ((dyn d.symm s c)^[n] x) =
      (dyn d.symm s c)^[n] (pull (steps s n) e x) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', dyn_pull hd s e (show e (s c) = s c from he 1),
      pull_steps, iterate_succ_apply']
    congr 1
    apply ih
    intro k
    rw [pull_val, show e (s (steps s k c)) = s (steps s k c) from he (k+1),
      RingEquiv.symm_apply_apply]

theorem images_transfer {Z : Set K} {g : K → K} {t : K ≃+* K}
    (hg : ∀ e, fixes Z e → ∀ z, e (g z) = g (pull t e z))
    {z : K} (hz : (images Z (g z)).Infinite) : (images Z (t z)).Infinite := by
  intro fin
  apply hz
  apply (fin.image (fun w => g (t.symm w))).subset
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e (t z), ⟨e, he, rfl⟩, (hg e he z).symm⟩

theorem fiber_bound {Z : Set K} {x y : K} {g : K → K} {t : K ≃+* K}
    (hom : Homogeneous Z) (hy : (images Z y).Infinite)
    (h₁ : (images (insert y Z) x).Finite) (h₂ : (images (insert x Z) y).Finite)
    (hs : ∀ e, fixes (insert x Z) e → fixes (insert x Z) (pull t e))
    (hg : ∀ e, fixes Z e → ∀ z, e (g z) = g (pull t e z))
    (hp : g y = y) :
    {z | g z = y}.Finite ∧ {z | g z = y}.ncard ≤
      (images (insert y Z) x).ncard * (images (insert x Z) y).ncard := by
  classical
  have rep : ∀ a ∈ images (insert y Z) x, ∃ u : K ≃+* K, fixes (insert y Z) u ∧ u x = a :=
    fun _ ha => ha
  choose! u hu hx using rep
  let f : K × K → K := fun p => pull t (u p.1) p.2
  have sub : {z | g z = y} ⊆ f '' (images (insert y Z) x ×ˢ images (insert x Z) y) := by
    intro z hz
    change g z = y at hz
    obtain ⟨e, he, hez⟩ := hom (t y) (t z)
      (images_transfer hg (by rwa [hp])) (images_transfer hg (by rwa [hz]))
    have hyz : pull t e y = z := by rw [pull_val, hez, RingEquiv.symm_apply_apply]
    have hey : e y = y := calc
      e y = e (g y) := congrArg e hp.symm
      _ = y := by rw [hg e he, hyz, hz]
    have ha : e x ∈ images (insert y Z) x := by
      refine ⟨e, ?_, rfl⟩
      intro a aZ
      rcases Set.eq_or_mem_of_mem_insert aZ with rfl | h
      · exact hey
      · exact he a h
    let b := e.trans (u (e x)).symm
    have hb : fixes (insert x Z) b := by
      intro a aZ
      change (u (e x)).symm (e a) = a
      apply (u (e x)).injective
      rw [RingEquiv.apply_symm_apply]
      rcases Set.eq_or_mem_of_mem_insert aZ with rfl | h
      · exact (hx _ ha).symm
      · rw [he a h, hu _ ha a (Set.mem_insert_of_mem _ h)]
    refine ⟨(e x, pull t b y), ⟨ha, ⟨pull t b, hs b hb, rfl⟩⟩, ?_⟩
    change pull t (u (e x)) (pull t b y) = z
    rw [pull_val, pull_val, RingEquiv.apply_symm_apply]
    change t.symm (u (e x) ((u (e x)).symm (e (t y)))) = z
    rw [RingEquiv.apply_symm_apply]
    exact hyz
  have hf := h₁.prod h₂
  refine ⟨(hf.image f).subset sub, ?_⟩
  exact (Set.ncard_le_ncard sub (hf.image f)).trans
    ((Set.ncard_image_le hf).trans_eq Set.ncard_prod)

omit [Field K] in
theorem periodic_growth {g : K → K} (hs : Surjective g) {y z : K}
    (hz : z ≠ y) (he : g z = g y) {m : ℕ} (hm : 0 < m) (hy : g^[m] y = y)
    (N : ℕ) (hb : ∀ k : ℕ, {w | g^[m*k] w = y}.Finite ∧
      {w | g^[m*k] w = y}.ncard ≤ N) : False := by
  have hgt : ∀ k : ℕ, k ≤ {w | g^[m*k] w = y}.ncard := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      apply Nat.succ_le_of_lt
      apply lt_of_le_of_lt ih
      apply Set.ncard_lt_ncard _ (hb (k+1)).1
      constructor
      · intro w hw
        change g^[m*k] w = y at hw
        change g^[m*(k+1)] w = y
        rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, hw, hy]
      · intro sub
        obtain ⟨v, hv⟩ := hs.iterate (m*k) z
        have hzy : g^[m] z = y := by
          cases m with
          | zero => exact (Nat.lt_irrefl _ hm).elim
          | succ m => rw [iterate_succ_apply, he]; exact hy
        have hv' : g^[m*(k+1)] v = y := by
          rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, hv, hzy]
        exact hz (hv.symm.trans (sub hv'))
  exact Nat.not_succ_le_self N ((hgt (N+1)).trans (hb (N+1)).2)

open Polynomial in
theorem dyn_surj [IsAlgClosed K] {d : K ≃+* K} (hd : ∀ x, d x = x ^ 2)
    (s : K ≃+* K) {c : K} (hc : c ≠ 0) : Surjective (dyn d.symm s c) := by
  intro y
  let p : K[X] := X ^ 2 - X - C (-(s.symm y / c))
  have hp : p.natDegree = 2 := by
    unfold p
    rw [natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (fun he => by
    have hz := natDegree_eq_zero_iff_degree_le_zero.mpr he.le
    rw [hp] at hz
    contradiction)
  have hr : z ^ 2 - z - -(s.symm y / c) = 0 := by
    simpa [IsRoot, p] using hz
  refine ⟨d (d z), ?_⟩
  unfold dyn
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, hd,
    show z - z ^ 2 = s.symm y / c by linear_combination -hr,
    mul_div_cancel₀ _ hc, RingEquiv.apply_symm_apply]

theorem periodic_obstruction [IsAlgClosed K] {d s : K ≃+* K}
    (hd : ∀ a, d a = a ^ 2) {Z : Set K} {x y c : K}
    (hc : c ≠ 0) (hz : ∀ k, steps s k c ∈ Z) (hom : Homogeneous Z)
    (hs : Stable (insert x Z) s) (hy : (images Z y).Infinite)
    (h₁ : (images (insert y Z) x).Finite) (h₂ : (images (insert x Z) y).Finite)
    {m : ℕ} (hm : 0 < m) (hp : (dyn d.symm s c)^[m] y = y) : False := by
  have he : dyn d.symm s c (y+1) = dyn d.symm s c y := by simp [dyn]
  apply periodic_growth (dyn_surj hd s hc) (show y + 1 ≠ y by simp) he hm hp
    ((images (insert y Z) x).ncard * (images (insert x Z) y).ncard)
  intro k
  apply fiber_bound (t := steps s (m*k)) hom hy h₁ h₂
  · exact fun e h => fixes_steps hs h _
  · exact fun e h => dyn_steps hd _ e (fun j => h _ (hz j))
  · rw [iterate_mul]
    exact iterate_fixed hp k

section Transport
variable [IsAlgClosed K] {B : Type} [CommRing B] [Nontrivial B] [Algebra B K]

omit [Nontrivial B] in
theorem transport {ι : Type} {v w : ι → K}
    (hv : IsTranscendenceBasis B v) (hw : IsTranscendenceBasis B w) :
    ∃ e : K ≃+* K, (∀ a : B, e (algebraMap B K a) = algebraMap B K a) ∧
      ∀ i, e (v i) = w i := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let A₁ := Algebra.adjoin B (Set.range v)
  let A₂ := Algebra.adjoin B (Set.range w)
  let f : A₁ ≃ₐ[B] A₂ := hv.1.aevalEquiv.symm.trans hw.1.aevalEquiv
  let e := IsAlgClosure.equivOfEquiv K K f.toRingEquiv
  have he (a : A₁) : e (algebraMap A₁ K a) = algebraMap A₂ K (f a) :=
    IsAlgClosure.equivOfEquiv_algebraMap K K f.toRingEquiv a
  refine ⟨e, ?_, ?_⟩
  · intro a
    change e (algebraMap A₁ K (algebraMap B A₁ a)) = _
    rw [he, f.commutes]
    rfl
  · intro i
    have h := he (hv.1.aevalEquiv (MvPolynomial.X i))
    change e (MvPolynomial.aeval v (MvPolynomial.X i : MvPolynomial ι B)) =
      algebraMap A₂ K (hw.1.aevalEquiv (hv.1.aevalEquiv.symm
        (hv.1.aevalEquiv (MvPolynomial.X i)))) at h
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X] at h
    exact h.trans (MvPolynomial.aeval_X (R := B) w i)

theorem send_trans {x y : K} (hx : Transcendental B x) (hy : Transcendental B y) :
    ∃ e : K ≃+* K, (∀ a : B, e (algebraMap B K a) = algebraMap B K a) ∧ e x = y := by
  classical
  have single : ∀ z : K, Transcendental B z → AlgebraicIndepOn B id ({z} : Set K) :=
    fun z hz => (algebraicIndependent_singleton_iff
      (x := fun i : ({z} : Set K) => (i : K)) ⟨z, rfl⟩).mpr hz
  obtain ⟨S, hS, hs⟩ := exists_isTranscendenceBasis_superset (single x hx)
  obtain ⟨T, hT, ht⟩ := exists_isTranscendenceBasis_superset (single y hy)
  let i : S := ⟨x, hS rfl⟩
  let j : T := ⟨y, hT rfl⟩
  obtain ⟨b⟩ := Cardinal.eq.mp (hs.cardinalMk_eq ht)
  let a := b.trans (Equiv.swap (b i) j)
  obtain ⟨e, he, ha⟩ := transport hs (ht.comp_equiv a)
  refine ⟨e, he, (ha i).trans ?_⟩
  change (↑(Equiv.swap (b i) j (b i)) : K) = y
  rw [Equiv.swap_apply_left]

end Transport

section Geometry
variable [Algebra (ZMod 2) K]

abbrev geometry (K : Type) [Field K] [Algebra (ZMod 2) K] :=
  AlgebraicIndependent.matroid (ZMod 2) K

theorem fixes_adjoin {Z : Set K} {e : K ≃+* K} (he : fixes Z e)
    (a : Algebra.adjoin (ZMod 2) Z) : e (a : K) = a := by
  have h : e.toRingHom.comp (algebraMap (ZMod 2) K) = algebraMap (ZMod 2) K :=
    Subsingleton.elim _ _
  refine Algebra.adjoin_induction (p := fun x _ => e x = x) he
    (fun r => DFunLike.congr_fun h r) ?_ ?_ a.property
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro x y _ _ hx hy
    rw [map_mul, hx, hy]

theorem closure_iff {Z : Set K} {x : K} :
    x ∈ (geometry K).closure Z ↔ IsAlgebraic (Algebra.adjoin (ZMod 2) Z) x := by
  unfold geometry
  rw [AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem finite_images {Z : Set K} {x : K} (hx : x ∈ (geometry K).closure Z) :
    (images Z x).Finite := by
  obtain ⟨p, hp, hpx⟩ := closure_iff.mp hx
  apply (p.rootSet_finite K).subset
  rintro _ ⟨e, he, rfl⟩
  let f : K →ₐ[Algebra.adjoin (ZMod 2) Z] K :=
    { e.toRingHom with commutes' := fixes_adjoin he }
  apply Polynomial.mem_rootSet.mpr
  refine ⟨hp, ?_⟩
  change Polynomial.aeval (f x) p = 0
  rw [Polynomial.aeval_algHom_apply, hpx, map_zero]

variable [IsAlgClosed K]

theorem send_generic {Z : Set K} {x y : K}
    (hx : x ∉ (geometry K).closure Z) (hy : y ∉ (geometry K).closure Z) :
    ∃ e : K ≃+* K, fixes Z e ∧ e x = y := by
  obtain ⟨e, he, h⟩ := send_trans (B := Algebra.adjoin (ZMod 2) Z)
    (x := x) (y := y) (mt closure_iff.mpr hx) (mt closure_iff.mpr hy)
  exact ⟨e, fun a ha => he ⟨a, Algebra.subset_adjoin ha⟩, h⟩

include K in
theorem homogeneous_field (Z : Set K) : Homogeneous Z := by
  intro x y hx hy
  exact send_generic (fun h => hx (finite_images h)) (fun h => hy (finite_images h))

open Polynomial in
theorem infinite_images {Z : Set K} {x : K} (hx : x ∉ (geometry K).closure Z) :
    (images Z x).Infinite := by
  let B := Algebra.adjoin (ZMod 2) Z
  have ht : Transcendental B x := mt closure_iff.mpr hx
  have inj : Injective (fun n : ℕ => x ^ (n+1)) := by
    intro n m h
    have he : (X : B[X]) ^ (n+1) = X ^ (m+1) := by
      apply (transcendental_iff_injective.mp ht)
      rw [aeval_X_pow, aeval_X_pow]
      exact h
    have hn := congrArg natDegree he
    rw [natDegree_X_pow, natDegree_X_pow] at hn
    exact Nat.succ.inj hn
  apply Set.infinite_of_injective_forall_mem inj
  intro n
  exact send_generic hx (fun h => (ht.pow (Nat.succ_pos n)) (closure_iff.mp h))

end Geometry

theorem remove_variable {α : Type} {M : Matroid α} {Y T : Set α}
    (hi : M.Indep (Y ∪ T)) {y : α}
    (hy : y ∈ M.closure (Y ∪ T)) (hn : y ∉ M.closure Y) :
    ∃ x ∈ T, y ∉ M.closure (M.closure Y ∪ (T \ {x})) := by
  classical
  have : Nonempty T := by
    by_contra he
    have ht : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x h => he ⟨⟨x,h⟩⟩)
    rw [ht, Set.union_empty] at hy
    exact hn hy
  let U := fun i : T => Y ∪ (T \ {(i : α)})
  have hs : ∀ i, U i ⊆ Y ∪ T := fun _ => Set.union_subset_union_right _ Set.sdiff_subset
  have hsub : (⋂ i, U i) ⊆ Y := by
    intro z hz
    by_contra h
    have ha : ∀ i : T, z ∈ T \ {(i : α)} :=
      fun i => (Set.mem_iInter.mp hz i).resolve_left h
    obtain ⟨i⟩ := ‹Nonempty T›
    exact (ha ⟨z, (ha i).1⟩).2 rfl
  by_contra! h
  apply hn
  apply M.closure_subset_closure hsub
  rw [hi.closure_iInter_eq_biInter_closure_of_forall_subset hs]
  apply Set.mem_iInter.mpr
  intro i
  have hh := h i i.property
  rw [M.closure_union_closure_left_eq] at hh
  exact hh

theorem preserve_periodic [Algebra (ZMod 2) K] [IsAlgClosed K]
    {d s : K ≃+* K} (hd : ∀ a, d a = a ^ 2) {Y T : Set K}
    (hi : (geometry K).Indep (Y ∪ T)) (hs : Stable ((geometry K).closure Y ∪ T) s)
    {y c : K} (hc : c ≠ 0) (hcY : ∀ k, steps s k c ∈ (geometry K).closure Y)
    (hy : y ∈ (geometry K).closure (Y ∪ T))
    {m : ℕ} (hm : 0 < m) (hp : (dyn d.symm s c)^[m] y = y) :
    y ∈ (geometry K).closure Y := by
  classical
  by_contra hn
  obtain ⟨x, hx, hnot⟩ := remove_variable hi hy hn
  let Z := (geometry K).closure Y ∪ (T \ {x})
  have hz : insert x Z = (geometry K).closure Y ∪ T := by
    ext a
    simp only [Z, Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  have hh : y ∈ (geometry K).closure (insert x Z) := by
    rw [hz, Matroid.closure_union_closure_left_eq]
    exact hy
  have he : x ∈ (geometry K).closure (insert y Z) :=
    Matroid.mem_closure_insert hnot hh
  exact periodic_obstruction (Z := Z) hd hc (fun k => Or.inl (hcY k))
    (homogeneous_field Z) (by rw [hz]; exact hs)
    (infinite_images hnot) (finite_images he) (finite_images hh) hm hp

section Seed
variable [Algebra (ZMod 2) K] [IsAlgClosed K] {d s : K ≃+* K}

theorem closure_of_finite_images {Z : Set K} {x : K} (hf : (images Z x).Finite) :
    x ∈ (geometry K).closure Z := by
  by_contra hn
  exact infinite_images hn hf

theorem move_closure {Z W : Set K} (s : K ≃+* K)
    (h : ∀ z ∈ Z, s z ∈ W) {x : K} (hx : x ∈ (geometry K).closure Z) :
    s x ∈ (geometry K).closure W := by
  apply closure_of_finite_images
  apply ((finite_images hx).image s).subset
  rintro _ ⟨e, he, rfl⟩
  refine ⟨pull s e x, ⟨pull s e, ?_, rfl⟩, ?_⟩
  · intro z hz
    rw [pull_val, he _ (h z hz), RingEquiv.symm_apply_apply]
  · rw [pull_val, RingEquiv.apply_symm_apply]

def raw (h : K ≃+* K) (c x : K) := c * (h (h x) - h x)

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem raw_map (hd : ∀ x, d x = x ^ 2) (c x : K) (e : K ≃+* K) :
    e (raw d.symm c x) = raw d.symm (e c) (e x) := by
  unfold raw
  rw [map_mul, map_sub, root_comm hd, root_comm hd]

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem raw_kernel (hd : ∀ x, d x = x ^ 2) {c z : K} (hc : c ≠ 0)
    (hz : raw d.symm c z = 0) : z = 0 ∨ z = 1 := by
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)
  have h' : d.symm z = z := d.symm.injective h
  have h'' : z ^ 2 = z := by rw [← hd, ← h', RingEquiv.apply_symm_apply, h']
  have : z * (z - 1) = 0 := by rw [mul_sub_one, ← sq, h'', sub_self]
  exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp

omit [Algebra (ZMod 2) K] in
theorem raw_fiber (hd : ∀ x, d x = x ^ 2) {c : K} (hc : c ≠ 0) (a : K) :
    (raw d.symm c ⁻¹' {a}).Finite := by
  obtain ⟨b, hb⟩ := dyn_surj hd (RingEquiv.refl K) hc a
  change raw d.symm c b = a at hb
  apply ((Set.finite_singleton b).insert (1+b)).subset
  intro z hz
  change raw d.symm c z = a at hz
  have h : raw d.symm c (z-b) = 0 := by
    unfold raw at *
    rw [map_sub, map_sub]
    linear_combination hz - hb
  rcases raw_kernel hd hc h with h0 | h1
  · exact Or.inr (sub_eq_zero.mp h0)
  · exact Or.inl (sub_eq_iff_eq_add.mp h1)

theorem raw_closure (hd : ∀ x, d x = x ^ 2) {Z : Set K} {c : K}
    (hc : c ≠ 0) (hZ : c ∈ Z) (x : K) :
    raw d.symm c x ∈ (geometry K).closure Z ↔ x ∈ (geometry K).closure Z := by
  constructor
  · intro h
    apply closure_of_finite_images
    have hf : (raw d.symm c ⁻¹' images Z (raw d.symm c x)).Finite :=
      (finite_images h).preimage' (fun a _ => raw_fiber hd hc a)
    apply hf.subset
    rintro _ ⟨e, he, rfl⟩
    exact ⟨e, he, by rw [raw_map hd, he c hZ]⟩
  · intro h
    apply closure_of_finite_images
    apply ((finite_images h).image (raw d.symm c)).subset
    rintro _ ⟨e, he, rfl⟩
    exact ⟨e x, ⟨e, he, rfl⟩, by rw [raw_map hd, he c hZ]⟩

theorem coeff_closure (hd : ∀ x, d x = x ^ 2) {Z : Set K} {c x : K}
    (hx : x ∈ (geometry K).closure Z)
    (hy : raw d.symm c x ∈ (geometry K).closure Z) (hn : raw d.symm c x ≠ 0) :
    c ∈ (geometry K).closure Z := by
  have hn' : d.symm (d.symm x) - d.symm x ≠ 0 := (mul_ne_zero_iff.mp hn).2
  apply closure_of_finite_images
  apply (((finite_images hx).prod (finite_images hy)).image
    (fun p => p.2 / (d.symm (d.symm p.1) - d.symm p.1))).subset
  rintro _ ⟨e, he, rfl⟩
  refine ⟨(e x, e (raw d.symm c x)), ⟨⟨e, he, rfl⟩, ⟨e, he, rfl⟩⟩, ?_⟩
  change e (raw d.symm c x) / (d.symm (d.symm (e x)) - d.symm (e x)) = e c
  rw [← root_comm hd e x, ← root_comm hd e, ← map_sub, ← map_div₀]
  unfold raw
  rw [mul_div_cancel_right₀ _ hn']

def band (u : ℝ → ℤ → K) (b : Bool) (n : ℕ) : Set K :=
  {x | ∃ i j, x = u i j ∧ (if b then 1 ≤ j + (n : ℤ) else j ≤ (n : ℤ))}

def seed (u : ℝ → ℤ → K) : Set K := {x | ∃ i j, x = u i j}

omit [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem band_mono (u : ℝ → ℤ → K) (b : Bool) : Monotone (band u b) := by
  intro m n h x hx
  obtain ⟨i, j, rfl, hj⟩ := hx
  refine ⟨i, j, rfl, ?_⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

omit [IsAlgClosed K] in
theorem band_cover (u : ℝ → ℤ → K) (b : Bool) {x : K}
    (hx : x ∈ (geometry K).closure (seed u)) :
    ∃ n, x ∈ (geometry K).closure (band u b n) := by
  obtain ⟨I, hi, hf, _, h⟩ := Matroid.exists_mem_finite_closure_of_mem_closure hx
  have hh : (hf.toFinset : Set K) ⊆ ⋃ n, band u b n := by
    rw [Set.Finite.coe_toFinset]
    intro a ha
    obtain ⟨i, j, rfl⟩ := hi ha
    apply Set.mem_iUnion.mpr
    refine ⟨j.natAbs + 1, i, j, rfl, ?_⟩
    have hneg : -j ≤ |j| := by simpa using le_abs_self (-j)
    have hpos := le_abs_self j
    cases b <;> simp <;> omega
  obtain ⟨n, hn⟩ := (band_mono u b).directed_le.exists_mem_subset_of_finset_subset_biUnion hh
  rw [Set.Finite.coe_toFinset] at hn
  exact ⟨n, (geometry K).closure_subset_closure hn h⟩

omit [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem period_band {V : ℕ → Set K} (hv : Monotone V) {g : K → K}
    {m : ℕ} (hm : 0 < m) {x : K} (hp : g^[m] x = x) (hx : ∃ n, x ∈ V n)
    (h : (∀ n z, z ∈ V (n+1) → g z ∈ V n) ∨
         (∀ n z, g z ∈ V (n+1) → z ∈ V n)) : x ∈ V 0 := by
  obtain ⟨n, hn⟩ := hx
  let k := m * n
  have hk : n ≤ k := by simpa using Nat.mul_le_mul_right n hm
  have hxk := hv hk hn
  have hpk : g^[k] x = x := by
    unfold k
    rw [iterate_mul]
    exact iterate_fixed hp n
  rcases h with h | h
  · have aux : ∀ r z, z ∈ V r → g^[r] z ∈ V 0 := by
      intro r
      induction r with
      | zero => exact fun _ hz => hz
      | succ r ih => exact fun z hz => ih (g z) (h r z hz)
    exact hpk ▸ aux k x hxk
  · have aux : ∀ r z, g^[r] z ∈ V r → z ∈ V 0 := by
      intro r
      induction r with
      | zero => exact fun _ hz => hz
      | succ r ih =>
        intro z hz
        rw [iterate_succ_apply'] at hz
        exact ih z (h r _ hz)
    exact aux k x (by rwa [hpk])

theorem seed_constant (hd : ∀ x, d x = x ^ 2) (u : ℝ → ℤ → K)
    (hi : Injective (fun p : ℝ × ℤ => u p.1 p.2))
    (hu : ∀ i j, s (u i j) = u i (j+1)) (hind : (geometry K).Indep (seed u))
    (i : ℝ) (hc : u i 0 ≠ 0) {x : K} (hx : x ∈ (geometry K).closure (seed u))
    {m : ℕ} (hm : 0 < m) (hp : (dyn d.symm s (u i 0))^[m] x = x) :
    x ∈ (geometry K).closure ∅ := by
  have hb (b : Bool) : x ∈ (geometry K).closure (band u b 0) := by
    have hm' : Monotone (fun n => (geometry K).closure (band u b n)) :=
      fun _ _ h => (geometry K).closure_subset_closure (band_mono u b h)
    apply period_band hm' hm hp (band_cover u b hx)
    cases b
    · right
      intro n z hz
      apply (raw_closure hd hc (Z := band u false n) ⟨i, 0, rfl, by simp⟩ z).mp
      have hs' : ∀ a ∈ band u false (n+1), s.symm a ∈ band u false n := by
        rintro _ ⟨l, j, rfl, hj⟩
        refine ⟨l, j-1, ?_, ?_⟩
        · apply s.injective
          rw [RingEquiv.apply_symm_apply, hu]
          simp
        · simp at hj ⊢
          omega
      have h := move_closure s.symm hs' hz
      change s.symm (s (raw d.symm (u i 0) z)) ∈ _ at h
      rwa [RingEquiv.symm_apply_apply] at h
    · left
      intro n z hz
      have hs' : ∀ a ∈ band u true (n+1), s a ∈ band u true n := by
        rintro _ ⟨l, j, rfl, hj⟩
        refine ⟨l, j+1, hu l j, ?_⟩
        simp at hj ⊢
        omega
      exact move_closure s hs' ((raw_closure hd hc (Z := band u true (n+1))
        ⟨i, 0, rfl, by simp⟩ z).mpr hz)
  have hsub (b : Bool) : band u b 0 ⊆ seed u := by
    rintro _ ⟨l, j, rfl, _⟩
    exact ⟨l, j, rfl⟩
  have h0 : band u true 0 ∩ band u false 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨l, j, rfl, hj⟩, ⟨l', j', h, hj'⟩⟩
    have he : (l,j) = (l',j') := hi h
    cases he
    simp at hj hj'
    omega
  rw [← h0, (hind.subset (Set.union_subset (hsub true) (hsub false))).closure_inter_eq_inter_closure]
  exact ⟨hb true, hb false⟩

theorem seed_free (hd : ∀ x, d x = x ^ 2) (u : ℝ → ℤ → K)
    (hi : Injective (fun p : ℝ × ℤ => u p.1 p.2))
    (hu : ∀ i j, s (u i j) = u i (j+1)) (hind : (geometry K).Indep (seed u))
    (i : ℝ) (hc : u i 0 ≠ 0) {x : K} (hx : x ∈ (geometry K).closure (seed u))
    {m : ℕ} (hm : 0 < m) (hp : (dyn d.symm s (u i 0))^[m] x = x) : x = 0 := by
  have hc' : u i 0 ∉ (geometry K).closure ∅ :=
    fun h => hind.notMem_closure_sdiff_of_mem (show u i 0 ∈ seed u from ⟨i, 0, rfl⟩)
      ((geometry K).closure_subset_closure (Set.empty_subset _) h)
  have h₀ := seed_constant hd u hi hu hind i hc hx hm hp
  let g := dyn d.symm s (u i 0)
  have h₁ : g x ∈ (geometry K).closure (seed u) := by
    apply move_closure s (Z := seed u) _ ((raw_closure hd hc (Z := seed u)
      ⟨i, 0, rfl⟩ x).mpr hx)
    rintro _ ⟨l, j, rfl⟩
    exact ⟨l, j+1, hu l j⟩
  have hp' : g^[m] (g x) = g x := (Commute.iterate_self g m x).trans (congrArg g hp)
  have h₂ := seed_constant hd u hi hu hind i hc h₁ hm hp'
  have h₃ := move_closure s.symm (W := ∅) (fun _ h => h.elim) h₂
  change s.symm (s (raw d.symm (u i 0) x)) ∈ _ at h₃
  rw [RingEquiv.symm_apply_apply] at h₃
  by_cases hn : raw d.symm (u i 0) x = 0
  · have hg : g x = 0 := by change s (raw d.symm (u i 0) x) = 0; rw [hn, map_zero]
    have h0 : g 0 = 0 := by simp [g, dyn]
    cases m with
    | zero => exact (Nat.lt_irrefl _ hm).elim
    | succ m => exact hp.symm.trans (by change g^[m+1] x = 0; rw [iterate_succ_apply, hg, iterate_fixed h0])
  · exact (hc' (coeff_closure hd h₀ h₃ hn)).elim

end Seed

section FamilyBuild
variable [Algebra (ZMod 2) K] [IsAlgClosed K] {d s : K ≃+* K}

structure Layers (s : K ≃+* K) where
  u : ℝ → ℤ → K
  unique : Injective (fun p : ℝ × ℤ => u p.1 p.2)
  shift : ∀ i j, s (u i j) = u i (j+1)
  start : (geometry K).Indep (seed u)
  Y : ℕ → Set K
  T : ℕ → Set K
  init : Y 0 = seed u
  succ : ∀ n, Y (n+1) = Y n ∪ T n
  indep : ∀ n, (geometry K).Indep (Y n ∪ T n)
  stable : ∀ n, Stable ((geometry K).closure (Y n) ∪ T n) s
  exhaust : ∀ x, ∃ n, x ∈ (geometry K).closure (Y n)

def FreeAt (h s : K ≃+* K) (c : K) : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {x}, (dyn h s c)^[m] x = x → x = 0

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem free_transfer (hd : ∀ x, d x = x ^ 2) (e : K ≃+* K)
    (h : ∀ x, e (s x) = s (e x)) {c : K}
    (hf : FreeAt d.symm s c) : FreeAt d.symm s (e.symm c) := by
  have hg : Semiconj e (dyn d.symm s (e.symm c)) (dyn d.symm s c) := by
    intro x
    unfold dyn
    rw [h, map_mul, RingEquiv.apply_symm_apply, map_sub, root_comm hd, root_comm hd]
  intro m hm x hx
  apply e.injective
  rw [map_zero]
  exact hf hm (((hg.iterate_right m) x).symm.trans (congrArg e hx))

omit [IsAlgClosed K] in
theorem steps_seed (L : Layers s) (i : ℝ) (k : ℕ) :
    steps s k (L.u i 0) ∈ seed L.u := by
  induction k with
  | zero => exact ⟨i, 0, rfl⟩
  | succ k ih =>
    obtain ⟨j, l, h⟩ := ih
    exact ⟨j, l+1, (congrArg s h).trans (L.shift j l)⟩

omit [IsAlgClosed K] in
theorem seed_generic (L : Layers s) (i : ℝ) :
    L.u i 0 ∉ (geometry K).closure ∅ := by
  intro h
  exact L.start.notMem_closure_sdiff_of_mem (show L.u i 0 ∈ seed L.u from ⟨i, 0, rfl⟩)
    ((geometry K).closure_subset_closure (Set.empty_subset _) h)

theorem not_generic_zero : (0 : K) ∈ (geometry K).closure ∅ := by
  apply closure_of_finite_images
  apply (Set.finite_singleton (0 : K)).subset
  rintro _ ⟨e, _, rfl⟩
  exact map_zero e

theorem free_seed (L : Layers s) (hd : ∀ x, d x = x ^ 2) (i : ℝ) :
    FreeAt d.symm s (L.u i 0) := by
  intro m hm x hx
  have hc : L.u i 0 ≠ 0 := fun he => seed_generic L i (he.symm ▸ not_generic_zero)
  have hsub (n : ℕ) : seed L.u ⊆ L.Y n := by
    induction n with
    | zero => rw [L.init]
    | succ n ih =>
      rw [L.succ]
      exact fun a ha => Or.inl (ih ha)
  obtain ⟨n, hn⟩ := L.exhaust x
  induction n with
  | zero =>
    rw [L.init] at hn
    exact seed_free hd L.u L.unique L.shift L.start i hc hn hm hx
  | succ n ih =>
    rw [L.succ] at hn
    apply ih
    exact preserve_periodic hd (L.indep n) (L.stable n) hc
      (fun k => (geometry K).mem_closure_of_mem (hsub n (steps_seed L i k))
        (Set.subset_univ _)) hn hm hx

def Layers.row (L : Layers s) (i : ℝ) := Set.range (L.u i)

omit [IsAlgClosed K] in
theorem Layers.row_sub (L : Layers s) (i : ℝ) : L.row i ⊆ seed L.u := by
  rintro _ ⟨j, rfl⟩
  exact ⟨i, j, rfl⟩

omit [IsAlgClosed K] in
theorem Layers.row_sep (L : Layers s) {i j : ℝ} {c : K}
    (hi : c ∈ (geometry K).closure (L.row i)) (hj : c ∈ (geometry K).closure (L.row j))
    (hn : c ∉ (geometry K).closure ∅) : i = j := by
  by_contra he
  have h0 : L.row i ∩ L.row j = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
    have hp : (j,l) = (i,k) := L.unique hl
    exact he (congrArg Prod.fst hp.symm)
  apply hn
  rw [← h0, (L.start.subset (Set.union_subset (L.row_sub i)
    (L.row_sub j))).closure_inter_eq_inter_closure]
  exact ⟨hi, hj⟩

theorem root_fixed_closure (hd : ∀ x, d x = x ^ 2) (Z : Set K) {x : K}
    (hx : x ∈ (geometry K).closure Z) : d.symm x ∈ (geometry K).closure Z := by
  apply closure_of_finite_images
  apply ((finite_images hx).image d.symm).subset
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e x, ⟨e, he, rfl⟩, (root_comm hd e x).symm⟩

theorem generic_inverse (e : K ≃+* K) {x : K}
    (hx : x ∉ (geometry K).closure ∅) : e.symm x ∉ (geometry K).closure ∅ := by
  intro h
  have hh := move_closure e (W := ∅) (fun _ hz => hz.elim) h
  rw [RingEquiv.apply_symm_apply] at hh
  exact hx hh

theorem family_of_layers (L : Layers s) (hd : ∀ x, d x = x ^ 2) :
    Nonempty (Family d.symm s) := by
  refine ⟨{ sets := fun i => {c | c ∈ (geometry K).closure (L.row i) ∧
              c ∉ (geometry K).closure ∅ ∧ FreeAt d.symm s c}
            inhabited := fun i => ⟨L.u i 0, (geometry K).mem_closure_of_mem
              (show L.u i 0 ∈ L.row i from ⟨0, rfl⟩) (Set.subset_univ _),
              seed_generic L i, free_seed L hd i⟩
            nz := fun h he => h.2.1 (he.symm ▸ not_generic_zero)
            separate := fun h h' => L.row_sep h.1 h'.1 h.2.1
            shift := ?_
            root := ?_
            free := fun h => h.2.2 }⟩
  · intro i c h
    refine ⟨move_closure s.symm ?_ h.1, generic_inverse s h.2.1,
      free_transfer hd s (fun _ => rfl) h.2.2⟩
    rintro _ ⟨j, rfl⟩
    refine ⟨j-1, ?_⟩
    apply s.injective
    rw [L.shift, RingEquiv.apply_symm_apply]
    simp
  · intro i c h
    refine ⟨root_fixed_closure hd _ h.1, generic_inverse d h.2.1,
      free_transfer hd d ?_ h.2.2⟩
    intro x
    rw [hd, hd, map_pow]

end FamilyBuild

section FiniteCover
variable [Algebra (ZMod 2) K] {ι : Type} {v w : ι → K}

def Covers (v w : ι → K) (S : Set ι) : Prop :=
  S.Finite ∧ v '' S ⊆ (geometry K).closure (w '' S)

def Covered (v w : ι → K) (i : ι) : Prop :=
  ∃ S, i ∈ S ∧ Covers v w S

theorem Covers.empty (v w : ι → K) : Covers v w ∅ := by
  exact ⟨Set.finite_empty, by simp⟩

theorem Covers.union {S T : Set ι} (hs : Covers v w S) (ht : Covers v w T) :
    Covers v w (S ∪ T) := by
  refine ⟨hs.1.union ht.1, ?_⟩
  rw [Set.image_union]
  exact Set.union_subset (hs.2.trans ((geometry K).closure_subset_closure
    (Set.image_mono Set.subset_union_left))) (ht.2.trans ((geometry K).closure_subset_closure
      (Set.image_mono Set.subset_union_right)))

theorem cover_finite {S : Set ι} (hs : S.Finite) (h : ∀ i ∈ S, Covered v w i) :
    ∃ T, S ⊆ T ∧ Covers v w T := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨∅, Set.empty_subset _, Covers.empty _ _⟩
  | @insert i S _ _ ih =>
    obtain ⟨T, ht, ht'⟩ := ih (fun a ha => h a (Set.mem_insert_of_mem _ ha))
    obtain ⟨U, hu, hu'⟩ := h i (Set.mem_insert _ _)
    exact ⟨U ∪ T, Set.insert_subset (Or.inl hu) (ht.trans Set.subset_union_right),
      hu'.union ht'⟩

theorem cover_step {S : Set ι} (B : Set ι) (hb : B.Finite) (hs : ∀ i ∈ S, Covered v w i)
    (h : v '' B ⊆ (geometry K).closure (w '' B ∪ v '' S)) :
    ∀ i ∈ B, Covered v w i := by
  have aux : ∀ U : Set K, U.Finite → U ⊆ (geometry K).closure (w '' B ∪ v '' S) →
      ∃ T, Covers v w T ∧ U ⊆ (geometry K).closure (w '' (B ∪ T)) := by
    intro U hu
    induction U, hu using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨∅, Covers.empty _ _, Set.empty_subset _⟩
    | @insert x U _ _ ih =>
      intro hh
      obtain ⟨T, ht, hu⟩ := ih ((Set.subset_insert _ _).trans hh)
      obtain ⟨I, hi, hfin, _, hx⟩ :=
        Matroid.exists_mem_finite_closure_of_mem_closure (hh (Set.mem_insert _ _))
      have aux' : ∀ J : Set K, J.Finite → J ⊆ w '' B ∪ v '' S →
          ∃ W, Covers v w W ∧ J ⊆ (geometry K).closure (w '' (B ∪ W)) := by
        intro J hj
        induction J, hj using Set.Finite.induction_on with
        | empty => exact fun _ => ⟨∅, Covers.empty _ _, Set.empty_subset _⟩
        | @insert y J _ _ ih' =>
          intro h'
          obtain ⟨W, hw, hj⟩ := ih' ((Set.subset_insert _ _).trans h')
          rcases h' (Set.mem_insert _ _) with hB | ⟨j,hj',rfl⟩
          · exact ⟨W, hw, Set.insert_subset ((geometry K).mem_closure_of_mem
              (Set.image_mono Set.subset_union_left hB) (Set.subset_univ _)) hj⟩
          · obtain ⟨V, hv, hv'⟩ := hs j hj'
            refine ⟨W ∪ V, hw.union hv', Set.insert_subset ?_ (hj.trans ?_)⟩
            · exact (geometry K).closure_subset_closure
                (Set.image_mono (Set.subset_union_right.trans Set.subset_union_right))
                (hv'.2 ⟨j,hv,rfl⟩)
            · exact (geometry K).closure_subset_closure
                (Set.image_mono (Set.union_subset_union_right _ Set.subset_union_left))
      obtain ⟨W, hw, hn⟩ := aux' I hfin hi
      refine ⟨T ∪ W, ht.union hw, Set.insert_subset ?_ (hu.trans ?_)⟩
      · exact (geometry K).closure_subset_closure
          (Set.image_mono (Set.union_subset_union_right _ Set.subset_union_right))
          (Matroid.closure_subset_closure_of_subset_closure hn hx)
      · exact (geometry K).closure_subset_closure
          (Set.image_mono (Set.union_subset_union_right _ Set.subset_union_left))
  obtain ⟨T, ht, hv⟩ := aux _ (hb.image v) h
  intro i hi
  refine ⟨B ∪ T, Or.inl hi, hb.union ht.1, ?_⟩
  rw [Set.image_union]
  exact Set.union_subset hv (ht.2.trans ((geometry K).closure_subset_closure
    (Set.image_mono Set.subset_union_right)))

theorem cover_basis (hv : IsTranscendenceBasis (ZMod 2) v) (hc : ∀ i, Covered v w i) :
    IsTranscendenceBasis (ZMod 2) w := by
  let M := geometry K
  have hb : M.IsBase (Set.range v) :=
    AlgebraicIndependent.matroid_isBase_iff.mpr hv.to_subtype_range
  have hi : AlgebraicIndependent (ZMod 2) w := by
    apply algebraicIndependent_of_finite_type
    intro S hs
    obtain ⟨T, ht, hT⟩ := cover_finite hs (fun i _ => hc i)
    have hvi := hb.indep.subset (Set.image_subset_range v T)
    have hle : T.encard ≤ M.eRk (w '' T) := by
      rw [← M.eRk_closure_eq]
      exact (hv.1.injective.encard_image T).symm.le.trans (hvi.encard_le_eRk_of_subset hT.2)
    have hinj := hT.1.injOn_of_encard_image_eq
      (le_antisymm (Set.encard_image_le w T) (hle.trans (M.eRk_le_encard _)))
    have hwi : M.Indep (w '' T) :=
      (Matroid.indep_iff_eRk_eq_encard_of_finite (hT.1.image w)).mpr
        (le_antisymm (M.eRk_le_encard _) ((Set.encard_image_le w T).trans hle))
    exact (algebraicIndependent_image (hinj.mono ht)).mpr
      (AlgebraicIndependent.matroid_indep_iff.mp (hwi.subset (Set.image_mono ht)))
  have hsub : Set.range v ⊆ M.closure (Set.range w) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨S, hS, hs⟩ := hc i
    exact M.closure_subset_closure (Set.image_subset_range w S) (hs.2 ⟨i,hS,rfl⟩)
  apply (isTranscendenceBasis_subtype_range hi.injective).mp
  apply AlgebraicIndependent.matroid_isBase_iff.mp
  apply Matroid.Indep.isBase_of_spanning (AlgebraicIndependent.matroid_indep_iff.mpr hi.coe_range)
  apply (Matroid.spanning_iff_ground_subset_closure (Set.subset_univ _)).mpr
  exact hb.closure_eq.symm.subset.trans (Matroid.closure_subset_closure_of_subset_closure hsub)

end FiniteCover

section PolynomialChange
open MvPolynomial
variable {B : Type} [CommRing B] [IsDomain B] [Algebra B K] [FaithfulSMul B K]
    {ι : Type}

omit [IsDomain B] in
theorem indep_eval [Infinite K] {x : ι → K} (hx : AlgebraicIndependent B x)
    (p : ι → MvPolynomial ι B)
    (hs : Surjective (fun a : ι → K => fun i => aeval a (p i))) :
    AlgebraicIndependent B (fun i => aeval x (p i)) := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  intro f g h
  have he : bind₁ p f = bind₁ p g := by
    apply algebraicIndependent_iff_injective_aeval.mp hx
    rw [aeval_bind₁, aeval_bind₁]
    exact h
  apply MvPolynomial.map_injective (algebraMap B K) (FaithfulSMul.algebraMap_injective B K)
  apply MvPolynomial.funext
  intro y
  obtain ⟨a, rfl⟩ := hs y
  rw [eval_map, eval_map, ← aeval_def, ← aeval_def, ← aeval_bind₁, ← aeval_bind₁, he]

omit [IsDomain B] [FaithfulSMul B K] in
theorem eval_mem (x : ι → K) (p : MvPolynomial ι B) :
    aeval x p ∈ Algebra.adjoin B (Set.range x) := by
  rw [← aeval_range]
  exact ⟨p, rfl⟩

theorem eval_span [Infinite K] [Finite ι] {x : ι → K} (hx : AlgebraicIndependent B x)
    (p : ι → MvPolynomial ι B)
    (hs : Surjective (fun a : ι → K => fun i => aeval a (p i))) :
    ∀ i, IsAlgebraic (Algebra.adjoin B (Set.range (fun j => aeval x (p j)))) (x i) := by
  let y := fun j => aeval x (p j)
  let M := AlgebraicIndependent.matroid B K
  have hy : AlgebraicIndependent B y := indep_eval hx p hs
  have hi : M.Indep (Set.range y) := AlgebraicIndependent.matroid_indep_iff.mpr hy.coe_range
  have hsub : Set.range y ⊆ M.closure (Set.range x) := by
    rintro _ ⟨i, rfl⟩
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact isAlgebraic_algebraMap (A := K)
      (⟨_, eval_mem x (p i)⟩ : Algebra.adjoin B (Set.range x))
  have hf : M.IsRkFinite (Set.range y) := hi.isBasis_self.isRkFinite_of_finite (Set.finite_range y)
  have hr : M.eRk (M.closure (Set.range x)) ≤ M.eRk (Set.range y) := by
    rw [M.eRk_closure_eq, hi.eRk_eq_encard]
    apply (M.eRk_le_encard _).trans
    rw [← Set.image_univ, ← Set.image_univ (f := y), hy.injective.encard_image]
    exact Set.encard_image_le _ _
  have eq := hf.closure_eq_closure_of_subset_of_eRk_ge_eRk hsub hr
  rw [M.closure_closure] at eq
  intro i
  have h : x i ∈ M.closure (Set.range y) := by
    rw [eq]
    exact M.mem_closure_of_mem ⟨i,rfl⟩ (Set.subset_univ _)
  unfold M at h
  rw [AlgebraicIndependent.matroid_closure_eq] at h
  exact h

end PolynomialChange

section Block
variable [Algebra (ZMod 2) K] [IsAlgClosed K] {ι : Type}

abbrev ground (Y : Set K) : Subalgebra (ZMod 2) K :=
  (Subalgebra.algebraicClosure (Algebra.adjoin (ZMod 2) Y) K).restrictScalars (ZMod 2)

omit [IsAlgClosed K] in
theorem ground_eq (Y : Set K) : (ground Y : Set K) = (geometry K).closure Y := by
  unfold geometry
  rw [AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem span_block {Y : Set K} [Finite ι] {x : ι → K}
    (hx : AlgebraicIndependent (Algebra.adjoin (ZMod 2) Y) x)
    (p : ι → MvPolynomial ι (ground Y))
    (hs : Surjective (fun a : ι → K => fun i => MvPolynomial.aeval a (p i))) :
    Set.range x ⊆ (geometry K).closure
      (Set.range (fun j => MvPolynomial.aeval x (p j)) ∪ Y) := by
  rintro _ ⟨i, rfl⟩
  rw [Set.union_comm, ← Matroid.closure_union_closure_left_eq, ← ground_eq Y, closure_iff,
    ← Algebra.restrictScalars_adjoin]
  have h : AlgebraicIndependent (ground Y) x := hx.subalgebraAlgebraicClosure
  exact eval_span h p hs i

omit [IsAlgClosed K] in
theorem fix_eval {Y : Set K} {e : K ≃+* K} (he : fixes ((geometry K).closure Y) e)
    {x : ι → K} (hx : ∀ i, e (x i) = x i) (p : MvPolynomial ι (ground Y)) :
    e (MvPolynomial.aeval x p) = MvPolynomial.aeval x p := by
  rw [← ground_eq] at he
  have h := eval_mem x p
  change MvPolynomial.aeval x p ∈
    (Algebra.adjoin (ground Y) (Set.range x)).restrictScalars (ZMod 2) at h
  rw [Algebra.restrictScalars_adjoin] at h
  have hf : fixes ((ground Y : Set K) ∪ Set.range x) e := by
    rintro z (hz | ⟨i,rfl⟩)
    · exact he _ hz
    · exact hx i
  exact fixes_adjoin hf ⟨_, h⟩

end Block

abbrev Index := (ℝ × ℤ) ⊕ (ℕ × (Σ n : ℕ, ℝ × Fin n))

def entry (l n : ℕ) (r : ℝ) (i : Fin n) : Index := .inr (l, ⟨n, r, i⟩)

abbrev Systems (K : Type) [Field K] (n : ℕ) := Fin n → MvPolynomial (Fin n) K

open Cardinal in
theorem index_size : Cardinal.mk Index ≤ Cardinal.mk ℝ := by
  let f : (Σ n : ℕ, ℝ × Fin n) → ℕ × ℝ × ℕ :=
    fun a => (a.1, a.2.1, a.2.2.val)
  have hi : Injective f := by
    rintro ⟨n,r,i⟩ ⟨m,s,j⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    rw [Fin.ext h]
  have h := Cardinal.mk_le_of_injective hi
  simp only [mk_prod, lift_id, mk_nat, mk_mul_aleph0_eq, aleph0_mul_mk_eq] at h
  unfold Index
  simp only [mk_sum, lift_id, mk_prod, mk_int, mk_nat, mk_mul_aleph0_eq]
  calc
    _ ≤ Cardinal.mk ℝ + ℵ₀ * Cardinal.mk ℝ := by gcongr
    _ = _ := by rw [aleph0_mul_mk_eq, add_mk_eq_self]

theorem systems_surj [Algebra (ZMod 2) K] [IsAlgClosed K] {v : Index → K}
    (hv : IsTranscendenceBasis (ZMod 2) v) (n : ℕ) :
    ∃ f : ℝ → Systems K n, Surjective f := by
  have h := IsAlgClosed.cardinal_le_max_transcendence_basis' v hv
  have hk : Cardinal.mk K ≤ Cardinal.mk ℝ :=
    h.trans (max_le (max_le (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk ℝ))
      index_size) (Cardinal.aleph0_le_mk ℝ))
  have hp : Cardinal.mk (MvPolynomial (Fin n) K) ≤ Cardinal.mk ℝ :=
    MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le hk
      (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk ℝ))) (Cardinal.aleph0_le_mk ℝ))
  have ht : Cardinal.mk (Systems K n) ≤ Cardinal.mk ℝ := by
    unfold Systems
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fin]
    exact Cardinal.power_nat_le_max.trans (max_le hp (Cardinal.aleph0_le_mk ℝ))
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp ht
  exact ⟨invFun f, invFun_surjective f.injective⟩

theorem supply :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : IsAlgClosed K) (_ : Algebra (ZMod 2) K)
      (v : Index → K), IsTranscendenceBasis (ZMod 2) v := by
  let P := MvPolynomial Index (ZMod 2)
  let F := FractionRing P
  have hF : Algebra.IsAlgebraic P F :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff P F F).mpr (isAlgebraic_algebraMap (A := F) x)⟩
  have h := (IsTranscendenceBasis.mvPolynomial Index (ZMod 2)).algebraMap_comp (A := F)
  let L := AlgebraicClosure F
  let : CharP L 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) L).injective 2
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, _,
    h.algebraMap_comp (A := L)⟩

def level : Index → ℕ
  | .inl _ => 0
  | .inr (l, _) => l+1

def before (l : ℕ) := {i : Index | level i ≤ l}

def stage (v : Index → K) (l : ℕ) := v '' before l

def nextVars (v : Index → K) (l : ℕ) := v '' {i | level i = l+1}

def initial (v : Index → K) (i : ℝ) (j : ℤ) := v (.inl (i,j))

def turn : Index ≃ Index where
  toFun
    | .inl (i,j) => .inl (i,j+1)
    | .inr b => .inr b
  invFun
    | .inl (i,j) => .inl (i,j-1)
    | .inr b => .inr b
  left_inv := by rintro (⟨i,j⟩ | b) <;> simp
  right_inv := by rintro (⟨i,j⟩ | b) <;> simp

omit [Field K] in
theorem stage_mono (v : Index → K) : Monotone (stage v) :=
  fun _ _ h => Set.image_mono (fun _ hi => le_trans hi h)

omit [Field K] in
theorem stage_zero (v : Index → K) : stage v 0 = seed (initial v) := by
  ext x
  constructor
  · rintro ⟨⟨i,j⟩ | ⟨l,b⟩, h, rfl⟩
    · exact ⟨i,j,rfl⟩
    · exact (Nat.not_succ_le_zero l h).elim
  · rintro ⟨i,j,rfl⟩
    exact ⟨.inl (i,j),Nat.le_refl 0,rfl⟩

omit [Field K] in
theorem stage_succ (v : Index → K) (l : ℕ) :
    stage v (l+1) = stage v l ∪ nextVars v l := by
  unfold stage nextVars
  rw [← Set.image_union]
  congr 1
  ext i
  simp only [before, Set.mem_ofPred_eq, Set.mem_union]
  omega

section Stages
variable [Algebra (ZMod 2) K] [IsAlgClosed K] {v : Index → K}

omit [IsAlgClosed K] in
theorem stage_indep (hv : AlgebraicIndependent (ZMod 2) v) (l : ℕ) :
    (geometry K).Indep (stage v l) :=
  (show (geometry K).Indep (Set.range v) from
    AlgebraicIndependent.matroid_indep_iff.mpr hv.coe_range).subset (Set.image_subset_range _ _)

omit [IsAlgClosed K] in
theorem stage_exhaust (hv : IsTranscendenceBasis (ZMod 2) v) (x : K) :
    ∃ n, x ∈ (geometry K).closure (stage v n) := by
  have hb : (geometry K).IsBase (Set.range v) :=
    AlgebraicIndependent.matroid_isBase_iff.mpr hv.to_subtype_range
  have hx : x ∈ (geometry K).closure (Set.range v) := by
    rw [hb.closure_eq]
    exact Set.mem_univ _
  obtain ⟨I, hi, hf, _, h⟩ := Matroid.exists_mem_finite_closure_of_mem_closure hx
  have hh : (hf.toFinset : Set K) ⊆ ⋃ n, stage v n := by
    rw [Set.Finite.coe_toFinset]
    intro a ha
    obtain ⟨i,rfl⟩ := hi ha
    exact Set.mem_iUnion.mpr ⟨level i, i, Nat.le_refl (level i), rfl⟩
  obtain ⟨n, hn⟩ := (stage_mono v).directed_le.exists_mem_subset_of_finset_subset_biUnion hh
  rw [Set.Finite.coe_toFinset] at hn
  exact ⟨n, (geometry K).closure_subset_closure hn h⟩

open MvPolynomial in
omit [IsAlgClosed K] in
theorem stage_poly (hv : IsTranscendenceBasis (ZMod 2) v)
    {n : ℕ} (p : MvPolynomial (Fin n) K) :
    ∃ m, ∀ l ≥ m, ∃ q : MvPolynomial (Fin n) (ground (stage v l)),
      ∀ x : Fin n → K, aeval x q = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨m, hm⟩ := stage_exhaust hv a
    refine ⟨m, fun l hl => ?_⟩
    have ha : a ∈ ground (stage v l) := by
      change a ∈ (ground (stage v l) : Set K)
      rw [ground_eq]
      exact (geometry K).closure_subset_closure (stage_mono v hl) hm
    exact ⟨C ⟨a,ha⟩, fun x => by rw [aeval_C, eval_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b, fun l hl => ?_⟩
    obtain ⟨f,hf⟩ := ha l ((le_max_left _ _).trans hl)
    obtain ⟨g,hg⟩ := hb l ((le_max_right _ _).trans hl)
    exact ⟨f+g, fun x => by rw [map_add, hf, hg, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a, fun l hl => ?_⟩
    obtain ⟨q,hq⟩ := ha l hl
    exact ⟨q * X i, fun x => by rw [map_mul, hq, aeval_X, map_mul, eval_X]⟩

abbrev ChoicePoly (v : Index → K) :=
  ∀ l n : ℕ, ℝ → Fin n → MvPolynomial (Fin n) (ground (stage v l))

def applyPoly (p : ChoicePoly v) (l n : ℕ) (r : ℝ) (a : Fin n → K) (j : Fin n) :=
  MvPolynomial.aeval a (p l n r j)

theorem choose_polys (hv : IsTranscendenceBasis (ZMod 2) v) :
    ∃ p : ChoicePoly v, (∀ l n r, Surjective (applyPoly p l n r)) ∧
      ∀ (n : ℕ) (f : (Fin n → K) → Fin n → K),
        (∀ i, ∃ q : MvPolynomial (Fin n) K, ∀ x, f x i = MvPolynomial.eval x q) →
        Surjective f → ∃ l r, applyPoly p l n r = f := by
  classical
  choose data hd using systems_surj hv
  let f := fun n r (a : Fin n → K) (i : Fin n) => MvPolynomial.eval a (data n r i)
  have aux : ∀ l n r, ∃ q : Fin n → MvPolynomial (Fin n) (ground (stage v l)),
      Surjective (fun a : Fin n → K => fun i => MvPolynomial.aeval a (q i)) ∧
      (Surjective (f n r) → (∀ i, ∃ b : MvPolynomial (Fin n) (ground (stage v l)),
        ∀ a : Fin n → K, MvPolynomial.aeval a b = f n r a i) →
        (fun a : Fin n → K => fun i => MvPolynomial.aeval a (q i)) = f n r) := by
    intro l n r
    by_cases h : Surjective (f n r) ∧ (∀ i, ∃ b : MvPolynomial (Fin n) (ground (stage v l)),
        ∀ a : Fin n → K, MvPolynomial.aeval a b = f n r a i)
    · choose q hq using h.2
      have e : (fun a : Fin n → K => fun i => MvPolynomial.aeval a (q i)) = f n r :=
        funext (fun a => funext (fun i => hq i a))
      exact ⟨q, e.symm ▸ h.1, fun _ _ => e⟩
    · exact ⟨MvPolynomial.X, fun a => ⟨a, funext fun i => MvPolynomial.aeval_X a i⟩,
        fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose p hp hp' using aux
  refine ⟨p, hp, ?_⟩
  intro n g hq hg
  choose q h using hq
  obtain ⟨r,hr⟩ := hd n q
  have he : f n r = g := by
    funext a i
    unfold f
    rw [hr, h]
  choose m hm using fun i => stage_poly hv (data n r i)
  refine ⟨Finset.univ.sup m, r, Eq.trans ?_ he⟩
  apply hp'
  · rwa [he]
  · intro i
    exact hm i _ (Finset.le_sup (f := m) (Finset.mem_univ i))

def changeVars (p : ChoicePoly v) : Index → K
  | .inl a => v (.inl a)
  | .inr (l, ⟨n,r,i⟩) => applyPoly p l n r (v ∘ entry l n r) i

theorem entry_inj (l n : ℕ) (r : ℝ) : Injective (entry l n r) := by
  intro i j h
  simpa [entry] using h

theorem good_basis (hv : IsTranscendenceBasis (ZMod 2) v)
    (p : ChoicePoly v) (hp : ∀ l n r, Surjective (applyPoly p l n r)) :
    IsTranscendenceBasis (ZMod 2) (changeVars p) := by
  apply cover_basis hv
  suffices ∀ l, ∀ i ∈ before l, Covered v (changeVars p) i from
    fun i => this (level i) i (Nat.le_refl _)
  intro l
  induction l with
  | zero =>
    rintro (a | ⟨l,b⟩) h
    · refine ⟨{.inl a}, rfl, Set.finite_singleton _, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j = Sum.inl a := hj
      subst j
      exact (geometry K).mem_closure_of_mem ⟨_, rfl, rfl⟩ (Set.subset_univ _)
    · exact (Nat.not_succ_le_zero l h).elim
  | succ l ih =>
    intro a ha
    by_cases h : level a ≤ l
    · exact ih a h
    have he : level a = l+1 := by change level a ≤ l+1 at ha; omega
    rcases a with a | ⟨k, n, r, i⟩
    · simp [level] at he
    simp only [level, Nat.succ.injEq] at he
    subst k
    let b := entry l n r
    have hd : Disjoint (before l) (Set.range b) := by
      rw [Set.disjoint_left]
      rintro _ hm ⟨j,rfl⟩
      exact Nat.not_succ_le_self _ hm
    have hi : AlgebraicIndependent (Algebra.adjoin (ZMod 2) (stage v l)) (v ∘ b) :=
      (hv.1.adjoin_of_disjoint hd).comp (fun i => ⟨b i, ⟨i,rfl⟩⟩)
        (fun _ _ heq => entry_inj l n r (congrArg Subtype.val heq))
    apply cover_step (Set.range b) (Set.finite_range _) ih _ _ (show entry l n r i ∈ Set.range b from ⟨i,rfl⟩)
    rw [← Set.range_comp, ← Set.range_comp]
    exact span_block hi (p l n r) (hp l n r)

theorem make_layers (hv : IsTranscendenceBasis (ZMod 2) v) :
    ∃ s : K ≃+* K, Forward s ∧ Nonempty (Layers s) := by
  obtain ⟨p, hp, hall⟩ := choose_polys hv
  obtain ⟨s, _, hs⟩ := transport hv ((good_basis hv p hp).comp_equiv turn)
  have shift : ∀ i j, s (initial v i j) = initial v i (j+1) :=
    fun i j => hs (.inl (i,j))
  have value (l n : ℕ) (r : ℝ) (i : Fin n) :
      s (v (entry l n r i)) = applyPoly p l n r (v ∘ entry l n r) i := hs _
  have nextFix : ∀ l e, fixes ((geometry K).closure (stage v l) ∪ nextVars v l) e →
      ∀ z ∈ nextVars v l, e (s z) = s z := by
    rintro l e he _ ⟨a | ⟨k,n,r,i⟩, h, rfl⟩
    · change 0 = l+1 at h
      omega
    · change k+1 = l+1 at h
      have : k = l := Nat.succ.inj h
      subst k
      change e (s (v (entry l n r i))) = s (v (entry l n r i))
      rw [value]
      exact fix_eval (fun _ ha => he _ (Or.inl ha))
        (x := v ∘ entry l n r) (fun j => he _ (Or.inr ⟨entry l n r j,rfl,rfl⟩)) (p l n r i)
  have maps (l : ℕ) : ∀ z ∈ (geometry K).closure (stage v l),
      s z ∈ (geometry K).closure (stage v l) := by
    induction l with
    | zero =>
      rw [stage_zero]
      apply move_closure
      rintro _ ⟨i,j,rfl⟩
      exact ⟨i,j+1,shift i j⟩
    | succ l ih =>
      intro z hz
      have hsub : (geometry K).closure (stage v l) ∪ nextVars v l ⊆
          (geometry K).closure (stage v (l+1)) := by
        rw [stage_succ]
        exact Set.union_subset ((geometry K).closure_subset_closure Set.subset_union_left)
          ((geometry K).subset_closure_of_subset Set.subset_union_right (Set.subset_univ _))
      rw [← (geometry K).closure_closure (stage v (l+1))]
      apply move_closure s _ hz
      rw [stage_succ v l]
      intro a ha
      rw [← stage_succ v l]
      rcases ha with ha | ha
      · exact hsub (Or.inl (ih _ ((geometry K).mem_closure_of_mem ha (Set.subset_univ _))))
      · rw [← (geometry K).closure_closure (stage v (l+1))]
        apply closure_of_finite_images
        apply (Set.finite_singleton (s a)).subset
        rintro _ ⟨e, he, rfl⟩
        exact nextFix l e (fun b hb => he _ (hsub hb)) a ha
  refine ⟨s, ?_, ⟨{
                     u := initial v
                     unique := fun _ _ h => Sum.inl.inj (hv.1.injective h)
                     shift := shift
                     start := by rw [← stage_zero]; exact stage_indep hv.1 _
                     Y := stage v
                     T := nextVars v
                     init := stage_zero v
                     succ := stage_succ v
                     indep := fun l => by rw [← stage_succ]; exact stage_indep hv.1 _
                     stable := ?_
                     exhaust := stage_exhaust hv }⟩⟩
  · intro n hn f hf hsurj
    obtain ⟨l,r,hr⟩ := hall n f hf hsurj
    refine ⟨v ∘ entry l n r, ?_, ?_⟩
    · intro h
      exact hv.1.ne_zero (entry l n r ⟨0,hn⟩) (congrFun h ⟨0,hn⟩)
    · intro i
      rw [← hr]
      exact value l n r i
  · intro l e he a ha
    rcases ha with ha | ha
    · exact he _ (Or.inl (maps l a ha))
    · exact nextFix l e he a ha

end Stages

theorem field_exists :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : IsAlgClosed K) (d s : K ≃+* K),
      (∀ x, d x = x ^ 2) ∧ Forward s ∧ Nonempty (Family d.symm s) := by
  obtain ⟨K, k, hc, ac, alg, v, hv⟩ := supply
  obtain ⟨s, hs, ⟨L⟩⟩ := make_layers hv
  exact ⟨K, k, hc, ac, frobeniusEquiv K 2, s, frobeniusEquiv_def K 2, hs,
    family_of_layers L (frobeniusEquiv_def K 2)⟩

structure Ore (A R : Type) [Ring A] [Ring R] (u : A ≃+* A) where
  C : A →+* R
  X : R
  coeff : ℕ → R →+ A
  commute : ∀ a, X * C a = C (u a) * X
  mono : ∀ n m a, coeff n (C a * X ^ m) = if n = m then a else 0
  bounded : ∀ r, ∃ n, ∀ i ≥ n, coeff i r = 0
  ext : ∀ {r r'}, (∀ i, coeff i r = coeff i r') → r = r'

section SkewTools
variable {τ : A ≃+* A}

def Ore.below (O : Ore A R τ) (r : R) (n : ℕ) := ∀ i ≥ n, O.coeff i r = 0

theorem Ore.below_zero (O : Ore A R τ) {r : R} (h : O.below r 0) : r = 0 := by
  apply O.ext
  intro i
  rw [h i (Nat.zero_le i), map_zero]

theorem Ore.split_top (O : Ore A R τ) {r : R} {n : ℕ} (h : O.below r (n+1)) :
    ∃ q a, O.below q n ∧ r = q + O.C a * O.X ^ n := by
  refine ⟨r - O.C (O.coeff n r) * O.X ^ n, O.coeff n r, ?_, (sub_add_cancel _ _).symm⟩
  intro i hi
  rw [map_sub, O.mono]
  split_ifs with e
  · subst i
    exact sub_self _
  · rw [h i (by omega), sub_zero]

theorem Ore.induct (O : Ore A R τ) {p : R → Prop} (hz : p 0)
    (hadd : ∀ q a n, p q → p (q + O.C a * O.X ^ n)) (r : R) : p r := by
  obtain ⟨n,hn⟩ := O.bounded r
  change O.below r n at hn
  induction n generalizing r with
  | zero => rwa [O.below_zero hn]
  | succ n ih =>
    obtain ⟨q,a,hq,rfl⟩ := O.split_top hn
    exact hadd _ _ _ (ih _ hq)

theorem Ore.normal (O : Ore A R τ) (r : R) : ∃ b, O.X * r = b * O.X := by
  induction r using O.induct with
  | hz => exact ⟨0, by rw [mul_zero, zero_mul]⟩
  | hadd q a n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b + O.C (τ a) * O.X ^ n, ?_⟩
    rw [mul_add, add_mul, hb, ← mul_assoc, O.commute, mul_assoc, mul_assoc,
      ← pow_succ', ← pow_succ]

theorem Ore.move_right (O : Ore A R τ) (a : A) :
    O.C a * O.X = O.X * O.C (τ.symm a) := by
  rw [O.commute, RingEquiv.apply_symm_apply]

theorem Ore.move_power (O : Ore A R τ) (n : ℕ) (a : A) :
    ∃ b, O.C a * O.X ^ n = O.X ^ n * O.C b := by
  induction n generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (τ.symm a)
    exact ⟨b, by rw [pow_succ', ← mul_assoc, O.move_right, mul_assoc, hb, mul_assoc]⟩

end SkewTools

structure Plane (K A R : Type) [Field K] [Ring A] [Ring R] (d u : K ≃+* K) where
  axis : Ore K A d
  lift : A ≃+* A
  scalar : ∀ k, lift (axis.C k) = axis.C (u k)
  fixed : lift axis.X = axis.X
  outer : Ore A R lift

variable {d u s : K ≃+* K}

section Leading
variable {τ : A ≃+* A}

theorem Ore.coeff_left (O : Ore A R τ) (a : A) (i : ℕ) (r : R) :
    O.coeff i (O.C a * r) = a * O.coeff i r := by
  induction r using O.induct with
  | hz => simp
  | hadd q b n ih =>
    rw [mul_add, ← mul_assoc, ← map_mul, map_add, ih, O.mono, map_add, O.mono, mul_add]
    split_ifs <;> simp

theorem Ore.coeff_shift (O : Ore A R τ) (i : ℕ) (r : R) :
    O.coeff (i+1) (O.X * r) = τ (O.coeff i r) := by
  induction r using O.induct with
  | hz => simp
  | hadd q b n ih =>
    rw [mul_add, ← mul_assoc, O.commute, mul_assoc, ← pow_succ', map_add, ih, O.mono,
      map_add, O.mono, map_add]
    by_cases h : i = n
    · subst i
      simp
    · rw [if_neg (show i+1 ≠ n+1 by omega), if_neg h, map_zero]

def twists (τ : A ≃+* A) : ℕ → A ≃+* A
  | 0 => RingEquiv.refl A
  | n+1 => (twists τ n).trans τ

def Ore.initial (O : Ore A R τ) (I : Submodule R R) (n : ℕ) : Submodule A A where
  carrier := {a | ∃ r ∈ I, O.below r (n+1) ∧ O.coeff n r = twists τ n a}
  zero_mem' := ⟨0, I.zero_mem, fun i _ => map_zero _, by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro a b ⟨r,hr,h₁,h₂⟩ ⟨t,ht,h₃,h₄⟩
    refine ⟨r+t, I.add_mem hr ht, ?_, by rw [map_add, h₂, h₄, map_add]⟩
    intro i hi
    rw [map_add, h₁ i hi, h₃ i hi, add_zero]
  smul_mem' := by
    rintro a b ⟨r,hr,h₁,h₂⟩
    refine ⟨O.C (twists τ n a) * r, I.smul_mem (O.C (twists τ n a)) hr, ?_, ?_⟩
    · intro i hi
      rw [O.coeff_left, h₁ i hi, mul_zero]
    · change _ = twists τ n (a * b)
      rw [O.coeff_left, h₂, map_mul]

theorem Ore.initial_mono (O : Ore A R τ) {I J : Submodule R R} (h : I ≤ J)
    {m n : ℕ} (hm : m ≤ n) : O.initial I m ≤ O.initial J n := by
  have hd : Monotone (O.initial J) := by
    apply monotone_nat_of_le_succ
    rintro k a ⟨r,hr,h₁,h₂⟩
    refine ⟨O.X * r, J.smul_mem O.X hr, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        rw [O.coeff_shift, h₁ i (by omega), map_zero]
    · rw [O.coeff_shift, h₂]; rfl
  apply le_trans _ (hd hm)
  rintro a ⟨r,hr,h₁,h₂⟩
  exact ⟨r,h hr,h₁,h₂⟩

theorem Ore.initial_reflect (O : Ore A R τ) {I J : Submodule R R}
    (h : I ≤ J) (he : ∀ n, O.initial J n ≤ O.initial I n) : J ≤ I := by
  intro r hr
  obtain ⟨n,hn⟩ := O.bounded r
  change O.below r n at hn
  induction n generalizing r with
  | zero =>
    rw [O.below_zero hn]
    exact I.zero_mem
  | succ n ih =>
    let a := (twists τ n).symm (O.coeff n r)
    have ha : a ∈ O.initial J n :=
      ⟨r,hr,hn,(RingEquiv.apply_symm_apply _ _).symm⟩
    obtain ⟨q,hq,hq',hq''⟩ := he n ha
    have heq : O.coeff n q = O.coeff n r := hq''.trans (RingEquiv.apply_symm_apply _ _)
    have hlow : O.below (r-q) n := by
      intro i hi
      rw [map_sub]
      by_cases e : i = n
      · rw [e, heq, sub_self]
      · rw [hn i (by omega), hq' i (by omega), sub_self]
    have hh := ih (r := r-q) (J.sub_mem hr (h hq)) hlow
    exact (sub_add_cancel r q) ▸ I.add_mem hh hq

theorem uniform_chain [IsNoetherianRing A] (g : ℕ → ℕ → Submodule A A)
    (hg : ∀ {i j m n}, i ≤ j → m ≤ n → g i m ≤ g j n) :
    ∃ k, ∀ a ≥ k, ∀ b, g a b ≤ g k b := by
  have acc := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian A A)
  obtain ⟨n,hn⟩ := acc ⟨fun i => g i i, fun _ _ h => hg h h⟩
  change ∀ j, n ≤ j → g n n = g j j at hn
  have col : ∀ b, ∃ k, ∀ a, k ≤ a → g k b = g a b := fun b =>
    acc ⟨fun i => g i b, fun _ _ h => hg h le_rfl⟩
  choose k hk using col
  let N := max n ((Finset.range n).sup k)
  refine ⟨N, ?_⟩
  intro a ha b
  by_cases hb : n ≤ b
  · have hN : n ≤ N := le_max_left _ _
    exact (hg (le_max_left a b) (le_max_right a b)).trans
      ((hn (max a b) (by omega)).symm.le.trans (hg hN hb))
  · have hN : k b ≤ N :=
      (Finset.le_sup (f := k) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    exact (hk b a (hN.trans ha)).symm.le.trans (hk b N hN).le

theorem ore_noeth [IsNoetherianRing A] {v : A ≃+* A} (O : Ore A R v) :
    IsNoetherianRing R := by
  apply isNoetherianRing_iff.mpr
  apply monotone_stabilizes_iff_noetherian.mp
  intro f
  obtain ⟨k,hk⟩ := uniform_chain (fun i => O.initial (f i))
    (fun hi hn => O.initial_mono (f.monotone hi) hn)
  exact ⟨k, fun m hm => le_antisymm (f.monotone hm)
    (O.initial_reflect (f.monotone hm) (hk m hm))⟩

end Leading

section Construction
variable {τ : A ≃+* A} {B : Type} [Ring B]

theorem spin_apply (τ : A ≃+* A) (n : ℕ) (a : A) :
    twists τ n a = τ^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ← ih]; rfl

abbrev twistAction (τ : A ≃+* A) : MulSemiringAction (Multiplicative ℕ) A where
  smul n a := twists τ n.toAdd a
  one_smul _ := rfl
  mul_smul m n a := by
    change twists τ (m.toAdd + n.toAdd) a = twists τ m.toAdd (twists τ n.toAdd a)
    rw [spin_apply, iterate_add_apply, spin_apply, spin_apply]
  smul_zero n := map_zero (twists τ n.toAdd)
  smul_add n := map_add (twists τ n.toAdd)
  smul_one n := map_one (twists τ n.toAdd)
  smul_mul n := map_mul (twists τ n.toAdd)

open SkewPolynomial in
theorem ore_exists (τ : A ≃+* A) :
    ∃ (T : Type) (_ : Ring T), Nonempty (Ore A T τ) := by
  let := twistAction τ
  refine ⟨SkewPolynomial A, inferInstance, ⟨⟨CRingHom, X,
    fun i => {
      toFun := fun p => coeff p i
      map_zero' := coeff_zero i
      map_add' := fun p q => coeff_add p q i },
    ?_, ?_, ?_, ?_⟩⟩⟩
  · intro a
    change X * monomial 0 a = C (τ a) * X
    rw [X_mul_monomial, C_mul_X_eq_monomial]; rfl
  · intro i j a
    change coeff (C a * X ^ j) i = _
    rw [C_mul_X_pow_eq_monomial, coeff_monomial]
    by_cases h : i = j
    · subst j
      rfl
    · rw [if_neg (show j ≠ i by omega), if_neg h]
  · intro p
    refine ⟨(support p).sup id + 1, ?_⟩
    intro i hi
    apply notMem_support_iff.mp
    intro h
    have hle : i ≤ (support p).sup id := Finset.le_sup (f := id) h
    exact (Nat.not_lt_of_ge hle) hi
  · exact fun {_ _} h => SkewPolynomial.ext h

theorem Ore.push (O : Ore A R τ) (n : ℕ) (b : A) :
    O.X ^ n * O.C b = O.C (twists τ n b) * O.X ^ n := by
  induction n with
  | zero => rw [pow_zero, one_mul, mul_one]; rfl
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, O.commute, mul_assoc]; rfl

theorem Ore.lift_exists (O : Ore A R τ) (f : A →+* B) (x : B)
    (hf : ∀ a, x * f a = f (τ a) * x) :
    ∃ g : R →+* B, (∀ a, g (O.C a) = f a) ∧ g O.X = x := by
  let S (r : R) (n : ℕ) := ∑ i ∈ Finset.range n, f (O.coeff i r) * x ^ i
  have sa (r t : R) (n : ℕ) : S (r+t) n = S r n + S t n := by
    simp only [S, map_add, add_mul, Finset.sum_add_distrib]
  have sm (a : A) (m n : ℕ) (h : m < n) : S (O.C a * O.X ^ m) n = f a * x ^ m := by
    unfold S
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr h), O.mono, if_pos rfl]
    intro i _ hi
    rw [O.mono, if_neg hi, map_zero, zero_mul]
  have stable (r : R) : ∃ b : B, ∃ k, ∀ n ≥ k, S r n = b := by
    induction r using O.induct with
    | hz => exact ⟨0,0,fun _ _ => by simp [S]⟩
    | hadd q a m ih =>
      obtain ⟨b,k,hk⟩ := ih
      exact ⟨b + f a * x ^ m, k+m+1, fun n hn => by
        rw [sa, hk n (by omega), sm a m n (by omega)]⟩
  choose g k hk using stable
  have ga (r t : R) : g (r+t) = g r + g t := by
    let n := k (r+t) + k r + k t
    rw [← hk (r+t) n (by omega), sa, hk r n (by omega), hk t n (by omega)]
  have gm (a : A) (m : ℕ) : g (O.C a * O.X ^ m) = f a * x ^ m := by
    let n := k (O.C a * O.X ^ m) + m + 1
    rw [← hk (O.C a * O.X ^ m) n (by omega), sm a m n (by omega)]
  have gz : g 0 = 0 := by simpa using gm 0 0
  have gc (a : A) : g (O.C a) = f a := by simpa using gm a 0
  have gx : g O.X = x := by simpa using gm 1 1
  have gp (m : ℕ) (a : A) : x ^ m * f a = f (twists τ m a) * x ^ m := by
    induction m with
    | zero => rw [pow_zero, one_mul, mul_one]; rfl
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hf, mul_assoc]; rfl
  have prod (r t : R) : g (r * t) = g r * g t := by
    induction r using O.induct with
    | hz => rw [zero_mul, gz, zero_mul]
    | hadd q a m ih =>
      rw [add_mul, ga, ih, ga, add_mul]
      congr 1
      clear ih
      induction t using O.induct with
      | hz => rw [mul_zero, gz, mul_zero]
      | hadd p b n hp =>
        rw [mul_add, ga, hp, ga, mul_add]
        congr 1
        rw [gm, gm, mul_assoc (O.C a), ← mul_assoc (O.X ^ m), O.push,
          mul_assoc (O.C (twists τ m b)), ← pow_add, ← mul_assoc, ← map_mul, gm,
          map_mul, pow_add, mul_assoc (f a) (x ^ m), ← mul_assoc (x ^ m), gp,
          mul_assoc, mul_assoc]
  exact ⟨{ toFun := g, map_zero' := gz, map_one' := by simpa using gc 1,
           map_add' := ga, map_mul' := prod }, gc, gx⟩

theorem Ore.extend_auto (O : Ore A R τ) (v : A ≃+* A)
    (hc : ∀ a, τ (v a) = v (τ a)) :
    ∃ w : R ≃+* R, (∀ a, w (O.C a) = O.C (v a)) ∧ w O.X = O.X := by
  have make (u : A ≃+* A) (h : ∀ a, τ (u a) = u (τ a)) :
      ∃ g : R →+* R, (∀ a, g (O.C a) = O.C (u a)) ∧ g O.X = O.X := by
    apply O.lift_exists (O.C.comp u.toRingHom) O.X
    intro a
    change O.X * O.C (u a) = O.C (u (τ a)) * O.X
    rw [O.commute, h]
  obtain ⟨f,fc,fx⟩ := make v hc
  obtain ⟨g,gc,gx⟩ := make v.symm (by
    intro a
    apply v.injective
    rw [← hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply])
  have gf : LeftInverse g f := by
    intro r
    induction r using O.induct with
    | hz => simp
    | hadd q a n ih =>
      rw [map_add, map_add, ih, map_mul, map_mul, fc, gc, RingEquiv.symm_apply_apply,
        map_pow, fx, map_pow, gx]
  have fg : RightInverse g f := by
    intro r
    induction r using O.induct with
    | hz => simp
    | hadd q a n ih =>
      rw [map_add, map_add, ih, map_mul, map_mul, gc, fc, RingEquiv.apply_symm_apply,
        map_pow, gx, map_pow, fx]
  exact ⟨{ toFun := f, invFun := g, left_inv := gf, right_inv := fg,
           map_add' := map_add f, map_mul' := map_mul f }, fc, fx⟩

open MulOpposite in
def Ore.reverseOre (O : Ore A R τ) (e : B ≃+* Aᵐᵒᵖ) (w : B ≃+* B)
    (hw : ∀ b, unop (e (w b)) = τ.symm (unop (e b))) :
    Ore B Rᵐᵒᵖ w where
  C := (RingHom.op O.C).comp e.toRingHom
  X := op O.X
  coeff i := {
    toFun := fun r => e.symm (op ((twists τ i).symm (O.coeff i (unop r))))
    map_zero' := by simp
    map_add' := by intros; simp }
  commute b := by
    apply unop_injective
    change O.C (unop (e b)) * O.X = O.X * O.C (unop (e (w b)))
    rw [hw, O.move_right]
  mono i j b := by
    change e.symm (op ((twists τ i).symm (O.coeff i (O.X ^ j * O.C (unop (e b)))))) = _
    rw [O.push, O.mono]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  bounded r := by
    obtain ⟨n,hn⟩ := O.bounded (unop r)
    refine ⟨n, fun i hi => ?_⟩
    change e.symm (op ((twists τ i).symm (O.coeff i (unop r)))) = 0
    rw [hn i hi]
    simp
  ext := by
    intro r r' h
    apply unop_injective
    apply O.ext
    intro i
    exact (twists τ i).symm.injective (op_injective (e.symm.injective (h i)))

def Plane.reversePlane (P : Plane K A R d u) :
    Plane K Aᵐᵒᵖ Rᵐᵒᵖ d.symm u.symm where
  axis := P.axis.reverseOre (RingEquiv.toOpposite K) d.symm (fun _ => rfl)
  lift := RingEquiv.op P.lift.symm
  scalar k := by
    change MulOpposite.op (P.lift.symm (P.axis.C k)) = MulOpposite.op (P.axis.C (u.symm k))
    apply congrArg MulOpposite.op
    apply P.lift.injective
    rw [RingEquiv.apply_symm_apply, P.scalar, RingEquiv.apply_symm_apply]
  fixed := by
    change MulOpposite.op (P.lift.symm P.axis.X) = MulOpposite.op P.axis.X
    apply congrArg MulOpposite.op
    apply P.lift.injective
    rw [RingEquiv.apply_symm_apply, P.fixed]
  outer := P.outer.reverseOre (RingEquiv.refl _) (RingEquiv.op P.lift.symm) (fun _ => rfl)

theorem plane_exists (d u : K ≃+* K) (hc : ∀ x, d (u x) = u (d x)) :
    ∃ (A R : Type) (_ : Ring A) (_ : Ring R),
      Nonempty (Plane K A R d u) ∧ Nonempty (Plane K Aᵐᵒᵖ Rᵐᵒᵖ d.symm u.symm) := by
  obtain ⟨A,a,⟨O⟩⟩ := ore_exists d
  obtain ⟨v,hv,hx⟩ := O.extend_auto u hc
  obtain ⟨R,r,⟨T⟩⟩ := ore_exists v
  let P : Plane K A R d u := ⟨O,v,hv,hx,T⟩
  exact ⟨A,R,a,r,⟨P⟩,⟨P.reversePlane⟩⟩

end Construction

def Plane.F (P : Plane K A R d u) : R := P.outer.C P.axis.X

def Plane.poly (P : Plane K A R d u) (c : K) : A :=
  P.axis.C c * (P.axis.X ^ 2 - P.axis.X)

def Plane.rel (P : Plane K A R d u) (c : K) : R :=
  P.outer.X * P.outer.C (P.poly c)

abbrev Code := Bool × List Bool

def Plane.hasCode (P : Plane K A R d u) (I : MaxIdeal R) (k : Code) : Prop :=
  ∃ v : R ⧸ I.1, v ≠ 0 ∧ P.F • v = (if k.1 then v else 0) ∧
    ∀ a : ℕ → K, ∀ n : ℕ,
      ((∑ j ∈ Finset.range n, P.outer.C (P.axis.C (a j)) * P.outer.X ^ j) • v = 0 ↔
        ∃ b : R, (∑ j ∈ Finset.range n, P.outer.C (P.axis.C (a j)) * P.outer.X ^ j) =
          b * (P.outer.X ^ k.2.length +
            ∑ j ∈ Finset.range k.2.length,
              if k.2[j]?.getD false then P.outer.X ^ j else 0))

def Plane.realized (P : Plane K A R d u) (I : MaxIdeal R) (c : K) : Prop :=
  ∃ v : R ⧸ I.1, v ≠ 0 ∧ P.rel c • v = v

section SkewTools
variable {τ : A ≃+* A}

theorem cyclic {I : MaxIdeal R} {x : R ⧸ I.1} (hx : x ≠ 0) (y : R ⧸ I.1) :
    ∃ r : R, r • x = y := by
  have h : IsSimpleModule R (R ⧸ I.1) := isSimpleModule_iff_isCoatom.mpr I.2
  exact (isSimpleModule_iff_toSpanSingleton_surjective.mp h).2 x hx y

theorem Ore.var_inj (O : Ore A R τ) {I : MaxIdeal R}
    {w : R ⧸ I.1} (hw : w ≠ 0) {a : A} (h : (O.X * O.C a) • w = w) :
    Injective (fun z : R ⧸ I.1 => O.X • z) := by
  intro x y hxy
  change O.X • x = O.X • y at hxy
  by_contra hne
  obtain ⟨r,hr⟩ := cyclic (I := I) (sub_ne_zero.mpr hne) w
  obtain ⟨b,hb⟩ := O.normal (O.C a * r)
  apply hw
  calc
    w = (O.X * O.C a) • w := h.symm
    _ = ((O.X * O.C a) * r) • (x-y) := by rw [mul_smul _ r, hr]
    _ = 0 := by rw [mul_assoc, hb, mul_smul, smul_sub, hxy, sub_self, smul_zero]

theorem Ore.represent (O : Ore A R τ) {I : MaxIdeal R}
    {w : R ⧸ I.1} {p : A} (h : (O.X * O.C p) • w = w)
    {r : R} {n : ℕ} (hr : O.below r n) :
    ∃ a, r • w = O.X ^ n • O.C a • w := by
  induction n generalizing r with
  | zero => exact ⟨0, by rw [O.below_zero hr]; simp⟩
  | succ n ih =>
    obtain ⟨q,a,hq,rfl⟩ := O.split_top hr
    obtain ⟨b,hb⟩ := ih hq
    obtain ⟨c,hc⟩ := O.move_power n a
    refine ⟨τ.symm (b+c) * p, ?_⟩
    have step : O.C (b+c) • w = O.X • O.C (τ.symm (b+c) * p) • w := by
      rw [map_mul, ← mul_smul, ← mul_assoc, ← O.move_right, mul_assoc, mul_smul, h]
    rw [add_smul, hb, hc, mul_smul, ← smul_add, ← add_smul, ← map_add, step, pow_succ, mul_smul]

end SkewTools

theorem Plane.rel_move (P : Plane K A R d s) (c : K) :
    P.rel c * P.outer.X = P.outer.X * P.rel (s.symm c) := by
  have hp : P.lift.symm (P.poly c) = P.poly (s.symm c) := by
    apply P.lift.injective
    unfold Plane.poly
    rw [RingEquiv.apply_symm_apply, map_mul, P.scalar, RingEquiv.apply_symm_apply,
      map_sub, map_pow, P.fixed]
  unfold Plane.rel
  rw [mul_assoc, P.outer.move_right, hp]

theorem shift_relation (L : Family d s) (P : Plane K A R d s) {I : MaxIdeal R}
    (hi : Injective (fun z : R ⧸ I.1 => P.outer.X • z))
    {i : ℝ} {c : K} (hc : c ∈ L.sets i)
    (x : R ⧸ I.1) (n : ℕ)
    (h : P.rel c • P.outer.X ^ n • x = P.outer.X ^ n • x) :
    ∃ b ∈ L.sets i, P.rel b • x = x := by
  induction n generalizing c with
  | zero => exact ⟨c,hc,by simpa using h⟩
  | succ n ih =>
    apply ih (L.shift hc)
    apply hi
    rw [pow_succ', mul_smul, ← mul_smul (P.rel c), P.rel_move, mul_smul] at h
    exact h

theorem intertwine (L : Family d s) (P : Plane K A R d s)
    {i : ℝ} {c e : K} (hc : c ∈ L.sets i)
    {I : MaxIdeal R} {v w : R ⧸ I.1} (hv : v ≠ 0) (hw : w ≠ 0)
    (he : P.rel c • v = v) (hf : P.rel e • w = w)
    (ha : ∀ a, P.outer.C a • w = 0 → a = 0) :
    ∃ c' ∈ L.sets i, ∃ a : A, a ≠ 0 ∧ P.lift.symm a * P.poly e = P.poly c' * a := by
  have hi := P.outer.var_inj (I := I) (a := P.poly e) hw hf
  obtain ⟨r,hr⟩ := cyclic (I := I) hw v
  obtain ⟨n,hn⟩ := P.outer.bounded r
  obtain ⟨a,h⟩ := P.outer.represent (I := I) (p := P.poly e) hf (r := r) (n := n) hn
  have heq := hr.symm.trans h
  rw [heq] at he
  obtain ⟨b,hb,he'⟩ := shift_relation L P (I := I) hi hc _ _ he
  refine ⟨b,hb,a,?_,?_⟩
  · intro h0
    apply hv
    simpa [h0] using heq
  · apply sub_eq_zero.mp
    apply ha
    rw [map_sub, sub_smul]
    apply sub_eq_zero.mpr
    apply hi
    change P.outer.X • P.outer.C (P.lift.symm a * P.poly e) • w =
      P.outer.X • P.outer.C (P.poly b * a) • w
    rw [map_mul, ← mul_smul, ← mul_assoc, ← P.outer.move_right, mul_assoc, mul_smul,
      show (P.outer.X * P.outer.C (P.poly e)) • w = w from hf, map_mul, mul_smul]
    exact he'.symm.trans (mul_smul _ _ _)

section Degree
variable {τ : A ≃+* A}

def Ore.topAt (O : Ore A R τ) (r : R) (n : ℕ) : Prop :=
  O.below r (n+1) ∧ O.coeff n r ≠ 0

theorem Ore.top_exists (O : Ore A R τ) {r : R} (hr : r ≠ 0) :
    ∃ n, O.topAt r n := by
  obtain ⟨k,hk⟩ := O.bounded r
  change O.below r k at hk
  induction k with
  | zero => exact (hr (O.below_zero hk)).elim
  | succ k ih =>
    by_cases h : O.coeff k r = 0
    · apply ih
      intro i hi
      by_cases e : i = k
      · rwa [e]
      · exact hk i (by omega)
    · exact ⟨k,hk,h⟩

theorem Ore.top_ne (O : Ore A R τ) {r : R} {n : ℕ} (h : O.topAt r n) : r ≠ 0 := by
  intro e
  apply h.2
  rw [e, map_zero]

theorem Ore.top_mono (O : Ore A R τ) (n : ℕ) {a : A} (ha : a ≠ 0) :
    O.topAt (O.C a * O.X ^ n) n := by
  constructor
  · intro i hi
    rw [O.mono, if_neg (show i ≠ n by omega)]
  · rwa [O.mono, if_pos rfl]

theorem Ore.c_coeff (O : Ore A R τ) (i : ℕ) (a : A) :
    O.coeff i (O.C a) = if i = 0 then a else 0 := by
  simpa only [pow_zero, mul_one] using O.mono i 0 a

theorem Ore.unit_coeff (O : Ore A R τ) (i : ℕ) :
    O.coeff i 1 = if i = 0 then 1 else 0 := by
  simpa only [map_one] using O.c_coeff i 1

theorem Ore.nontriv (O : Ore A R τ) [Nontrivial A] : Nontrivial R := by
  refine ⟨⟨1,0,fun h => one_ne_zero (α := A) ?_⟩⟩
  simpa [O.unit_coeff] using congrArg (O.coeff 0) h

theorem Ore.right_term (O : Ore A R τ) (r : R) (i n : ℕ) (a : A) :
    O.coeff (i+n) (r * (O.C a * O.X ^ n)) = O.coeff i r * twists τ i a := by
  induction r using O.induct with
  | hz => simp
  | hadd q b j ih =>
    rw [add_mul, map_add, ih, map_add, add_mul, mul_assoc (O.C b),
      ← mul_assoc (O.X ^ j), O.push, mul_assoc (O.C (twists τ j a)),
      ← pow_add, ← mul_assoc, ← map_mul, O.mono, O.mono]
    by_cases h : i = j
    · subst j
      simp
    · rw [if_neg (show i+n ≠ j+n by omega), if_neg h, zero_mul]

theorem Ore.mul_bound (O : Ore A R τ) {r t : R} {m n : ℕ}
    (hr : O.below r (m+1)) (ht : O.below t n) : O.below (r*t) (m+n) := by
  induction n generalizing t with
  | zero =>
    rw [O.below_zero ht, mul_zero]
    exact fun i _ => map_zero _
  | succ n ih =>
    obtain ⟨q,a,hq,rfl⟩ := O.split_top ht
    intro i hi
    rw [mul_add, map_add, ih hq i (by omega), zero_add]
    obtain ⟨j,hj⟩ : ∃ j, i = j+n := ⟨i-n, by omega⟩
    rw [hj, O.right_term, hr j (by omega), zero_mul]

theorem Ore.mul_coeff_top (O : Ore A R τ) {r t : R} {m n : ℕ}
    (hr : O.below r (m+1)) (ht : O.below t (n+1)) :
    O.coeff (m+n) (r*t) = O.coeff m r * twists τ m (O.coeff n t) := by
  obtain ⟨q,a,hq,rfl⟩ := O.split_top ht
  rw [mul_add, map_add, O.mul_bound hr hq _ le_rfl, zero_add, O.right_term, map_add,
    hq _ le_rfl, zero_add, O.mono, if_pos rfl]

theorem Ore.mul_top [NoZeroDivisors A] (O : Ore A R τ) {r t : R} {m n : ℕ}
    (hr : O.topAt r m) (ht : O.topAt t n) : O.topAt (r*t) (m+n) := by
  refine ⟨O.mul_bound (m := m) (n := n+1) hr.1 ht.1, ?_⟩
  rw [O.mul_coeff_top hr.1 ht.1]
  apply mul_ne_zero hr.2
  intro hz
  exact ht.2 ((twists τ m).injective (hz.trans (map_zero _).symm))

theorem Ore.no_zero [NoZeroDivisors A] (O : Ore A R τ) : NoZeroDivisors R := by
  constructor
  intro r t e
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  by_contra ht
  obtain ⟨m,hm⟩ := O.top_exists hr
  obtain ⟨n,hn⟩ := O.top_exists ht
  exact O.top_ne (O.mul_top hm hn) e

theorem Ore.not_invertible [Nontrivial A] [NoZeroDivisors A] (O : Ore A R τ)
    {b : A} (hb : b ≠ 0) (r : R) : r * (O.X * O.C b - 1) ≠ 1 := by
  intro h
  let := O.nontriv
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  obtain ⟨m,hm⟩ := O.top_exists hr
  have ht : O.topAt (O.X * O.C b) 1 := by
    rw [O.commute, ← pow_one O.X]
    exact O.top_mono _ (fun hz => hb (τ.injective (hz.trans (map_zero _).symm)))
  have hn := (O.mul_top hm ht).2
  apply hn
  rw [mul_sub, mul_one] at h
  rw [sub_eq_iff_eq_add.mp h, map_add, O.unit_coeff, if_neg (show m+1 ≠ 0 by omega), hm.1 _ le_rfl, zero_add]

end Degree

theorem Plane.poly_top (P : Plane K A R d u) {c : K} (hc : c ≠ 0) :
    P.axis.topAt (P.poly c) 2 := by
  have h : P.poly c = P.axis.C c * P.axis.X ^ 2 - P.axis.C c * P.axis.X ^ 1 := by
    rw [Plane.poly, mul_sub, pow_one]
  rw [h]
  constructor
  · intro i hi
    rw [map_sub, P.axis.mono, P.axis.mono, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 1 by omega), sub_zero]
  · rw [map_sub, P.axis.mono, P.axis.mono, if_pos rfl,
      if_neg (show (2 : ℕ) ≠ 1 by omega), sub_zero]
    exact hc

theorem realize (P : Plane K A R d u) {c : K} (hc : c ≠ 0) :
    ∃ I, P.realized I c := by
  let := P.axis.nontriv
  let := P.axis.no_zero
  let J : Ideal R := Ideal.span {P.rel c - 1}
  have hj : J ≠ ⊤ := by
    intro hj
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one J).mp hj)
    exact P.outer.not_invertible (P.axis.top_ne (P.poly_top hc)) r hr
  obtain ⟨M,hm,hle⟩ := Ideal.exists_le_maximal J hj
  refine ⟨⟨M,hm.out⟩, Submodule.Quotient.mk (p := M) 1, ?_, ?_⟩
  · intro h0
    exact hm.ne_top ((Ideal.eq_top_iff_one M).mpr ((Submodule.Quotient.mk_eq_zero M).mp h0))
  · change (Submodule.Quotient.mk (P.rel c * 1) : R ⧸ M) = Submodule.Quotient.mk 1
    rw [mul_one, Submodule.Quotient.eq]
    exact hle (Ideal.mem_span_singleton_self _)

theorem Ore.action_exists (O : Ore K A d) :
    ∃ E : A →+* AddMonoid.End K, (∀ a x, E (O.C a) x = a * x) ∧
      ∀ x, E O.X x = d x := by
  let f := Module.toAddMonoidEnd K K
  let t : AddMonoid.End K := d.toRingHom.toAddMonoidHom
  have h (a : K) : t * f a = f (d a) * t := by
    apply AddMonoidHom.ext
    intro x
    exact map_mul d a x
  obtain ⟨E,hc,hx⟩ := O.lift_exists f t h
  exact ⟨E, fun a x => by rw [hc]; rfl, fun x => by rw [hx]; rfl⟩

def Ore.act (O : Ore K A d) := O.action_exists.choose

theorem Ore.act_c (O : Ore K A d) (a x : K) : O.act (O.C a) x = a * x :=
  O.action_exists.choose_spec.1 a x

theorem Ore.act_x (O : Ore K A d) (x : K) : O.act O.X x = d x :=
  O.action_exists.choose_spec.2 x

theorem Ore.act_add (O : Ore K A d) (a b : A) (x : K) :
    O.act (a+b) x = O.act a x + O.act b x := by
  rw [map_add]; rfl

theorem Ore.act_sub (O : Ore K A d) (a b : A) (x : K) :
    O.act (a-b) x = O.act a x - O.act b x := by
  rw [map_sub]; rfl

theorem Ore.act_mul (O : Ore K A d) (a b : A) (x : K) :
    O.act (a*b) x = O.act a (O.act b x) := by
  rw [map_mul]; rfl

theorem Ore.act_one (O : Ore K A d) (x : K) : O.act 1 x = x := by
  rw [map_one]; rfl

theorem Ore.act_pow (O : Ore K A d) (n : ℕ) (x : K) :
    O.act (O.X ^ n) x = twists d n x := by
  induction n with
  | zero => rw [pow_zero, O.act_one]; rfl
  | succ n ih =>
    rw [pow_succ', O.act_mul, O.act_x, ih]; rfl

theorem twists_cancel (d : K ≃+* K) (n : ℕ) (x : K) :
    twists d n (twists d.symm n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change twists d (n+1) (d.symm (twists d.symm n x)) = x
    rw [spin_apply, iterate_succ_apply, RingEquiv.apply_symm_apply, ← spin_apply, ih]

theorem Ore.act_term (O : Ore K A d.symm) (c x : K) (n : ℕ) :
    twists d n (O.act (O.C c * O.X ^ n) x) = twists d n c * x := by
  rw [O.act_mul, O.act_c, O.act_pow, map_mul, twists_cancel]

open Polynomial in
theorem Ore.kernel_poly (hd : ∀ x, d x = x ^ 2) (O : Ore K A d.symm)
    {a : A} {n : ℕ} (ha : O.below a (n+1)) :
    ∃ p : Polynomial K, (∀ x, twists d n (O.act a x) = x * p.eval x) ∧
      p.eval 0 = twists d n (O.coeff n a) ∧
      (∀ c, p = Polynomial.C c → a = O.C (O.coeff n a) * O.X ^ n) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨q,b,hq,rfl⟩ := O.split_top ha
    rw [O.below_zero hq, zero_add, O.mono, if_pos rfl]
    refine ⟨Polynomial.C b, fun x => ?_, by rw [eval_C]; rfl, fun _ _ => rfl⟩
    rw [O.act_term, eval_C, mul_comm]; rfl
  | succ n ih =>
    obtain ⟨q,b,hq,rfl⟩ := O.split_top ha
    obtain ⟨p,hp,h0,hc⟩ := ih hq
    rw [map_add (O.coeff (n+1)), hq _ le_rfl, zero_add, O.mono, if_pos rfl]
    let v := twists d (n+1) b
    refine ⟨Polynomial.X * p ^ 2 + Polynomial.C v, fun x => ?_, by simp [v], ?_⟩
    · have eqn : twists d (n+1) (O.act q x) = (x * p.eval x) ^ 2 := by
        change d (twists d n (O.act q x)) = _
        rw [hd, hp]
      rw [O.act_add, map_add, O.act_term, eqn, eval_add, eval_mul, eval_X, eval_pow, eval_C]
      dsimp [v]
      ring
    · intro c h
      have hvc : v = c := by
        simpa using congrArg (Polynomial.eval 0) h
      rw [← hvc] at h
      have hx : Polynomial.X * p ^ 2 = 0 := add_right_cancel (h.trans (zero_add _).symm)
      have hzero : p = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left X_ne_zero)
      have hn : O.coeff n q = 0 := by
        apply (twists d n).injective
        rw [← h0, hzero, eval_zero, map_zero]
      rw [hc 0 (by rw [hzero, map_zero]), hn, map_zero, zero_mul, zero_add]

open Polynomial in
theorem Ore.kernel_dichotomy [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (O : Ore K A d.symm) {a : A} {n : ℕ} (ha : O.topAt a n) :
    {x | O.act a x = 0}.Finite ∧
      (a = O.C (O.coeff n a) * O.X ^ n ∨ ∃ x, x ≠ 0 ∧ O.act a x = 0) := by
  obtain ⟨p,hp,h0,hc⟩ := O.kernel_poly hd ha.1
  have hn : p.eval 0 ≠ 0 := by
    intro hz
    apply ha.2
    apply (twists d n).injective
    rw [← h0, hz, map_zero]
  constructor
  · by_contra hi
    have he : Polynomial.X * p = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono _ hi
      intro x hx
      change O.act a x = 0 at hx
      change (Polynomial.X * p).eval x = (0 : Polynomial K).eval x
      rw [eval_zero, eval_mul, eval_X, ← hp, hx, map_zero]
    apply hn
    rw [(mul_eq_zero.mp he).resolve_left X_ne_zero, eval_zero]
  · by_cases h : p.degree = 0
    · exact Or.inl (hc _ (eq_C_of_degree_eq_zero h))
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p h
    change p.eval x = 0 at hx
    refine Or.inr ⟨x, fun e => hn (e ▸ hx), ?_⟩
    apply (twists d n).injective
    rw [hp, hx, mul_zero, map_zero]

theorem Plane.act_poly (P : Plane K A R d u) (c x : K) :
    P.axis.act (P.poly c) x = c * (d (d x) - d x) := by
  rw [Plane.poly, P.axis.act_mul, P.axis.act_c, P.axis.act_sub, sq,
    P.axis.act_mul, P.axis.act_x, P.axis.act_x]

theorem Plane.act_lift (P : Plane K A R d u) (hc : ∀ x, u (d x) = d (u x))
    (a : A) (x : K) : P.axis.act (P.lift a) (u x) = u (P.axis.act a x) := by
  have ht (n : ℕ) : twists d n (u x) = u (twists d n x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change d (twists d n (u x)) = u (d (twists d n x))
      rw [ih, hc]
  induction a using P.axis.induct with
  | hz => simp
  | hadd q c n ih =>
    rw [map_add, P.axis.act_add, ih, map_mul, P.scalar, map_pow, P.fixed,
      P.axis.act_mul, P.axis.act_c, P.axis.act_pow, ht, P.axis.act_add,
      P.axis.act_mul, P.axis.act_c, P.axis.act_pow, map_add, map_mul]

section Division
variable {τ : A ≃+* A}

theorem Ore.degree_unique (O : Ore A R τ) {a : R} {m n : ℕ}
    (h : O.topAt a m) (k : O.topAt a n) : m = n := by
  by_contra he
  rcases lt_or_gt_of_ne he with hl | hg
  · exact k.2 (h.1 _ hl)
  · exact h.2 (k.1 _ hg)

theorem Ore.term_mul (O : Ore A R τ) {a : R} {n : ℕ} (h : O.below a (n+1))
    (c : A) (m : ℕ) :
    O.below (O.C c * O.X ^ m * a) (m+n+1) ∧
    O.coeff (m+n) (O.C c * O.X ^ m * a) = c * twists τ m (O.coeff n a) := by
  have hc : O.below (O.C c * O.X ^ m) (m+1) := by
    intro i hi
    rw [O.mono, if_neg (show i ≠ m by omega)]
  exact ⟨O.mul_bound (m := m) (n := n+1) hc h,
    by rw [O.mul_coeff_top hc h, O.mono, if_pos rfl]⟩

theorem Ore.left_div (O : Ore K A d) {a : A} {n : ℕ} (h : O.topAt a n) (b : A) :
    ∃ q, O.below (b - q*a) n := by
  obtain ⟨k,hk⟩ := O.bounded b
  change O.below b k at hk
  induction k generalizing b with
  | zero => exact ⟨0, by rw [zero_mul, sub_zero]; exact fun i _ => hk i (Nat.zero_le i)⟩
  | succ k ih =>
    by_cases hn : k < n
    · exact ⟨0, by rw [zero_mul, sub_zero]; exact fun i hi => hk i (by omega)⟩
    obtain ⟨m,rfl⟩ : ∃ m, k = m+n := ⟨k-n, by omega⟩
    have hz : twists d m (O.coeff n a) ≠ 0 :=
      fun e => h.2 ((twists d m).injective (e.trans (map_zero _).symm))
    let c := O.coeff (m+n) b / twists d m (O.coeff n a)
    let u := O.C c * O.X ^ m
    obtain ⟨hu,hu'⟩ := O.term_mul h.1 c m
    have heq : O.coeff (m+n) (u*a) = O.coeff (m+n) b := hu'.trans (div_mul_cancel₀ _ hz)
    have hlo : O.below (b-u*a) (m+n) := by
      intro i hi
      rw [map_sub]
      by_cases e : i = m+n
      · rw [e, heq, sub_self]
      · rw [hk i (by omega), show O.coeff i (u*a) = 0 from hu i (by omega), sub_self]
    obtain ⟨q,hq⟩ := ih (b-u*a) hlo
    exact ⟨u+q, by rw [add_mul, sub_add_eq_sub_sub]; exact hq⟩

theorem Ore.below_one (O : Ore A R τ) {b : R} (h : O.below b 1) :
    b = O.C (O.coeff 0 b) := by
  apply O.ext
  intro i
  rw [O.c_coeff]
  split_ifs with hi
  · rw [hi]
  · exact h i (by omega)

theorem Ore.x_top (O : Ore A R τ) [Nontrivial A] : O.topAt O.X 1 := by
  simpa only [map_one, one_mul, pow_one] using O.top_mono 1 (one_ne_zero (α := A))

theorem Ore.x_sub_one (O : Ore K A d) {a : A} (ha : O.act a 1 = 0) :
    ∃ q, a = q * (O.X - 1) := by
  have ht : O.topAt (O.X - 1) 1 := by
    constructor
    · intro i hi
      rw [map_sub, O.x_top.1 i hi, O.unit_coeff, if_neg (show i ≠ 0 by omega), sub_zero]
    · rw [map_sub, O.unit_coeff, if_neg (show (1 : ℕ) ≠ 0 by omega), sub_zero]
      exact O.x_top.2
  obtain ⟨q,hq⟩ := O.left_div ht a
  refine ⟨q, sub_eq_zero.mp ?_⟩
  let b := a - q * (O.X - 1)
  have h : O.act b 1 = 0 := by
    unfold b
    rw [O.act_sub, ha, O.act_mul, O.act_sub, O.act_x, map_one, O.act_one, sub_self,
      map_zero, sub_zero]
  have he : b = O.C (O.coeff 0 b) := O.below_one hq
  change b = 0
  rw [he, O.act_c, mul_one] at h
  rw [he, h, map_zero]

end Division

theorem Plane.lift_coeff (P : Plane K A R d u) (a : A) (i : ℕ) :
    P.axis.coeff i (P.lift a) = u (P.axis.coeff i a) := by
  induction a using P.axis.induct with
  | hz => simp
  | hadd q b m ih =>
    rw [map_add, map_add, ih, map_mul, P.scalar, map_pow, P.fixed, P.axis.mono,
      map_add, P.axis.mono, map_add]
    split_ifs <;> simp

theorem Plane.lift_top (P : Plane K A R d u) {a : A} {n : ℕ} (h : P.axis.topAt a n) :
    P.axis.topAt (P.lift a) n := by
  constructor
  · intro i hi
    rw [P.lift_coeff, h.1 i hi, map_zero]
  · rw [P.lift_coeff]
    exact fun e => h.2 (u.injective (e.trans (map_zero _).symm))

theorem Plane.drop (P : Plane K A R d u) {a : A} {n : ℕ} (ha : P.axis.topAt a n)
    (h : P.axis.act a 1 = 0) {c : K} (hc : c ≠ 0) :
    ∃ m < n, ∃ b, P.axis.topAt b m ∧ P.axis.X * a = b * P.poly c := by
  obtain ⟨q,hq⟩ := P.axis.x_sub_one h
  obtain ⟨z,hz⟩ := P.axis.normal q
  let b := z * P.axis.C c⁻¹
  have he : P.axis.X * a = b * P.poly c := by
    unfold b Plane.poly
    rw [hq, ← mul_assoc, hz, mul_assoc, mul_sub, mul_one, ← sq,
      mul_assoc z, ← mul_assoc (P.axis.C c⁻¹), ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul]
  have ht := P.axis.mul_top P.axis.x_top ha
  have hb : b ≠ 0 := by
    intro e
    apply P.axis.top_ne ht
    rw [he, e, zero_mul]
  obtain ⟨m,hm⟩ := P.axis.top_exists hb
  rw [he] at ht
  have hn := P.axis.degree_unique ht (P.axis.mul_top hm (P.poly_top hc))
  exact ⟨m, by omega, b, hm, he⟩

theorem Family.finite_zero (L : Family d s) {i : ℝ} {c : K} (hc : c ∈ L.sets i)
    {S : Set K} (hf : S.Finite) (h : ∀ x ∈ S, dyn d s c x ∈ S)
    (hn : ∀ x ∈ S, x ≠ 0 → dyn d s c x ≠ 0) {x : K} (hx : x ∈ S) : x = 0 := by
  by_contra hx0
  let g := dyn d s c
  have hi (n : ℕ) : g^[n] x ∈ S ∧ g^[n] x ≠ 0 := by
    induction n with
    | zero => exact ⟨hx,hx0⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ⟨h _ ih.1,hn _ ih.1 ih.2⟩
  have inj : Injective (fun n : ℕ => (⟨g^[n] x, (hi n).1⟩ : S)) := by
    have key {m n : ℕ} (hm : m < n) (he : g^[m] x = g^[n] x) : False := by
      apply (hi m).2
      apply L.free hc (m := n-m) (by omega)
      change g^[n-m] (g^[m] x) = g^[m] x
      rw [← iterate_add_apply, show n-m+m = n by omega, he]
    intro m n eqn
    have he : g^[m] x = g^[n] x := congrArg Subtype.val eqn
    by_contra hne
    rcases lt_or_gt_of_ne hne with ht | ht
    · exact key ht he
    · exact key ht he.symm
  let : Finite S := hf.to_subtype
  exact not_injective_infinite_finite _ inj

theorem Plane.stable_roots [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (L : Family d.symm s) (P : Plane K A R d.symm s) {i : ℝ} {c : K}
    (hc : c ∈ L.sets i) {a b : A} {n : ℕ} (ha : P.axis.topAt a n)
    (he : P.lift.symm a * P.poly c = b * a) :
    a = P.axis.C (P.axis.coeff n a) * P.axis.X ^ n ∨ P.axis.act a 1 = 0 := by
  obtain ⟨hf, hm | ⟨x,hx,hax⟩⟩ := P.axis.kernel_dichotomy hd ha
  · exact Or.inl hm
  right
  by_contra h1
  apply hx
  refine L.finite_zero hc hf ?_ ?_ hax
  · intro y hy
    change P.axis.act a y = 0 at hy
    change P.axis.act a (s (c * (d.symm (d.symm y) - d.symm y))) = 0
    have heq := P.act_lift (root_comm hd s) (P.lift.symm a) (P.axis.act (P.poly c) y)
    rw [RingEquiv.apply_symm_apply, ← P.axis.act_mul, he, P.axis.act_mul, hy, map_zero,
      map_zero, P.act_poly] at heq
    exact heq
  · intro y hy hy0 hz
    have hr : raw d.symm c y = 0 := s.injective (hz.trans (map_zero _).symm)
    have e := (raw_kernel hd (L.nz hc) hr).resolve_left hy0
    exact h1 (e ▸ (show P.axis.act a y = 0 from hy))

theorem Plane.ann_step (P : Plane K A R d u) {I : MaxIdeal R} {v : R ⧸ I.1}
    {c : K} (hv : v ≠ 0) (he : P.rel c • v = v) (a : A) :
    P.outer.C (a * P.poly c) • v = 0 ↔ P.outer.C (P.lift a) • v = 0 := by
  have hi := P.outer.var_inj (I := I) (a := P.poly c) hv he
  have eqn : P.outer.X • P.outer.C (a * P.poly c) • v =
      P.outer.C (P.lift a) • v := by
    rw [← mul_smul, map_mul, ← mul_assoc, P.outer.commute, mul_assoc, mul_smul]
    exact congrArg (fun y : R ⧸ I.1 => P.outer.C (P.lift a) • y) he
  rw [← eqn]
  constructor
  · intro h
    rw [h, smul_zero]
  · intro h
    apply hi
    exact h.trans (smul_zero _).symm

theorem Plane.no_power_ann (P : Plane K A R d u) {I : MaxIdeal R} {v : R ⧸ I.1}
    {c : K} (hv : v ≠ 0) (he : P.rel c • v = v) (n : ℕ) :
    P.outer.C (P.axis.X ^ n) • v ≠ 0 := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    intro hz
    apply ih
    have h := (P.ann_step (I := I) hv he (P.axis.X ^ n)).mp
    rw [map_pow, P.fixed] at h
    apply h
    have eqn : P.axis.X ^ n * P.poly c =
        P.axis.C (twists d n c) * (P.axis.X - 1) * P.axis.X ^ (n+1) := by
      rw [Plane.poly, ← mul_assoc, P.axis.push, mul_assoc, mul_assoc, mul_sub, sub_mul,
        one_mul, ← pow_add, ← pow_succ, ← pow_succ']
    rw [eqn, map_mul, mul_smul, hz, smul_zero]

theorem no_ann [CharP K 2] [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (L : Family d.symm s) (P : Plane K A R d.symm s) {i : ℝ} {c : K}
    (hc : c ∈ L.sets i) {I : MaxIdeal R} {v : R ⧸ I.1}
    (hv : v ≠ 0) (he : P.rel c • v = v) :
    ∀ a, P.outer.C a • v = 0 → a = 0 := by
  intro a h
  by_contra ha
  obtain ⟨n,hn⟩ := P.axis.top_exists ha
  clear ha
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have hmin (b : A) (hb : P.axis.below b n) (hz : P.outer.C b • v = 0) : b = 0 := by
      by_contra hne
      obtain ⟨m,hm⟩ := P.axis.top_exists hne
      have hmn : m < n := lt_of_not_ge (fun hge => hm.2 (hb m hge))
      exact ih m hmn (a := b) hz hm
    have hs : P.outer.C (P.lift.symm a * P.poly c) • v = 0 := by
      rw [P.ann_step (I := I) hv he, RingEquiv.apply_symm_apply, h]
    obtain ⟨b,hb⟩ := P.axis.left_div hn (P.lift.symm a * P.poly c)
    have heq : P.lift.symm a * P.poly c = b * a := by
      apply sub_eq_zero.mp
      apply hmin _ hb
      rw [map_sub, sub_smul, hs, map_mul, mul_smul, h, smul_zero, sub_zero]
    rcases P.stable_roots hd L hc hn heq with hm | hz
    · apply P.no_power_ann (I := I) hv he n
      let z := P.axis.coeff n a
      have hz : P.axis.C z⁻¹ * a = P.axis.X ^ n := by
        calc
          _ = P.axis.C z⁻¹ * (P.axis.C z * P.axis.X ^ n) :=
            congrArg (P.axis.C z⁻¹ * ·) hm
          _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn.2, map_one, one_mul]
      rw [← hz, map_mul, mul_smul, h, smul_zero]
    · obtain ⟨m,hm,q,hq,hq'⟩ := P.drop hn hz (L.nz hc)
      apply P.axis.top_ne (P.lift_top hq)
      apply hmin
      · exact fun j hj => (P.lift_top hq).1 _ (by omega)
      · rw [← P.ann_step (I := I) hv he, ← hq', map_mul, mul_smul, h, smul_zero]

theorem Ore.two_coeff (O : Ore K A d) (n : ℕ) {a b c : K}
    (h : O.C a * O.X ^ (n+2) - O.C a * O.X ^ (n+1) =
      O.C b * O.X ^ (n+2) - O.C c * O.X ^ (n+1)) : a = b ∧ a = c := by
  have h₁ := congrArg (O.coeff (n+2)) h
  have h₂ := congrArg (O.coeff (n+1)) h
  have hne : n+2 ≠ n+1 := by omega
  simp only [map_sub, O.mono, if_neg hne, if_neg hne.symm, sub_zero,
    zero_sub, neg_inj] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Plane.inv_scalar (P : Plane K A R d u) (c : K) :
    P.lift.symm (P.axis.C c) = P.axis.C (u.symm c) := by
  apply P.lift.injective
  rw [RingEquiv.apply_symm_apply, P.scalar, RingEquiv.apply_symm_apply]

theorem Plane.inv_fixed (P : Plane K A R d u) :
    P.lift.symm P.axis.X = P.axis.X := by
  apply P.lift.injective
  rw [RingEquiv.apply_symm_apply, P.fixed]

theorem Plane.compare (P : Plane K A R d u) (n : ℕ) {b c e : K}
    (h : P.lift.symm (P.axis.C b * P.axis.X ^ n) * P.poly e =
      P.poly c * (P.axis.C b * P.axis.X ^ n)) :
    u.symm b * twists d n e = c * d (d b) ∧ u.symm b * twists d n e = c * d b := by
  have l : P.lift.symm (P.axis.C b * P.axis.X ^ n) * P.poly e =
      P.axis.C (u.symm b * twists d n e) * P.axis.X ^ (n+2) -
      P.axis.C (u.symm b * twists d n e) * P.axis.X ^ (n+1) := by
    rw [map_mul, P.inv_scalar, map_pow, P.inv_fixed, Plane.poly,
      ← mul_assoc, mul_assoc (P.axis.C (u.symm b)), P.axis.push,
      ← mul_assoc, ← map_mul, mul_assoc, mul_sub, ← pow_add, ← pow_succ, mul_sub]
  have r : P.poly c * (P.axis.C b * P.axis.X ^ n) =
      P.axis.C (c * d (d b)) * P.axis.X ^ (n+2) -
      P.axis.C (c * d b) * P.axis.X ^ (n+1) := by
    rw [Plane.poly, mul_assoc, sub_mul, ← mul_assoc (P.axis.X ^ 2), P.axis.push,
      show twists d 2 b = d (d b) from rfl, ← mul_assoc P.axis.X, P.axis.commute,
      mul_assoc, mul_assoc (P.axis.C (d b)), ← pow_add, Nat.add_comm 2 n,
      ← pow_succ', mul_sub, ← mul_assoc, ← mul_assoc (P.axis.C c), ← map_mul, ← map_mul]
  exact P.axis.two_coeff n (l.symm.trans (h.trans r))

theorem Plane.next_relation (P : Plane K A R d u) {a b : A} {e c : K} (he : e ≠ 0)
    (h : P.lift.symm a * P.poly e = P.poly c * a)
    (hb : P.axis.X * a = b * P.poly e) :
    P.lift.symm b * P.poly (u.symm e) = P.poly (d c) * b := by
  have hf : P.axis.X * P.poly c = P.poly (d c) * P.axis.X := by
    rw [Plane.poly, Plane.poly, ← mul_assoc, P.axis.commute, mul_assoc, mul_assoc,
      mul_sub, sub_mul, ← pow_succ', ← pow_succ]
  have hp : P.lift.symm (P.poly e) = P.poly (u.symm e) := by
    rw [Plane.poly, map_mul, P.inv_scalar, map_sub, map_pow, P.inv_fixed]; rfl
  have nz := P.axis.top_ne (P.poly_top he)
  have eqn : (P.lift.symm b * P.poly (u.symm e)) * P.poly e =
      (P.poly (d c) * b) * P.poly e := by
    rw [← hp, ← map_mul, ← hb, map_mul, P.inv_fixed, mul_assoc, h,
      ← mul_assoc, hf, mul_assoc, hb, mul_assoc]
  apply sub_eq_zero.mp
  have z : (P.lift.symm b * P.poly (u.symm e) - P.poly (d c) * b) * P.poly e = 0 := by
    rw [sub_mul, eqn, sub_self]
  let := P.axis.no_zero
  exact (mul_eq_zero.mp z).resolve_right nz

theorem distinct [CharP K 2] [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (L : Family d.symm s) (P : Plane K A R d.symm s)
    {i j : ℝ} {c e : K} (hc : c ∈ L.sets i) (he : e ∈ L.sets j)
    {a : A} (ha : a ≠ 0) (eqn : P.lift.symm a * P.poly e = P.poly c * a) :
    i = j := by
  obtain ⟨n,hn⟩ := P.axis.top_exists ha
  clear ha
  induction n using Nat.strong_induction_on generalizing c e a with
  | h n ih =>
    rcases P.stable_roots hd L he hn eqn with hm | hz
    · let b := P.axis.coeff n a
      have hb : b ≠ 0 := hn.2
      have hm' : a = P.axis.C b * P.axis.X ^ n := hm
      rw [hm'] at eqn
      obtain ⟨h₁,h₂⟩ := P.compare n eqn
      have hfix : d.symm b = b := d.symm.injective (mul_left_cancel₀ (L.nz hc)
        (h₁.symm.trans h₂))
      have hs : b ^ 2 = b := by
        rw [← hd]
        exact (congrArg d hfix).symm.trans (RingEquiv.apply_symm_apply _ _)
      have h1 : b = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
        (show b * (b-1) = 0 by rw [mul_sub_one, ← sq, hs, sub_self])).resolve_left hb)
      rw [h1, map_one, one_mul, map_one, mul_one] at h₂
      have hmem (m : ℕ) : twists d.symm m e ∈ L.sets j := by
        induction m with
        | zero => exact he
        | succ m ht => exact L.root ht
      exact L.separate hc (h₂ ▸ hmem n)
    · obtain ⟨m,hm,b,hb,hq⟩ := P.drop hn hz (L.nz he)
      exact ih m hm (c := d.symm c) (e := s.symm e) (a := b) (L.root hc) (L.shift he)
        (P.next_relation (L.nz he) eqn hq) hb

theorem Plane.commute (P : Plane K A R d u) : Commute P.F P.outer.X := by
  change P.outer.C P.axis.X * P.outer.X = P.outer.X * P.outer.C P.axis.X
  rw [P.outer.commute, P.fixed]

theorem Plane.eigen_t (P : Plane K A R d u) {b : Bool} {I : MaxIdeal R}
    {v : R ⧸ I.1} (h : P.F • v = if b then v else 0) (n : ℕ) :
    P.F • P.outer.X ^ n • v = if b then P.outer.X ^ n • v else 0 := by
  rw [← mul_smul, (P.commute.pow_right n).eq, mul_smul, h]
  cases b <;> simp

theorem Plane.reduce_inner (P : Plane K A R d u) (b : Bool) (a : A) :
    ∃ z : K, ∀ (I : MaxIdeal R) (v : R ⧸ I.1), (P.F • v = if b then v else 0) →
      P.outer.C a • v = P.outer.C (P.axis.C z) • v := by
  induction a using P.axis.induct with
  | hz => exact ⟨0, fun _ _ _ => by simp⟩
  | hadd q c n ih =>
    obtain ⟨z,hz⟩ := ih
    have power (I : MaxIdeal R) (v : R ⧸ I.1) (h : P.F • v = if b then v else 0) :
        P.F ^ n • v = if n = 0 ∨ b = true then v else 0 := by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [pow_succ', mul_smul, hn]
        cases b
        · by_cases e : n = 0 <;> simp [e,h]
        · simpa using h
    refine ⟨z + if n = 0 ∨ b = true then c else 0, ?_⟩
    intro I v h
    rw [map_add, add_smul, hz I v h, map_mul, map_pow, mul_smul,
      show P.outer.C P.axis.X = P.F from rfl, power I v h,
      map_add, map_add, add_smul]
    split_ifs <;> simp

def Plane.tsum (P : Plane K A R d u) (a : ℕ → K) (n : ℕ) : R :=
  ∑ j ∈ Finset.range n, P.outer.C (P.axis.C (a j)) * P.outer.X ^ j

theorem Plane.reduce_both (P : Plane K A R d u) (b : Bool) (r : R) :
    ∃ (a : ℕ → K) (n : ℕ), ∀ (I : MaxIdeal R) (v : R ⧸ I.1),
      (P.F • v = if b then v else 0) → r • v = P.tsum a n • v := by
  obtain ⟨n,hn⟩ := P.outer.bounded r
  change P.outer.below r n at hn
  suffices ∃ a, ∀ (I : MaxIdeal R) (v : R ⧸ I.1),
      (P.F • v = if b then v else 0) → r • v = P.tsum a n • v by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,n,ha⟩
  induction n generalizing r with
  | zero =>
    rw [P.outer.below_zero hn]
    exact ⟨fun _ => 0, fun _ _ _ => by simp [Plane.tsum]⟩
  | succ n ih =>
    obtain ⟨q,c,hq,rfl⟩ := P.outer.split_top hn
    obtain ⟨a,ha⟩ := ih q hq
    obtain ⟨z,hz⟩ := P.reduce_inner b c
    let f : ℕ → K := fun i => if i = n then z else a i
    have eqn : P.tsum f (n+1) = P.tsum a n + P.outer.C (P.axis.C z) * P.outer.X ^ n := by
      unfold Plane.tsum
      rw [Finset.sum_range_succ, show f n = z from if_pos rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have h : i < n := Finset.mem_range.mp hi
      rw [show f i = a i from if_neg h.ne]
    refine ⟨f, fun I v h => ?_⟩
    rw [eqn, add_smul, add_smul, ha I v h, mul_smul, mul_smul,
      hz I _ (P.eigen_t (I := I) h n)]

theorem same_code (P : Plane K A R d u) {I J : MaxIdeal R} {k : Code}
    (hI : P.hasCode I k) (hJ : P.hasCode J k) : SameSimple R I J := by
  obtain ⟨v,hv,fv,cv⟩ := hI
  obtain ⟨w,hw,fw,cw⟩ := hJ
  let f := LinearMap.toSpanSingleton R (R ⧸ I.1) v
  let g := LinearMap.toSpanSingleton R (R ⧸ J.1) w
  have hf : Surjective f := fun y => cyclic (I := I) hv y
  have hg : Surjective g := fun y => cyclic (I := J) hw y
  have eqn : LinearMap.ker f = LinearMap.ker g := by
    ext r
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change r • v = 0 ↔ r • w = 0
    obtain ⟨a,n,h⟩ := P.reduce_both k.1 r
    rw [h I v fv, h J w fw]
    exact (cv a n).trans (cw a n).symm
  exact ⟨(f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ eqn).trans (g.quotKerEquivOfSurjective hg))⟩

def ReducibleByDegree (A : Type) [Ring A] :=
  ∃ w : A → ℕ, ∀ a b : A, a ≠ 0 → b ≠ 0 → w b ≤ w a → ∃ q : A, w (a-b*q) < w a

theorem field_reduction (K : Type) [Field K] : ReducibleByDegree K := by
  classical
  refine ⟨fun x => if x = 0 then 0 else 1, fun a b ha hb _ => ⟨a / b, ?_⟩⟩
  simp [mul_div_cancel₀ _ hb, ha]

theorem Ore.right_reduction (O : Ore K A d) : ReducibleByDegree A := by
  classical
  have ex (a : A) : ∃ n, O.below a n := O.bounded a
  let w (a : A) := Nat.find (ex a)
  have minimal {a : A} {n : ℕ} (ha : O.below a n) : w a ≤ n := Nat.find_min' (ex a) ha
  have val {a : A} {n : ℕ} (ha : O.topAt a n) : w a = n+1 := by
    refine le_antisymm (minimal ha.1) ?_
    by_contra h
    exact ha.2 (Nat.find_spec (ex a) n (show w a ≤ n by omega))
  refine ⟨w, ?_⟩
  intro a b ha hb h
  obtain ⟨m,hm⟩ := O.top_exists ha
  obtain ⟨n,hn⟩ := O.top_exists hb
  rw [val hn, val hm] at h
  obtain ⟨k,rfl⟩ : ∃ k, m = n+k := ⟨m-n,by omega⟩
  let z := (twists d n).symm (O.coeff (n+k) a / O.coeff n b)
  let q := O.C z * O.X ^ k
  have hq : O.below q (k+1) := by
    intro i hi
    unfold q
    rw [O.mono, if_neg (show i ≠ k by omega)]
  have he : O.coeff (n+k) (b*q) = O.coeff (n+k) a := by
    unfold q z
    rw [O.right_term, RingEquiv.apply_symm_apply, mul_div_cancel₀ _ hn.2]
  refine ⟨q, ?_⟩
  rw [val hm]
  apply Nat.lt_succ_of_le
  apply minimal
  intro i hi
  rw [map_sub]
  by_cases e : i = n+k
  · rw [e, he, sub_self]
  · rw [hm.1 i (by omega), O.mul_bound hn.1 hq i (by omega), sub_self]

section Free
variable {M : Type} [AddCommGroup M] [Module A M]

theorem eliminate_pair {n : ℕ} (v : Fin n → M) (a : Fin n → A) {i j : Fin n}
    (hij : i ≠ j) (q : A) :
    (∑ k, update a i (a i - a j * q) k • update v j (v j + q • v i) k) =
      ∑ k, a k • v k := by
  let z := (a j * q) • v i
  have point (k : Fin n) :
      update a i (a i - a j * q) k • update v j (v j + q • v i) k =
        a k • v k + (if k = j then z else 0) - (if k = i then z else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij, sub_smul, z]
    by_cases hj : k = j
    · subst k
      simp [hij.symm, smul_add, z, mul_smul]
    simp [hi,hj]
  simp_rw [point]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

theorem drop_zero {L : Submodule A M} {n : ℕ} (v : Fin (n+1) → M)
    (hv : Submodule.span A (Set.range v) = L) {i : Fin (n+1)} (hi : v i = 0) :
    ∃ u : Fin n → M, Submodule.span A (Set.range u) = L := by
  refine ⟨v ∘ i.succAbove, ?_⟩
  rw [← hv]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨i.succAbove k,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    by_cases h : k = i
    · rw [h, hi]
      exact Submodule.zero_mem _
    have hk : k ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact h
    obtain ⟨j,rfl⟩ := hk
    exact Submodule.subset_span ⟨j,rfl⟩

theorem free_family (hd : ReducibleByDegree A)
    (ht : ∀ (a : A) (v : M), a ≠ 0 → a • v = 0 → v = 0)
    (L : Submodule A M) (hL : L.FG) :
    ∃ (n : ℕ) (v : Fin n → M), Submodule.span A (Set.range v) = L ∧
      LinearIndependent A v := by
  classical
  obtain ⟨w,hw⟩ := hd
  have ex := Submodule.fg_iff_exists_fin_generating_family.mp hL
  let n := Nat.find ex
  obtain ⟨v,hv⟩ : ∃ v : Fin n → M, Submodule.span A (Set.range v) = L := Nat.find_spec ex
  have mn (m : ℕ) (z : Fin m → M) (hz : Submodule.span A (Set.range z) = L) : n ≤ m :=
    Nat.find_min' ex ⟨z,hz⟩
  have nz' (m : ℕ) (h : m = n) (u : Fin m → M)
      (hu : Submodule.span A (Set.range u) = L) (i : Fin m) : u i ≠ 0 := by
    intro hz
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      obtain ⟨t,ht'⟩ := drop_zero u hu hz
      have := mn m t ht'
      omega
  have nz := nz' n rfl
  refine ⟨n,v,hv,?_⟩
  by_contra hn
  have bad : ∃ k : ℕ, ∃ (u : Fin n → M) (a : Fin n → A),
      Submodule.span A (Set.range u) = L ∧ (∑ i, a i • u i) = 0 ∧
        (∃ i, a i ≠ 0) ∧ (∑ i, w (a i)) = k := by
    rw [Fintype.linearIndependent_iff] at hn
    push Not at hn
    obtain ⟨a,ha,i,hi⟩ := hn
    exact ⟨_,v,a,hv,ha,⟨i,hi⟩,rfl⟩
  obtain ⟨u,a,hu,ha,⟨i,hi⟩,he⟩ := Nat.find_spec bad
  have impossible {i j : Fin n} (hi : a i ≠ 0) (hj : a j ≠ 0)
      (hij : i ≠ j) (hw' : w (a j) ≤ w (a i)) : False := by
    obtain ⟨q,hq⟩ := hw _ _ hi hj hw'
    let b := update a i (a i - a j * q)
    have dec : (∑ k, w (b k)) < Nat.find bad := by
      rw [← he]
      refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,by simpa [b] using hq⟩
      intro k _
      by_cases e : k = i
      · subst k
        simpa [b] using hq.le
      · simp [b,e]
    apply Nat.find_min bad dec
    exact ⟨update u j (u j + q • u i),b,
      (Submodule.span_range_update_add_smul hij u q).trans hu,
      (eliminate_pair u a hij q).trans ha, ⟨j,by simpa [b,hij.symm] using hj⟩,rfl⟩
  apply nz u hu i
  apply ht (a i) _ hi
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at ha
  · exact ha
  · intro j _ hji
    by_cases hj : a j = 0
    · rw [hj, zero_smul]
    rcases le_total (w (a i)) (w (a j)) with h | h
    · exact (impossible hj hi hji h).elim
    · exact (impossible hi hj hji.symm h).elim

end Free

section Functionals
variable {M : Type} [AddCommGroup M] [Module A M] [Module A K]

theorem baer_of_division
    (hp : ∀ I : Ideal A, ∃ a ∈ I, ∀ b ∈ I, ∃ q, b = q * a)
    (hs : ∀ a : A, a ≠ 0 → Surjective (fun x : K => a • x)) :
    Module.Baer A K := by
  intro I g
  obtain ⟨a,ha,hg⟩ := hp I
  by_cases h : a = 0
  · refine ⟨0, ?_⟩
    intro b hb
    obtain ⟨q,hq⟩ := hg b hb
    have e : (⟨b,hb⟩ : I) = 0 := Subtype.ext (show b = 0 by rw [hq, h, mul_zero])
    rw [e, map_zero]; rfl
  obtain ⟨x,hx⟩ := hs a h (g ⟨a,ha⟩)
  change a • x = g ⟨a,ha⟩ at hx
  refine ⟨LinearMap.toSpanSingleton A K x, ?_⟩
  intro b hb
  obtain ⟨q,hq⟩ := hg b hb
  have e : (⟨b,hb⟩ : I) = q • (⟨a,ha⟩ : I) := Subtype.ext hq
  rw [e, map_smul, hq, LinearMap.toSpanSingleton_apply, mul_smul, hx]

theorem interpolate (h : Module.Baer A K) {n : ℕ} {v : Fin n → M}
    (hv : LinearIndependent A v) (x : Fin n → K) :
    ∃ g : M →ₗ[A] K, ∀ i, g (v i) = x i := by
  obtain ⟨g,hg⟩ := h.extension_property (Fintype.linearCombination A v)
    hv.fintypeLinearCombination_injective (Fintype.linearCombination A x)
  refine ⟨g, fun i => ?_⟩
  have he := DFunLike.congr_fun hg (Pi.single i 1)
  change g (Fintype.linearCombination A v (Pi.single i 1)) =
    Fintype.linearCombination A x (Pi.single i 1) at he
  simpa only [Fintype.linearCombination_apply_single, one_smul] using he

theorem independent_image (B : M →+ M) (hi : Injective B) (e : A ≃+* A)
    (hs : ∀ a x, B (a • x) = e a • B x) {n : ℕ} {v : Fin n → M}
    (hv : LinearIndependent A v) : LinearIndependent A (fun i => B (v i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h : (∑ j, e.symm (a j) • v j) = 0 := by
    apply hi
    rw [map_sum, map_zero]
    simpa only [hs, RingEquiv.apply_symm_apply] using ha
  have h0 := Fintype.linearIndependent_iff.mp hv (fun j => e.symm (a j)) h i
  exact e.symm.injective (h0.trans (map_zero _).symm)

def PolyAction (A K : Type) [Ring A] [Field K] [Module A K] :=
  ∀ (n : ℕ) (a : A) (i : Fin n), ∃ q : MvPolynomial (Fin n) K, ∀ x : Fin n → K,
    a • x i = MvPolynomial.eval x q

theorem Forward.lattice (hf : Forward s) (hd : ReducibleByDegree A) (hb : Module.Baer A K)
    (hp : PolyAction A K) (e : A ≃+* A) (he : ∀ a x, s (a • x) = e a • s x)
    (ht : ∀ (a : A) (v : M), a ≠ 0 → a • v = 0 → v = 0)
    (B : M →+ M) (hi : Injective B) (hs : ∀ a x, B (a • x) = e a • B x)
    (L : Submodule A M) (hL : L.FG) (hz : ∃ v ∈ L, v ≠ 0)
    (hl : ∀ x ∈ L, B x ∈ L) :
    ∃ g : M →ₗ[A] K, (∃ v ∈ L, g v ≠ 0) ∧ ∀ v ∈ L, g (B v) = s (g v) := by
  obtain ⟨n,w,hw,hind⟩ := free_family hd ht L hL
  have hw' (i : Fin n) : w i ∈ L := by
    rw [← hw]
    exact Submodule.subset_span (Set.mem_range_self i)
  have coord (v : M) (h : v ∈ L) : ∃ a : Fin n → A, (∑ i, a i • w i) = v := by
    rw [← hw, ← Fintype.range_linearCombination] at h
    exact h
  have hn : 0 < n := by
    by_contra! h
    obtain ⟨x,hx,hne⟩ := hz
    obtain ⟨a,ha⟩ := coord x hx
    have : IsEmpty (Fin n) := ⟨fun i => by have := i.isLt; omega⟩
    exact hne (by simpa using ha.symm)
  choose a ha using fun i => coord _ (hl _ (hw' i))
  let p (x : Fin n → K) (i : Fin n) := ∑ j, a i j • x j
  have poly (i : Fin n) : ∃ q : MvPolynomial (Fin n) K, ∀ x, p x i = MvPolynomial.eval x q := by
    choose q hq using fun j => hp n (a i j) j
    exact ⟨∑ j, q j, fun x => by simp only [p, map_sum, hq]⟩
  have calc_p (g : M →ₗ[A] K) (i : Fin n) :
      p (fun j => g (w j)) i = g (B (w i)) := by
    rw [← ha i, map_sum]
    simp only [p, map_smul]
  have surj : Surjective p := by
    intro y
    obtain ⟨g,hg⟩ := interpolate hb (independent_image B hi e hs hind) y
    exact ⟨fun i => g (w i), funext fun i => (calc_p g i).trans (hg i)⟩
  obtain ⟨x,hx,hp'⟩ := hf n hn p poly surj
  obtain ⟨g,hg⟩ := interpolate hb hind x
  have eqn (i : Fin n) : g (B (w i)) = s (g (w i)) := by
    rw [← calc_p, show (fun j => g (w j)) = x from funext hg, hg, hp']
  refine ⟨g,?_,?_⟩
  · by_contra! h
    apply hx
    exact funext fun i => (hg i).symm.trans (h _ (hw' i))
  · intro v hv
    obtain ⟨b,rfl⟩ := coord v hv
    simp only [map_sum, hs, map_smul, eqn, he]

end Functionals

theorem Ore.minimal (O : Ore K A d) (p : A → Prop) (h : ∃ a, p a ∧ a ≠ 0) :
    ∃ n a, p a ∧ O.topAt a n ∧ ∀ b, p b → O.below b n → b = 0 := by
  classical
  have ex : ∃ n, ∃ a, p a ∧ O.topAt a n := by
    obtain ⟨a,ha,hne⟩ := h
    obtain ⟨n,hn⟩ := O.top_exists hne
    exact ⟨n,a,ha,hn⟩
  obtain ⟨a,ha,ht⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,a,ha,ht,?_⟩
  intro b hb hlo
  by_contra hne
  obtain ⟨m,hm⟩ := O.top_exists hne
  exact hm.2 (hlo m (Nat.find_min' ex ⟨b,hb,hm⟩))

theorem Ore.principal (O : Ore K A d) (I : Ideal A) :
    ∃ a ∈ I, ∀ b ∈ I, ∃ q, b = q * a := by
  by_cases h : ∃ a ∈ I, a ≠ 0
  · obtain ⟨n,a,ha,ht,hm⟩ := O.minimal (· ∈ I) h
    refine ⟨a,ha,fun b hb => ?_⟩
    obtain ⟨q,hq⟩ := O.left_div ht b
    exact ⟨q,sub_eq_zero.mp (hm _ (I.sub_mem hb (I.smul_mem q ha)) hq)⟩
  · push Not at h
    exact ⟨0,I.zero_mem,fun b hb => ⟨0,by rw [h b hb, zero_mul]⟩⟩

theorem Ore.split_bottom (O : Ore K A d) (a : A) :
    ∃ (b : A) (c : K), a = O.X * b + O.C c := by
  induction a using O.induct with
  | hz => exact ⟨0,0,by simp⟩
  | hadd q z n ih =>
    obtain ⟨b,c,rfl⟩ := ih
    cases n with
    | zero => exact ⟨b,c+z,by rw [pow_zero, mul_one, add_assoc, map_add]⟩
    | succ n =>
      refine ⟨b + O.C (d.symm z) * O.X ^ n,c,?_⟩
      rw [mul_add, ← mul_assoc O.X, O.commute, RingEquiv.apply_symm_apply, mul_assoc,
        ← pow_succ', add_right_comm]

theorem Ore.lower_bound (O : Ore K A d) {b : A} {c : K} {n : ℕ}
    (ha : O.below (O.X * b + O.C c) (n+1)) : O.below b n := by
  intro i hi
  have e := ha (i+1) (by omega)
  rw [map_add, O.coeff_shift, O.c_coeff, if_neg (show i+1 ≠ 0 by omega), add_zero] at e
  exact d.injective (e.trans (map_zero _).symm)

open Polynomial in
theorem Ore.poly_eval (O : Ore K A d) (hd : ∀ x, d x = x ^ 2) (a : A) :
    ∃ p : Polynomial K, (∀ x, O.act a x = x * p.eval x) ∧ (p = 0 → a = 0) := by
  obtain ⟨n,hn⟩ := O.bounded a
  change O.below a n at hn
  induction n generalizing a with
  | zero =>
    rw [O.below_zero hn]
    exact ⟨0, fun _ => by simp, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨b,c,rfl⟩ := O.split_bottom a
    obtain ⟨p,hp,hz⟩ := ih b (O.lower_bound hn)
    refine ⟨Polynomial.X * p ^ 2 + Polynomial.C c, fun x => ?_, ?_⟩
    · rw [O.act_add, O.act_mul, O.act_x, hd, hp, O.act_c, eval_add, eval_mul, eval_X,
        eval_pow, eval_C]
      ring
    · intro e
      have hc : c = 0 := by simpa using congrArg (Polynomial.eval 0) e
      rw [hc, map_zero, add_zero] at e
      have he := hz (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left X_ne_zero))
      rw [he, hc, map_zero, mul_zero, add_zero]

open Polynomial in
theorem Ore.surj [IsAlgClosed K] (O : Ore K A d) (hd : ∀ x, d x = x ^ 2)
    {a : A} (ha : a ≠ 0) : Surjective (O.act a) := by
  obtain ⟨p,hp,hz⟩ := O.poly_eval hd a
  intro y
  have hdeg : (Polynomial.X * p - Polynomial.C y).degree ≠ 0 := by
    intro h
    have e := eq_C_of_degree_eq_zero h
    generalize (Polynomial.X * p - Polynomial.C y).coeff 0 = c at e
    have h0 : -y = c := by simpa using congrArg (Polynomial.eval 0) e
    rw [← h0, map_neg] at e
    have ep : Polynomial.X * p = 0 := (sub_eq_iff_eq_add.mp e).trans (neg_add_cancel _)
    exact ha (hz ((mul_eq_zero.mp ep).resolve_left X_ne_zero))
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hdeg
  change (Polynomial.X * p - Polynomial.C y).eval x = 0 at hx
  rw [eval_sub, eval_mul, eval_X, eval_C, sub_eq_zero] at hx
  exact ⟨x,(hp x).trans hx⟩

open Polynomial in
theorem Ore.eigen_root [IsAlgClosed K] (O : Ore K A d) (hd : ∀ x, d x = x ^ 2)
    {a : A} {n : ℕ} (h : O.topAt a (n+1)) :
    ∃ c : K, c = 0 ∧ (∃ q, a = q * O.X) ∨ c ≠ 0 ∧ O.act a c = 0 := by
  obtain ⟨b,c,rfl⟩ := O.split_bottom a
  by_cases hc : c = 0
  · obtain ⟨q,hq⟩ := O.normal b
    exact ⟨0,Or.inl ⟨rfl,q,by rw [hc, map_zero, add_zero, hq]⟩⟩
  have hb : b ≠ 0 := by
    intro e
    apply h.2
    rw [e, mul_zero, zero_add, O.c_coeff, if_neg (show n+1 ≠ 0 by omega)]
  obtain ⟨p,hp,hz⟩ := O.poly_eval hd b
  have hdeg : (Polynomial.X * p ^ 2 + Polynomial.C c).degree ≠ 0 := by
    intro he
    have e := eq_C_of_degree_eq_zero he
    generalize (Polynomial.X * p ^ 2 + Polynomial.C c).coeff 0 = z at e
    have h0 : c = z := by simpa using congrArg (Polynomial.eval 0) e
    rw [← h0] at e
    have ep : Polynomial.X * p ^ 2 = 0 := add_right_cancel (e.trans (zero_add _).symm)
    exact hb (hz (sq_eq_zero_iff.mp ((mul_eq_zero.mp ep).resolve_left X_ne_zero)))
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hdeg
  change (Polynomial.X * p ^ 2 + Polynomial.C c).eval x = 0 at hx
  rw [eval_add, eval_mul, eval_X, eval_pow, eval_C] at hx
  refine ⟨x,Or.inr ⟨fun h0 => hc (by simpa [h0] using hx), ?_⟩⟩
  rw [O.act_add, O.act_mul, O.act_x, hd, hp, O.act_c]
  linear_combination x * hx

theorem Ore.factor_linear [IsAlgClosed K] (O : Ore K A d) (hd : ∀ x, d x = x ^ 2)
    {a : A} {n : ℕ} (ha : O.topAt a (n+1)) :
    ∃ (b : A) (c : K), O.topAt b n ∧ a = b * (O.X - O.C c) := by
  obtain ⟨c,hc⟩ := O.eigen_root hd ha
  have ht : O.topAt (O.X - O.C c) 1 := by
    constructor
    · intro i hi
      rw [map_sub, O.x_top.1 i hi, O.c_coeff, if_neg (show i ≠ 0 by omega), sub_zero]
    · rw [map_sub, O.c_coeff, if_neg (show (1 : ℕ) ≠ 0 by omega), sub_zero]
      exact O.x_top.2
  have ex : ∃ b, a = b * (O.X - O.C c) := by
    rcases hc with ⟨rfl,q,hq⟩ | ⟨hn,hx⟩
    · exact ⟨q,by rw [map_zero, sub_zero, hq]⟩
    obtain ⟨b,hb⟩ := O.left_div ht a
    let r := a - b * (O.X - O.C c)
    have he : r = O.C (O.coeff 0 r) := O.below_one hb
    have hy : O.act r c = 0 := by
      unfold r
      rw [O.act_sub, hx, O.act_mul, O.act_sub, O.act_x, O.act_c, hd, sq, sub_self,
        map_zero, sub_zero]
    rw [he, O.act_c] at hy
    refine ⟨b, sub_eq_zero.mp ?_⟩
    change r = 0
    rw [he, (mul_eq_zero.mp hy).resolve_right hn, map_zero]
  obtain ⟨b,hb⟩ := ex
  have hn : b ≠ 0 := fun e => O.top_ne ha (by rw [hb,e,zero_mul])
  obtain ⟨m,hm⟩ := O.top_exists hn
  rw [hb] at ha
  have he := O.degree_unique ha (O.mul_top hm ht)
  exact ⟨b,c,by rwa [show n = m by omega],hb⟩

section Lattice
variable {M : Type} [AddCommGroup M] [Module A M] [Module R M]

def Generated (A : Type) [Ring A] [Module A M] (t : R) (v : M) : Prop :=
  ∀ w : M, ∃ n : ℕ, ∀ U : Submodule A M, (∀ j ≤ n, t ^ j • v ∈ U) → w ∈ U

theorem stable_span (B : M →+ M) (e : A ≃+* A)
    (hs : ∀ a x, B (a • x) = e a • B x) {t : R} (hl : ∀ v, B (t • v) = v)
    {v : M} (hg : Generated A t v) :
    ∃ L : Submodule A M, L.FG ∧ v ∈ L ∧ ∀ x ∈ L, B x ∈ L := by
  obtain ⟨n,hn⟩ := hg (B v)
  let w (i : Fin (n+1)) := t ^ (i : ℕ) • v
  let L := Submodule.span A (Set.range w)
  have mem (j : ℕ) (hj : j ≤ n) : t ^ j • v ∈ L :=
    Submodule.subset_span ⟨⟨j,by omega⟩,rfl⟩
  refine ⟨L,Submodule.fg_iff_exists_fin_generating_family.mpr ⟨_,w,rfl⟩,
    by simpa using mem 0 (Nat.zero_le _),?_⟩
  intro x hx
  change x ∈ Submodule.span A (Set.range w) at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨⟨j,hj⟩,rfl⟩ := h
    change B (t ^ j • v) ∈ L
    cases j with
    | zero => simpa using hn L mem
    | succ j =>
      rw [pow_succ', mul_smul, hl]
      exact mem _ (by omega)
  | zero => rw [map_zero]; exact L.zero_mem
  | add x y _ _ ix iy => rw [map_add]; exact L.add_mem ix iy
  | smul a x _ ih => rw [hs]; exact L.smul_mem _ ih

theorem eventual_zero (B : M →+ M) (e : A ≃+* A)
    (hs : ∀ a x, B (a • x) = e a • B x) {t : R} (hl : ∀ v, B (t • v) = v)
    (D : Submodule A M) (hd : ∀ x ∈ D, B x ∈ D) {v : M} (hv : v ∈ D)
    (hg : Generated A t v) (w : M) : ∃ n : ℕ, B^[n] w ∈ D := by
  obtain ⟨n,hn⟩ := hg w
  have add (k : ℕ) (x y : M) : B^[k] (x+y) = B^[k] x + B^[k] y := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply', ih, map_add]
  have smul (k : ℕ) (a : A) (x : M) : B^[k] (a • x) = twists e k a • B^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ih, hs, iterate_succ_apply']; rfl
  let U : Submodule A M := {
    carrier := {x | B^[n] x ∈ D}
    zero_mem' := by
      change B^[n] 0 ∈ D
      rw [iterate_fixed (map_zero B)]
      exact D.zero_mem
    add_mem' := fun {x y} hx hy => show B^[n] (x+y) ∈ D by
      rw [add]
      exact D.add_mem hx hy
    smul_mem' := fun a {x} hx => show B^[n] (a • x) ∈ D by
      rw [smul]
      exact D.smul_mem _ hx }
  have undo (j : ℕ) : B^[j] (t ^ j • v) = v := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, iterate_succ_apply, hl, ih]
  have stay (j : ℕ) : B^[j] v ∈ D := by
    induction j with
    | zero => exact hv
    | succ j ih => rw [iterate_succ_apply']; exact hd _ ih
  refine ⟨n,hn U ?_⟩
  intro j hj
  change B^[n] (t ^ j • v) ∈ D
  rw [← Nat.sub_add_cancel hj, iterate_add_apply, undo]
  exact stay _

variable [Module A K]

theorem Forward.fixed_vector (hf : Forward s) (hd : ReducibleByDegree A)
    (hb : Module.Baer A K) (hp : PolyAction A K) (e : A ≃+* A)
    (he : ∀ a x, s (a • x) = e a • s x)
    (h1 : ∀ x : K, x ≠ 0 → ∃ a : A, a • x = (1 : K))
    (ht : ∀ (a : A) (v : M), a ≠ 0 → a • v = 0 → v = 0)
    {t : R} (hi : Bijective (fun v : M => t • v))
    (hs : ∀ (a : A) (v : M), t • e a • v = a • t • v)
    (hg : ∀ v : M, v ≠ 0 → Generated A t v) {v : M} (hv : v ≠ 0) :
    ∃ w : M, w ≠ 0 ∧ t • w = w ∧ ∀ a : A, a • (1 : K) = 1 → a • w = w := by
  let f := invFun (fun y : M => t • y)
  have hr (y : M) : t • f y = y := rightInverse_invFun hi.2 y
  let B : M →+ M := {
    toFun := f
    map_zero' := hi.1 ((hr 0).trans (smul_zero _).symm)
    map_add' := fun x y => hi.1 (by
      change t • f (x+y) = t • (f x + f y)
      rw [hr, smul_add, hr, hr]) }
  have bl (x : M) : B (t • x) = x := leftInverse_invFun hi.1 x
  have bi : Injective B := fun x y h =>
    (hr x).symm.trans ((congrArg (t • ·) h).trans (hr y))
  have bs (a : A) (x : M) : B (a • x) = e a • B x := by
    apply hi.1
    change t • f (a • x) = t • e a • f x
    rw [hr, hs, hr]
  obtain ⟨L,hL,hm,hl⟩ := stable_span B e bs (t := t) bl (hg v hv)
  obtain ⟨g,⟨x,hx,hx0⟩,hc⟩ := hf.lattice hd hb hp e he ht B bi bs L hL ⟨v,hm,hv⟩ hl
  let D := L ⊓ LinearMap.ker g
  have stable (y : M) (hy : y ∈ D) : B y ∈ D :=
    ⟨hl y hy.1, LinearMap.mem_ker.mpr (by
      rw [hc _ hy.1, LinearMap.mem_ker.mp hy.2, map_zero])⟩
  have ker (y : M) (hy : y ∈ D) : y = 0 := by
    by_contra hy0
    obtain ⟨n,hn⟩ := eventual_zero B e bs (t := t) bl D stable hy (hg y hy0) x
    have mem (k : ℕ) : B^[k] x ∈ L := by
      induction k with
      | zero => exact hx
      | succ k ih => rw [iterate_succ_apply']; exact hl _ ih
    have back (k : ℕ) (hk : g (B^[k] x) = 0) : g x = 0 := by
      induction k with
      | zero => exact hk
      | succ k ih =>
        rw [iterate_succ_apply', hc _ (mem k)] at hk
        exact ih (s.injective (hk.trans (map_zero _).symm))
    exact hx0 (back n (LinearMap.mem_ker.mp hn.2))
  obtain ⟨a,ha⟩ := h1 (g x) hx0
  let w := a • x
  have hw : w ∈ L := L.smul_mem a hx
  have hw1 : g w = 1 := (map_smul g a x).trans ha
  have unique (z : M) (hz : z ∈ L) (hz1 : g z = 1) : z = w := by
    apply sub_eq_zero.mp
    exact ker _ ⟨L.sub_mem hz hw, LinearMap.mem_ker.mpr (by rw [map_sub, hz1, hw1, sub_self])⟩
  refine ⟨w,fun h => one_ne_zero (α := K) (by rw [← hw1, h, map_zero]),?_,?_⟩
  · have eqn := unique (B w) (hl w hw) (by rw [hc w hw, hw1, map_one])
    exact bi ((bl w).trans eqn.symm)
  · intro b h
    exact unique _ (L.smul_mem b hw) (by rw [map_smul, hw1, h])

end Lattice

section Orbits
variable {τ : A ≃+* A}

theorem Ore.reverse_normal (O : Ore A R τ) (r : R) : ∃ b, r * O.X = O.X * b := by
  induction r using O.induct with
  | hz => exact ⟨0, by simp⟩
  | hadd q a n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b + O.C (τ.symm a) * O.X ^ n,?_⟩
    rw [add_mul, hb, mul_add, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc,
      O.move_right, mul_assoc]

theorem Ore.var_cases (O : Ore A R τ) (I : MaxIdeal R) :
    (∀ v : R ⧸ I.1, O.X • v = 0) ∨ Bijective (fun v : R ⧸ I.1 => O.X • v) := by
  by_cases h : ∀ v : R ⧸ I.1, O.X • v = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨v,hv⟩ := h
  right
  constructor
  · intro x y hxy
    change O.X • x = O.X • y at hxy
    by_contra hn
    obtain ⟨r,hr⟩ := cyclic (I := I) (sub_ne_zero.mpr hn) v
    obtain ⟨a,ha⟩ := O.normal r
    apply hv
    rw [← hr, ← mul_smul, ha, mul_smul, smul_sub, hxy, sub_self, smul_zero]
  · intro y
    obtain ⟨r,hr⟩ := cyclic (I := I) hv y
    obtain ⟨a,ha⟩ := O.reverse_normal r
    exact ⟨a • v,by rw [← mul_smul, ha, mul_smul] at hr; exact hr⟩

theorem Ore.generated (O : Ore A R τ) {I : MaxIdeal R} {v : R ⧸ I.1}
    (hv : v ≠ 0) :
    letI := Module.compHom (R ⧸ I.1) O.C
    Generated A O.X v := by
  let := Module.compHom (R ⧸ I.1) O.C
  change Generated A O.X v
  intro w
  obtain ⟨r,rfl⟩ := cyclic (I := I) hv w
  induction r using O.induct with
  | hz => exact ⟨0,fun U _ => by rw [zero_smul]; exact U.zero_mem⟩
  | hadd q a n ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+n,fun U hU => ?_⟩
    rw [add_smul,mul_smul]
    exact U.add_mem (hm U fun j hj => hU j (by omega)) (U.smul_mem a (hU n (by omega)))

theorem Ore.when_zero (O : Ore A R τ) {I : MaxIdeal R}
    (h : ∀ w : R ⧸ I.1, O.X • w = 0) {v : R ⧸ I.1} (hv : v ≠ 0) (w : R ⧸ I.1) :
    ∃ a, O.C a • v = w := by
  obtain ⟨r,rfl⟩ := cyclic (I := I) hv w
  induction r using O.induct with
  | hz => exact ⟨0,by simp⟩
  | hadd q c n ih =>
    obtain ⟨a,ha⟩ := ih
    cases n with
    | zero => exact ⟨a+c,by rw [map_add, add_smul, ha, add_smul, pow_zero, mul_one]⟩
    | succ n => exact ⟨a,by rw [ha, add_smul, pow_succ', mul_smul, mul_smul,
        h, smul_zero, add_zero]⟩

theorem Ore.some_relation (O : Ore K A d) {M : Type} [AddCommGroup M] [Module R M]
    (f : A →+* R) {v : M} (h : f O.X • v = 0 ∨ ∃ a, f a • f O.X • v = v) :
    ∃ a, f a • v = 0 ∧ a ≠ 0 := by
  rcases h with h | ⟨a,h⟩
  · exact ⟨O.X,h,O.top_ne O.x_top⟩
  refine ⟨a * O.X - 1,by rw [map_sub, map_mul, map_one, sub_smul, mul_smul,
    h, one_smul, sub_self],?_⟩
  intro he
  have hz : O.coeff 0 (a * O.X) = 0 := by
    clear h he
    induction a using O.induct with
    | hz => simp
    | hadd q c n ih =>
      rw [add_mul, map_add, ih, mul_assoc, ← pow_succ, O.mono, if_neg (show 0 ≠ n+1 by omega), zero_add]
  rw [sub_eq_zero.mp he, O.unit_coeff, if_pos rfl] at hz
  exact one_ne_zero hz

theorem Plane.eigen_torsion [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (P : Plane K A R d u) {I : MaxIdeal R} {v : R ⧸ I.1} (hv : v ≠ 0)
    {a : A} (ha : a ≠ 0) (hz : P.outer.C a • v = 0) :
    ∃ w : R ⧸ I.1, w ≠ 0 ∧ (P.F • w = 0 ∨ P.F • w = w) := by
  obtain ⟨n,hn⟩ := P.axis.top_exists ha
  clear ha
  induction n generalizing a v with
  | zero =>
    have h : P.axis.C (P.axis.coeff 0 a)⁻¹ * a = 1 := by
      calc
        _ = P.axis.C (P.axis.coeff 0 a)⁻¹ * P.axis.C (P.axis.coeff 0 a) :=
          congrArg (P.axis.C (P.axis.coeff 0 a)⁻¹ * ·) (P.axis.below_one hn.1)
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hn.2, map_one]
    exact (hv (by
      calc
        v = P.outer.C 1 • v := by rw [map_one,one_smul]
        _ = 0 := by rw [← h,map_mul,mul_smul,hz,smul_zero])).elim
  | succ n ih =>
    obtain ⟨b,c,hb,he⟩ := P.axis.factor_linear hd hn
    rw [he, map_mul, mul_smul] at hz
    by_cases h : P.outer.C (P.axis.X - P.axis.C c) • v = 0
    · rw [map_sub, sub_smul, sub_eq_zero] at h
      by_cases hc : c = 0
      · exact ⟨v,hv,Or.inl (by simpa [hc,Plane.F] using h)⟩
      let w := P.outer.C (P.axis.C c⁻¹) • v
      have wn : w ≠ 0 := by
        intro e
        apply hv
        calc
          v = P.outer.C (P.axis.C c) • w := by
            unfold w
            rw [← mul_smul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, one_smul]
          _ = 0 := by rw [e,smul_zero]
      refine ⟨w,wn,Or.inr ?_⟩
      unfold w Plane.F
      rw [← mul_smul, ← map_mul, P.axis.commute, map_mul, mul_smul, h, ← mul_smul,
        ← map_mul, ← map_mul, hd, sq, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    · apply ih (v := P.outer.C (P.axis.X - P.axis.C c) • v) (a := b) <;> assumption

end Orbits

theorem Ore.poly_action (O : Ore K A d) (hd : ∀ x, d x = x ^ 2) :
    letI := Module.compHom K O.act
    PolyAction A K := by
  let := Module.compHom K O.act
  change PolyAction A K
  intro n a i
  change ∃ q : MvPolynomial (Fin n) K, ∀ x : Fin n → K,
    O.act a (x i) = MvPolynomial.eval x q
  have pow (m : ℕ) : ∃ q : MvPolynomial (Fin n) K, ∀ x : Fin n → K,
      twists d m (x i) = MvPolynomial.eval x q := by
    induction m with
    | zero => exact ⟨MvPolynomial.X i, fun x => (MvPolynomial.eval_X (f := x) i).symm⟩
    | succ m ih =>
      obtain ⟨q,hq⟩ := ih
      refine ⟨q ^ 2, fun x => ?_⟩
      change d (twists d m (x i)) = _
      rw [hd, hq, map_pow]
  induction a using O.induct with
  | hz => exact ⟨0,fun _ => by simp⟩
  | hadd b c m ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := pow m
    refine ⟨p + MvPolynomial.C c * q, fun x => ?_⟩
    rw [O.act_add, hp, O.act_mul, O.act_c, O.act_pow, hq,
      map_add, map_mul, MvPolynomial.eval_C]

theorem Plane.free_axis [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (hs : Forward s) (P : Plane K A R d s.symm) {I : MaxIdeal R} {v : R ⧸ I.1}
    (hv : v ≠ 0) (hi : Bijective (fun x : R ⧸ I.1 => P.outer.X • x))
    (ht : ∀ a : A, ∀ y : R ⧸ I.1, a ≠ 0 → P.outer.C a • y = 0 → y = 0) :
    ∃ w : R ⧸ I.1, w ≠ 0 ∧ P.F • w = w := by
  let := Module.compHom (R ⧸ I.1) P.outer.C
  let := Module.compHom K P.axis.act
  have hb : Module.Baer A K :=
    baer_of_division P.axis.principal (fun _ h => P.axis.surj hd h)
  have he (a : A) (x : K) : s (a • x) = P.lift.symm a • s x := by
    have hc (x : K) : s.symm (d x) = d (s.symm x) := by rw [hd, hd, map_pow]
    have h := P.act_lift hc (P.lift.symm a) (s x)
    rw [RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] at h
    exact (congrArg s h).trans (RingEquiv.apply_symm_apply _ _)
  have one (x : K) (hx : x ≠ 0) : ∃ a : A, a • x = (1 : K) :=
    ⟨P.axis.C x⁻¹,(P.axis.act_c _ _).trans (inv_mul_cancel₀ hx)⟩
  have semi (a : A) (y : R ⧸ I.1) :
      P.outer.X • P.lift.symm a • y = a • P.outer.X • y := by
    change P.outer.X • P.outer.C (P.lift.symm a) • y = P.outer.C a • P.outer.X • y
    rw [← mul_smul, ← P.outer.move_right, mul_smul]
  obtain ⟨w,hw,_,h⟩ := hs.fixed_vector P.axis.right_reduction hb
    (P.axis.poly_action hd) P.lift.symm he one ht (t := P.outer.X) hi semi
    (fun _ hz => P.outer.generated (I := I) hz) hv
  exact ⟨w,hw,h P.axis.X ((P.axis.act_x _).trans (map_one _))⟩

theorem Plane.eigen [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (hs : Forward s) (P : Plane K A R d s.symm) (I : MaxIdeal R) :
    ∃ w : R ⧸ I.1, w ≠ 0 ∧ (P.F • w = 0 ∨ P.F • w = w) := by
  have simple : IsSimpleModule R (R ⧸ I.1) := isSimpleModule_iff_isCoatom.mpr I.2
  let : Nontrivial (R ⧸ I.1) := (isSimpleModule_iff_toSpanSingleton_surjective.mp simple).1
  obtain ⟨v,hv⟩ := exists_ne (0 : R ⧸ I.1)
  rcases P.outer.var_cases I with h | hi
  · have rel : P.outer.C P.axis.X • v = 0 ∨
        ∃ a, P.outer.C a • P.outer.C P.axis.X • v = v :=
      or_iff_not_imp_left.mpr (fun hn => P.outer.when_zero (I := I) h hn v)
    obtain ⟨a,ha,hne⟩ := P.axis.some_relation P.outer.C rel
    exact P.eigen_torsion hd (I := I) hv hne ha
  · by_cases ht : ∀ a : A, ∀ y : R ⧸ I.1, a ≠ 0 → P.outer.C a • y = 0 → y = 0
    · obtain ⟨w,hw,hf⟩ := P.free_axis hd hs (I := I) hv hi ht
      exact ⟨w,hw,Or.inr hf⟩
    push Not at ht
    obtain ⟨a,y,hne,ha,hy⟩ := ht
    exact P.eigen_torsion hd (I := I) hy hne ha

theorem Plane.F_scalar (P : Plane K A R d u) (z : K) :
    P.F * P.outer.C (P.axis.C z) = P.outer.C (P.axis.C (d z)) * P.F := by
  rw [Plane.F, ← map_mul, P.axis.commute, map_mul]

theorem Plane.F_tsum (P : Plane K A R d u) {I : MaxIdeal R} {v : R ⧸ I.1}
    (a : ℕ → K) (n : ℕ) :
    P.F • P.tsum a n • v = P.tsum (fun i => d (a i)) n • P.F • v := by
  suffices P.F * P.tsum a n = P.tsum (fun i => d (a i)) n * P.F by
    rw [← mul_smul, this, mul_smul]
  unfold Plane.tsum
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, P.F_scalar, mul_assoc, (P.commute.pow_right i).eq, mul_assoc]

theorem Plane.F_zero (P : Plane K A R d u) {I : MaxIdeal R} {v : R ⧸ I.1}
    (hv : v ≠ 0) (h : P.F • v = 0) (w : R ⧸ I.1) : P.F • w = 0 := by
  obtain ⟨r,rfl⟩ := cyclic (I := I) hv w
  obtain ⟨a,n,ha⟩ := P.reduce_both false r
  rw [ha I v h, P.F_tsum (I := I), h, smul_zero]

theorem Plane.K_generated (P : Plane K A R d u) {I : MaxIdeal R} {v : R ⧸ I.1}
    (hv : v ≠ 0) (h : P.F • v = 0) :
    letI := Module.compHom (R ⧸ I.1) (P.outer.C.comp P.axis.C)
    Generated K P.outer.X v := by
  let := Module.compHom (R ⧸ I.1) (P.outer.C.comp P.axis.C)
  change Generated K P.outer.X v
  intro w
  obtain ⟨r,rfl⟩ := cyclic (I := I) hv w
  obtain ⟨a,n,ha⟩ := P.reduce_both false r
  refine ⟨n,fun U hU => ?_⟩
  rw [ha I v h, Plane.tsum, Finset.sum_smul]
  apply U.sum_mem
  intro i hi
  rw [mul_smul]
  exact U.smul_mem (a i) (hU i (Finset.mem_range.mp hi).le)

theorem Plane.K_fixed (hs : Forward s) (P : Plane K A R d s.symm) {I : MaxIdeal R}
    {v : R ⧸ I.1} (hv : v ≠ 0) (h : P.F • v = 0)
    (hi : Bijective (fun x : R ⧸ I.1 => P.outer.X • x)) :
    ∃ w : R ⧸ I.1, w ≠ 0 ∧ P.F • w = 0 ∧ P.outer.X • w = w := by
  let := Module.compHom (R ⧸ I.1) (P.outer.C.comp P.axis.C)
  have hb : Module.Baer K K := by
    intro J g
    by_cases hj : (1 : K) ∈ J
    · refine ⟨LinearMap.toSpanSingleton K K (g ⟨1,hj⟩), ?_⟩
      intro x hx
      have eqn : (⟨x,hx⟩ : J) = x • (⟨1,hj⟩ : J) := Subtype.ext (mul_one x).symm
      rw [eqn, map_smul, LinearMap.toSpanSingleton_apply]
    · refine ⟨0, ?_⟩
      intro x hx
      have hz : x = 0 := by
        by_contra hn
        exact hj (by simpa [smul_eq_mul,hn] using J.smul_mem x⁻¹ hx)
      rw [show (⟨x,hx⟩ : J) = 0 from Subtype.ext hz, map_zero]; rfl
  have hp : PolyAction K K := by
    intro n a i
    exact ⟨MvPolynomial.C a * MvPolynomial.X i,fun x => by
      rw [map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,smul_eq_mul]⟩
  have semi (a : K) (y : R ⧸ I.1) : P.outer.X • s a • y = a • P.outer.X • y := by
    change P.outer.X • P.outer.C (P.axis.C (s a)) • y =
      P.outer.C (P.axis.C a) • P.outer.X • y
    rw [← mul_smul, P.outer.commute, P.scalar, RingEquiv.symm_apply_apply, mul_smul]
  have ht (a : K) (y : R ⧸ I.1) (ha : a ≠ 0) (hy : a • y = 0) : y = 0 := by
    calc
      y = a⁻¹ • a • y := by rw [← mul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = 0 := by rw [hy,smul_zero]
  have hz := P.F_zero (I := I) hv h
  obtain ⟨w,hw,hw',_⟩ := hs.fixed_vector (field_reduction K) hb hp s
    (fun a x => map_mul s a x) (fun x hx => ⟨x⁻¹,inv_mul_cancel₀ hx⟩) ht
    (t := P.outer.X) hi semi (fun y hy => P.K_generated (I := I) hy (hz y)) hv
  exact ⟨w,hw,hz w,hw'⟩

section Encoding
variable {T : Type} [Ring T]

def Ore.pack (O : Ore K T u) (a : ℕ → K) (n : ℕ) :=
  ∑ j ∈ Finset.range n, O.C (a j) * O.X ^ j

theorem Ore.pack_coeff (O : Ore K T u) (a : ℕ → K) (n i : ℕ) :
    O.coeff i (O.pack a n) = if i < n then a i else 0 := by
  simp only [Ore.pack, map_sum, O.mono, Finset.sum_ite_eq, Finset.mem_range]

theorem Ore.pack_self (O : Ore K T u) {r : T} {n : ℕ} (h : O.below r n) :
    O.pack (fun j => O.coeff j r) n = r := by
  apply O.ext
  intro i
  rw [O.pack_coeff]
  split_ifs with e
  · rfl
  · exact (h i (by omega)).symm

structure Horizontal (P : Plane K A R d u) (O : Ore K T u) where
  f : T →+* R
  sc : ∀ z, f (O.C z) = P.outer.C (P.axis.C z)
  var : f O.X = P.outer.X

theorem horizontal_exists (P : Plane K A R d u) (O : Ore K T u) :
    Nonempty (Horizontal P O) := by
  have h (z : K) : P.outer.X * (P.outer.C.comp P.axis.C) z =
      (P.outer.C.comp P.axis.C) (u z) * P.outer.X := by
    rw [RingHom.comp_apply, RingHom.comp_apply, P.outer.commute, P.scalar]
  obtain ⟨f,hc,hx⟩ := O.lift_exists (P.outer.C.comp P.axis.C) P.outer.X h
  exact ⟨⟨f,hc,hx⟩⟩

variable {P : Plane K A R d u} {O : Ore K T u}

theorem Horizontal.apply_pack (H : Horizontal P O) (a : ℕ → K) (n : ℕ) :
    H.f (O.pack a n) = P.tsum a n := by
  simp only [Ore.pack, Plane.tsum, map_sum, map_mul, map_pow, H.sc, H.var]

structure Witness (H : Horizontal P O) {I : MaxIdeal R} (v : R ⧸ I.1) (a : T) (n : ℕ) : Prop where
  bound : O.below a (n+1)
  monic : O.coeff n a = 1
  kill : H.f a • v = 0
  min : ∀ b, H.f b • v = 0 → O.below b n → b = 0
  fixed : ∀ i, d (O.coeff i a) = O.coeff i a

theorem Horizontal.long (H : Horizontal P O) {I : MaxIdeal R} {v : R ⧸ I.1}
    (h : P.F • v = v) :
    ∃ n a, Witness H (I := I) v a n := by
  have rel : H.f O.X • v = 0 ∨ ∃ a, H.f a • H.f O.X • v = v := by
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨r,hr⟩ := cyclic (I := I) hn v
    obtain ⟨c,k,hc⟩ := P.reduce_both true r
    refine ⟨O.pack c k,?_⟩
    rw [H.apply_pack, ← hc I (H.f O.X • v) ?_]
    · exact hr
    · rw [H.var, ← mul_smul, P.commute.eq, mul_smul, h]; rfl
  obtain ⟨n,b,hb,ht,hm⟩ := O.minimal (fun a => H.f a • v = 0) (O.some_relation H.f rel)
  let a := O.C (O.coeff n b)⁻¹ * b
  have bound : O.below a (n+1) := by
    intro i hi
    unfold a
    rw [O.coeff_left, ht.1 i hi, mul_zero]
  have monic : O.coeff n a = 1 := by
    unfold a
    rw [O.coeff_left, inv_mul_cancel₀ ht.2]
  have kill : H.f a • v = 0 := by
    unfold a
    rw [map_mul, mul_smul, hb, smul_zero]
  refine ⟨n,a,bound,monic,kill,hm,?_⟩
  let c (j : ℕ) := O.coeff j a
  let z := O.pack (fun j => d (c j)) (n+1)
  have hz (i : ℕ) : O.coeff i z = d (O.coeff i a) := by
    unfold z c
    rw [O.pack_coeff]
    split_ifs with hi
    · rfl
    · rw [bound i (by omega), map_zero]
  have e : z - a = 0 := by
    apply hm
    · have he : H.f (O.pack c (n+1)) • v = 0 := by
        rw [show O.pack c (n+1) = a from O.pack_self bound, kill]
      rw [H.apply_pack] at he
      unfold z
      rw [map_sub, sub_smul, kill, sub_zero, H.apply_pack]
      have hh := P.F_tsum (I := I) (v := v) c (n+1)
      rw [he, smul_zero, h] at hh
      exact hh.symm
    · intro i hi
      rw [map_sub, hz]
      by_cases e : i = n
      · rw [e, monic, map_one, sub_self]
      · rw [bound i (by omega), map_zero, sub_zero]
  intro i
  exact (hz i).symm.trans (congrArg (O.coeff i) (sub_eq_zero.mp e))

theorem Horizontal.short (H : Horizontal P O) {I : MaxIdeal R} {v : R ⧸ I.1}
    (hv : v ≠ 0) (h : P.outer.X • v = 0 ∨ P.outer.X • v = v) :
    ∃ n a, Witness H (I := I) v a n := by
  have ex : ∃ c : K, d c = c ∧ P.outer.X • v = H.f (O.C c) • v := by
    rcases h with h | h
    · exact ⟨0,map_zero d,by simp [h]⟩
    · exact ⟨1,map_one d,by simp [h]⟩
  obtain ⟨c,hc,he⟩ := ex
  refine ⟨1,O.X - O.C c,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [map_sub, O.x_top.1 _ hi, O.c_coeff, if_neg (show i ≠ 0 by omega), sub_zero]
  · have hx := O.mono 1 1 1
    rw [map_one, pow_one, one_mul, if_pos rfl] at hx
    rw [map_sub, hx, O.c_coeff, if_neg (show (1 : ℕ) ≠ 0 by omega), sub_zero]
  · rw [map_sub, H.var, sub_smul, he, sub_self]
  · intro b hb hlo
    have eqn := O.below_one hlo
    by_cases hz : O.coeff 0 b = 0
    · exact eqn.trans (by rw [hz,map_zero])
    apply False.elim
    apply hv
    have h1 : O.C (O.coeff 0 b)⁻¹ * b = 1 := by
      calc
        _ = O.C (O.coeff 0 b)⁻¹ * O.C (O.coeff 0 b) :=
          congrArg (O.C (O.coeff 0 b)⁻¹ * ·) eqn
        _ = _ := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
    calc
      v = H.f 1 • v := by rw [map_one, one_smul]
      _ = 0 := by rw [← h1, map_mul, mul_smul, hb, smul_zero]
  · intro i
    have hx := O.mono i 1 1
    rw [map_one, pow_one, one_mul] at hx
    rw [map_sub, hx, O.c_coeff, map_sub]
    split_ifs <;> simp [hc]

theorem Horizontal.encode (H : Horizontal P O) (hd : ∀ x, d x = x ^ 2)
    {I : MaxIdeal R} {v : R ⧸ I.1} {b : Bool} (hv : v ≠ 0)
    (h : P.F • v = if b then v else 0) {n : ℕ} {a : T}
    (w : Witness H (I := I) v a n) : ∃ k, P.hasCode I k := by
  classical
  let bits := List.ofFn (fun i : Fin n => decide (O.coeff (i : ℕ) a = 1))
  have len : bits.length = n := List.length_ofFn
  have bit (j : ℕ) (hj : j < n) :
      H.f (O.C (O.coeff j a)) * H.f O.X ^ j =
        if bits[j]?.getD false then P.outer.X ^ j else 0 := by
    have hs : O.coeff j a * (O.coeff j a - 1) = 0 := by
      rw [mul_sub_one, ← sq, ← hd, w.fixed, sub_self]
    have hj' : j < bits.length := by rwa [len]
    rw [List.getElem?_eq_getElem hj', H.var]
    rcases mul_eq_zero.mp hs with z | z
    · simp [bits,z]
    · simp [bits,sub_eq_zero.mp z]
  have rep : H.f a = P.outer.X ^ bits.length +
      ∑ j ∈ Finset.range bits.length, if bits[j]?.getD false then P.outer.X ^ j else 0 := by
    have eqn := congrArg H.f (O.pack_self w.bound)
    simp only [Ore.pack, Finset.sum_range_succ, map_add, map_sum, w.monic, map_one,
      one_mul] at eqn
    rw [map_pow, H.var, add_comm] at eqn
    rw [len, ← eqn]
    apply congrArg (P.outer.X ^ n + ·)
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, map_pow]
    exact bit j (Finset.mem_range.mp hj)
  refine ⟨(b,bits),v,hv,h,?_⟩
  intro c m
  change P.tsum c m • v = 0 ↔ ∃ r : R, P.tsum c m =
    r * (P.outer.X ^ bits.length +
      ∑ j ∈ Finset.range bits.length, if bits[j]?.getD false then P.outer.X ^ j else 0)
  rw [← rep, ← H.apply_pack]
  constructor
  · intro he
    obtain ⟨q,hq⟩ := O.left_div (a := a) (n := n)
      ⟨w.bound,fun hz => one_ne_zero (w.monic.symm.trans hz)⟩ (O.pack c m)
    have eqn := w.min (O.pack c m - q*a) (by
      rw [map_sub, sub_smul, he, map_mul, mul_smul, w.kill, smul_zero, sub_zero]) hq
    exact ⟨H.f q,by rw [sub_eq_zero.mp eqn, map_mul]⟩
  · rintro ⟨r,hr⟩
    rw [hr, mul_smul, w.kill, smul_zero]

end Encoding

theorem can_code [CharP K 2] [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (hs : Forward s) (P : Plane K A R d s.symm) (I : MaxIdeal R) :
    ∃ k, P.hasCode I k := by
  obtain ⟨T,t,⟨O⟩⟩ := ore_exists s.symm
  obtain ⟨H⟩ := horizontal_exists P O
  obtain ⟨v,hv,hz | hf⟩ := P.eigen hd hs I
  · obtain ⟨w,hw,hw0,ht⟩ : ∃ w : R ⧸ I.1, w ≠ 0 ∧ P.F • w = 0 ∧
        (P.outer.X • w = 0 ∨ P.outer.X • w = w) := by
      rcases P.outer.var_cases I with h | hi
      · exact ⟨v,hv,hz,Or.inl (h v)⟩
      obtain ⟨w,hw,hw0,hwt⟩ := P.K_fixed hs (I := I) hv hz hi
      exact ⟨w,hw,hw0,Or.inr hwt⟩
    obtain ⟨n,a,ha⟩ := H.short (I := I) hw ht
    exact H.encode hd (I := I) (b := false) hw hw0 ha
  · obtain ⟨n,a,ha⟩ := H.long (I := I) hf
    exact H.encode hd (I := I) (b := true) hv hf ha

theorem plane_noeth (P : Plane K A R d u) : IsNoetherianRing R := by
  let : IsNoetherianRing A := ore_noeth P.axis
  exact ore_noeth P.outer

theorem small_side [CharP K 2] [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (hs : Forward s) (P : Plane K A R d s.symm) : Countable (Quot (SameSimple R)) := by
  choose f hf using can_code hd hs P
  have inj : Injective (fun q : Quot (SameSimple R) => f q.out) := by
    intro a b hab
    change f a.out = f b.out at hab
    have h : SameSimple R a.out b.out := same_code P (hf a.out) (hab.symm ▸ hf b.out)
    exact a.out_eq.symm.trans ((Quot.sound h).trans b.out_eq)
  exact inj.countable

theorem same_of_eq {I J : MaxIdeal R}
    (he : Quot.mk (SameSimple R) I = Quot.mk (SameSimple R) J) : SameSimple R I J := by
  have h : Equivalence (SameSimple R) := by
    refine ⟨fun _ => ⟨LinearEquiv.refl R _⟩, ?_, ?_⟩
    · rintro _ _ ⟨e⟩
      exact ⟨e.symm⟩
    · rintro _ _ _ ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩
  exact h.eqvGen_iff.mp (Quot.eqvGen_exact he)

theorem big_side [CharP K 2] [IsAlgClosed K] (hd : ∀ x, d x = x ^ 2)
    (L : Family d.symm s) (P : Plane K A R d.symm s) :
    Uncountable (Quot (SameSimple R)) := by
  choose c hc using L.inhabited
  choose I hI using fun i => realize P (L.nz (hc i))
  suffices Injective (fun i => Quot.mk (SameSimple R) (I i)) from this.uncountable
  intro i j hij
  obtain ⟨e⟩ := same_of_eq hij
  obtain ⟨v, hv, he⟩ := hI i
  obtain ⟨w, hw, hf⟩ := hI j
  have he' : P.rel (c i) • e v = e v := by rw [← e.map_smul, he]
  obtain ⟨_, h, _, ha, eqn⟩ := intertwine L P (hc i) (e.map_ne_zero_iff.mpr hv) hw
    he' hf (no_ann hd L P (hc j) (I := I j) hw hf)
  exact distinct hd L P h (hc j) ha eqn

end SkewExample
end

open SkewExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513412.main) := by
  intro h
  obtain ⟨K, k, p, ac, d, s, hd, hs, ⟨L⟩⟩ := field_exists
  have hc : ∀ x, d (s.symm x) = s.symm (d x) := by
    intro x
    rw [hd, hd, map_pow]
  obtain ⟨A, R, a, r, ⟨P⟩, ⟨Q⟩⟩ := plane_exists d s.symm hc
  have hle := Cardinal.mk_le_aleph0_iff.mpr (small_side hd hs P)
  have hgt := Cardinal.aleph0_lt_mk_iff.mpr (big_side hd L Q)
  rw [h R (plane_noeth P) (plane_noeth Q)] at hle
  exact (not_lt_of_ge hle) hgt
