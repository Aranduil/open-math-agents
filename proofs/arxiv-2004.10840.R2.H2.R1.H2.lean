import OMAReductions.R_arxiv_2004_10840_R2_H2_R1

/-!
Enumerating and thinning closed splitting bodies in Cantor space.

We use the finite splitting requirements of the parent reduction, but split
each stage by a clopen partition. Removing a sufficiently small cylinder
about one point preserves all requirements. By repeating this finitely
often, the removed part can itself be made to satisfy every requirement.
The resulting binary construction avoids any set of size below the continuum.
-/

open Set Filter

namespace SplittingBodies

private abbrev X := ℕ → Bool
private abbrev Date := (Cardinal.mk X).ord.ToType
private abbrev Mark := List Bool × ℕ

private def gate (s : List Bool) : Set X :=
  {x | List.ofFn (fun i : Fin s.length => x i.val) = s}

private def Covers (K : Set X) (w : Mark) : Prop :=
  ∀ n ≥ w.2, ∀ b : Bool, ∃ x ∈ K ∩ gate w.1, x n = b

private def Body (K : Set X) : Prop :=
  IsClosed K ∧ K.Nonempty ∧ ∀ s, (K ∩ gate s).Nonempty → ∃ k, Covers K (s, k)

private def Valid (K : Set X) (m : Finset Mark) : Prop :=
  ∀ w ∈ m, Covers K w

private lemma gate_clopen (s : List Bool) : IsClopen (gate s) := by
  let f : X → Fin s.length → Bool := fun x i => x i.val
  have hf : Continuous f := continuous_pi fun i => continuous_apply i.val
  exact (isClopen_discrete {b : Fin s.length → Bool | List.ofFn b = s}).preimage hf

private lemma bit_clopen (n : ℕ) (b : Bool) : IsClopen {x : X | x n = b} :=
  (isClopen_discrete {b}).preimage (continuous_apply n)

private lemma cyl_clopen (x : X) (n : ℕ) : IsClopen (PiNat.cylinder x n) := by
  let f : X → Fin n → Bool := fun y i => y i.val
  have hf : Continuous f := continuous_pi fun i => continuous_apply i.val
  have e : PiNat.cylinder x n = f ⁻¹' {f x} := by
    ext y
    exact ⟨fun h => funext fun i => h i.val i.isLt, fun h i hi =>
      congrFun (show f y = f x from h) ⟨i, hi⟩⟩
  rw [e]
  exact (isClopen_discrete _).preimage hf

private lemma local_split {K U : Set X} (hk : Body K) (hu : IsOpen U)
    (hne : (K ∩ U).Nonempty) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ b : Bool, ∃ y ∈ K ∩ U, y n = b := by
  obtain ⟨x, hx, hxu⟩ := hne
  obtain ⟨_, ⟨z, n, rfl⟩, hv, hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hxu hu
  let s := List.ofFn (fun i : Fin n => x i.val)
  have he : List.ofFn (fun i : Fin s.length => x i.val) = s := by simp [s]
  have sub : gate s ⊆ U := by
    intro y hy
    apply hs
    intro i hi
    have h : List.ofFn (fun j : Fin s.length => y j.val) = s := hy
    have eq := List.ofFn_injective (h.trans he.symm)
    exact (congrFun eq ⟨i, by simpa [s] using hi⟩).trans (hv i hi)
  obtain ⟨k, h⟩ := hk.2.2 s ⟨x, hx, he⟩
  refine ⟨k, fun j hj b => ?_⟩
  obtain ⟨y, ⟨hy, hys⟩, hb⟩ := h j hj b
  exact ⟨y, ⟨hy, sub hys⟩, hb⟩

private lemma body_inter {K U : Set X} (hk : Body K) (hu : IsClopen U)
    (hne : (K ∩ U).Nonempty) : Body (K ∩ U) := by
  refine ⟨hk.1.inter hu.isClosed, hne, ?_⟩
  rintro s ⟨x, ⟨hx, hxu⟩, hxs⟩
  obtain ⟨k, h⟩ := local_split hk (hu.isOpen.inter (gate_clopen s).isOpen)
    ⟨x, hx, hxu, hxs⟩
  refine ⟨k, fun n hn b => ?_⟩
  obtain ⟨y, ⟨hy, yu, ys⟩, hb⟩ := h n hn b
  exact ⟨y, ⟨⟨hy, yu⟩, ys⟩, hb⟩

private lemma still_hits {K U : Set X} (hk : Body K) (hu : IsOpen U)
    (hne : (K ∩ U).Nonempty) (x : X) :
    ∀ᶠ N : ℕ in atTop, ((K \ PiNat.cylinder x N) ∩ U).Nonempty := by
  obtain ⟨k, h⟩ := local_split hk hu hne
  obtain ⟨y, ⟨hy, yu⟩, he⟩ := h k le_rfl (!(x k))
  filter_upwards [eventually_gt_atTop k] with N hN
  exact ⟨y, ⟨hy, fun hh => (Bool.not_eq_self _).mp (he.symm.trans (hh k hN))⟩, yu⟩

/-- Protect the tail by keeping an open patch opposite to x at one fixed
coordinate. Only finitely many earlier coordinates need individual witnesses. -/
private lemma still_covers {K : Set X} (hk : Body K) {w : Mark}
    (hw : Covers K w) (x : X) :
    ∀ᶠ N : ℕ in atTop, Covers (K \ PiNat.cylinder x N) w := by
  obtain ⟨y, ⟨hy, ys⟩, he⟩ := hw w.2 le_rfl (!(x w.2))
  have op := (gate_clopen w.1).isOpen
  obtain ⟨k, h⟩ := local_split hk (op.inter (bit_clopen w.2 (!(x w.2))).isOpen)
    ⟨y, hy, ys, he⟩
  have early : ∀ᶠ N : ℕ in atTop, ∀ n : Fin k, ∀ b : Bool, w.2 ≤ n.val →
      ∃ z ∈ (K \ PiNat.cylinder x N) ∩ gate w.1, z n.val = b := by
    refine eventually_all.mpr fun n => eventually_all.mpr fun b => ?_
    by_cases hn : w.2 ≤ n.val
    · obtain ⟨z, ⟨hz, zs⟩, ze⟩ := hw n.val hn b
      filter_upwards [still_hits hk (op.inter (bit_clopen n.val b).isOpen)
        ⟨z, hz, zs, ze⟩ x] with N hN
      obtain ⟨v, hv, vs, vb⟩ := hN
      exact fun _ => ⟨v, ⟨hv, vs⟩, vb⟩
    · exact Eventually.of_forall fun _ h' => (hn h').elim
  filter_upwards [eventually_gt_atTop w.2, early] with N hn hearly
  intro n hn' b
  by_cases hl : n < k
  · exact hearly ⟨n, hl⟩ b hn'
  obtain ⟨z, ⟨hz, zs, ze⟩, zb⟩ := h n (le_of_not_gt hl) b
  have hz' : z w.2 = !(x w.2) := ze
  exact ⟨z, ⟨⟨hz, fun hh => (Bool.not_eq_self _).mp (hz'.symm.trans (hh w.2 hn))⟩, zs⟩, zb⟩

private lemma trim {K : Set X} {m : Finset Mark} (hk : Body K) (hv : Valid K m)
    (x : X) : ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ Body (K \ U) ∧ Valid (K \ U) m := by
  have good : ∀ᶠ N : ℕ in atTop, Valid (K \ PiNat.cylinder x N) m :=
    (eventually_all_finset m).mpr fun w hw => still_covers hk (hv w hw) x
  obtain ⟨N, hN, hn⟩ := (good.and (still_hits hk isOpen_univ
    (by simpa using hk.2.1) x)).exists
  exact ⟨_, cyl_clopen x N, PiNat.self_mem_cylinder x N,
    body_inter hk (cyl_clopen x N).compl (hn.mono inter_subset_left), hN⟩

/-- Cut off a clopen set meeting finitely many targets, leaving all marks
valid in the remainder. The targets need only be forced by the marks. -/
private lemma collect {ι : Type} {K : Set X} {m : Finset Mark} (hk : Body K)
    (hv : Valid K m) (F : Finset ι) (U : ι → Set X)
    (hit : ∀ i ∈ F, ∀ L, Valid L m → (L ∩ U i).Nonempty) :
    ∃ D : Set X, IsClopen D ∧ Body (K \ D) ∧ Valid (K \ D) m ∧
      ∀ i ∈ F, ((K ∩ D) ∩ U i).Nonempty := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, isClopen_empty, by simpa, by simpa, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨D, hd, hkd, hvd, hD⟩ := ih fun j hj => hit j (Finset.mem_insert_of_mem hj)
    obtain ⟨x, hx, hxi⟩ := hit i (Finset.mem_insert_self ..) _ hvd
    obtain ⟨V, ho, hxv, hkv, hvv⟩ := trim hkd hvd x
    have eq : K \ (D ∪ V) = (K \ D) \ V := by ext; simp [and_assoc]
    refine ⟨D ∪ V, hd.union ho, eq.symm ▸ hkv, eq.symm ▸ hvv, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨x, ⟨hx.1, Or.inr hxv⟩, hxi⟩
    obtain ⟨y, ⟨hy, yd⟩, yu⟩ := hD j hj
    exact ⟨y, ⟨hy, Or.inl yd⟩, yu⟩

private lemma partition_body {K : Set X} {m : Finset Mark} (hk : Body K)
    (hv : Valid K m) (hm : m.Nonempty) :
    ∃ A : Bool → Set X, (∀ b, Body (A b) ∧ A b ⊆ K ∧ Valid (A b) m) ∧
      Disjoint (A false) (A true) := by
  classical
  have hit (w : Mark) (hw : w ∈ m) (L : Set X) (hl : Valid L m) :
      (L ∩ gate w.1).Nonempty := by
    obtain ⟨x, hx, _⟩ := hl w hw w.2 le_rfl false
    exact ⟨x, hx⟩
  obtain ⟨D, hd, hkd, hvd, hD⟩ := collect hk hv m (fun w => gate w.1) hit
  obtain ⟨w₀, hw₀⟩ := hm
  have hne : (K ∩ D).Nonempty := (hD w₀ hw₀).mono inter_subset_left
  have ha := body_inter hk hd hne
  have tail : ∀ᶠ n : ℕ in atTop, ∀ w ∈ m, ∀ b : Bool, ∃ x ∈ (K ∩ D) ∩ gate w.1,
      x n = b := by
    apply (eventually_all_finset m).mpr
    intro w hw
    exact eventually_atTop.mpr (ha.2.2 w.1 (hD w hw))
  obtain ⟨l, hl⟩ := eventually_atTop.mp tail
  let F := (m ×ˢ (Finset.range l ×ˢ (Finset.univ : Finset Bool))).filter
    (fun t => t.1.2 ≤ t.2.1)
  let U (t : Mark × ℕ × Bool) := gate t.1.1 ∩ {x : X | x t.2.1 = t.2.2}
  have hit' (t) (ht : t ∈ F) (L : Set X) (hL : Valid L m) : (L ∩ U t).Nonempty := by
    obtain ⟨ht', hn⟩ := Finset.mem_filter.mp ht
    obtain ⟨x, ⟨hx, hs⟩, hb⟩ :=
      hL t.1 (Finset.mem_product.mp ht').1 t.2.1 hn t.2.2
    exact ⟨x, hx, hs, hb⟩
  obtain ⟨V, ho, hkv, hvv, hV⟩ := collect hkd hvd F U hit'
  let A := K ∩ (D ∪ V)
  have inc : K ∩ D ⊆ A := fun _ h => ⟨h.1, Or.inl h.2⟩
  have va : Valid A m := by
    intro w hw n hn b
    by_cases h : n < l
    · have ht : (w, n, b) ∈ F := by simp [F, hw, h, hn]
      obtain ⟨x, ⟨hx, hxv⟩, hs, he⟩ := hV _ ht
      exact ⟨x, ⟨⟨hx.1, Or.inr hxv⟩, hs⟩, he⟩
    obtain ⟨x, ⟨hx, hs⟩, he⟩ := hl n (le_of_not_gt h) w hw b
    exact ⟨x, ⟨inc hx, hs⟩, he⟩
  refine ⟨fun b => if b then A else (K \ D) \ V, ?_, ?_⟩
  · rintro (_ | _)
    · exact ⟨hkv, fun _ h => h.1.1, hvv⟩
    · exact ⟨body_inter hk (hd.union ho) (hne.mono inc), inter_subset_left, va⟩
  · exact Set.disjoint_left.mpr fun _ hx hy => hy.2.elim hx.1.2 hx.2

private structure Stage where
  K : Set X
  body : Body K
  m : Finset Mark
  ne : m.Nonempty
  valid : Valid K m

private lemma start {T : Set X} (ht : Body T) : ∃ S : Stage, S.K = T := by
  obtain ⟨x, hx⟩ := ht.2.1
  obtain ⟨k, hk⟩ := ht.2.2 [] ⟨x, hx, rfl⟩
  exact ⟨⟨T, ht, {([], k)}, Finset.singleton_nonempty _,
    fun w hw => (Finset.mem_singleton.mp hw).symm ▸ hk⟩, rfl⟩

private def Next (S : Stage) (s : List Bool) (W : Stage) : Prop :=
  W.K ⊆ S.K ∧ S.m ⊆ W.m ∧ ((S.K ∩ gate s).Nonempty → ∃ k, (s, k) ∈ W.m)

private lemma fork (S : Stage) (s : List Bool) :
    ∃ W : Bool → Stage, (∀ b, Next S s (W b)) ∧ Disjoint (W false).K (W true).K := by
  classical
  obtain ⟨m, hs, hv, hm⟩ : ∃ m : Finset Mark, S.m ⊆ m ∧ Valid S.K m ∧
      ((S.K ∩ gate s).Nonempty → ∃ k, (s, k) ∈ m) := by
    by_cases h : (S.K ∩ gate s).Nonempty
    · obtain ⟨k, hk⟩ := S.body.2.2 s h
      refine ⟨insert (s, k) S.m, Finset.subset_insert .., ?_,
        fun _ => ⟨k, Finset.mem_insert_self ..⟩⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hk
      · exact S.valid _ hw
    · exact ⟨S.m, Finset.Subset.rfl, S.valid, fun hh => (h hh).elim⟩
  have ne := S.ne.mono hs
  obtain ⟨A, ha, hd⟩ := partition_body S.body hv ne
  exact ⟨fun b => ⟨A b, (ha b).1, m, ne, (ha b).2.2⟩,
    fun b => ⟨(ha b).2.1, hs, hm⟩, hd⟩

/-- Each gate receives a permanent threshold when it is visited.
Compactness transports the witnesses for each individual bit to the limit. -/
private lemma branch_body {u : ℕ → List Bool} (hu : Function.Surjective u)
    (Z : ℕ → Stage) (hz : ∀ i, Next (Z i) (u i) (Z (i + 1))) :
    Body (⋂ i, (Z i).K) := by
  have dec : Antitone (fun i => (Z i).K) := antitone_nat_of_succ_le fun i => (hz i).1
  have inc : Monotone (fun i => (Z i).m) := monotone_nat_of_le_succ fun i => (hz i).2.1
  have ne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (Z i).K) (fun i => (hz i).1) (fun i => (Z i).body.2.1)
    (Z 0).body.1.isCompact (fun i => (Z i).body.1)
  refine ⟨isClosed_iInter fun i => (Z i).body.1, ne, ?_⟩
  rintro s ⟨x, hx, xs⟩
  obtain ⟨i, rfl⟩ := hu s
  obtain ⟨k, hk⟩ := (hz i).2.2 ⟨x, mem_iInter.mp hx i, xs⟩
  refine ⟨k, ?_⟩
  intro n hn b
  let F (j : ℕ) := (Z j).K ∩ (gate (u i) ∩ {y : X | y n = b})
  have hclosed j : IsClosed (F j) :=
    (Z j).body.1.inter ((gate_clopen _).isClosed.inter (bit_clopen _ _).isClosed)
  have hits (j : ℕ) : (F j).Nonempty := by
    let l := max j (i + 1)
    have hm : (u i, k) ∈ (Z l).m := inc (le_max_right j (i + 1)) hk
    obtain ⟨y, ⟨hy, ys⟩, ye⟩ := (Z l).valid _ hm n hn b
    exact ⟨y, dec (le_max_left j (i + 1)) hy, ys, ye⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun j _ h => ⟨(hz j).1 h.1, h.2⟩) hits (hclosed 0).isCompact hclosed
  have hy' := mem_iInter.mp hy
  exact ⟨y, ⟨mem_iInter.mpr fun j => (hy' j).1, (hy' 0).2.1⟩, (hy' 0).2.2⟩

private lemma avoid {T Y : Set X} (ht : Body T) (hy : Cardinal.mk Y < Cardinal.mk X) :
    ∃ R, Body R ∧ R ⊆ T ∧ Disjoint R Y := by
  classical
  obtain ⟨S, hs⟩ := start ht
  obtain ⟨u, hu⟩ := exists_surjective_nat (List Bool)
  choose step hstep hd using fork
  let Z (x : X) : ℕ → Stage := Nat.rec S (fun i P => step P (u i) (x i))
  let R (x : X) := ⋂ i, (Z x i).K
  have sub (x : X) (i : ℕ) : R x ⊆ (Z x i).K := iInter_subset _ i
  have hr (x : X) : Body (R x) :=
    branch_body hu (Z x) fun i => hstep (Z x i) (u i) (x i)
  have unique {x y z : X} (hx : z ∈ R x) (hy' : z ∈ R y) : x = y := by
    have same (i : ℕ) (he : Z x i = Z y i) : x i = y i := by
      have h1 : z ∈ (step (Z x i) (u i) (x i)).K := sub x (i + 1) hx
      have h2 : z ∈ (step (Z y i) (u i) (y i)).K := sub y (i + 1) hy'
      rw [he] at h1
      have dis := Set.disjoint_left.mp (hd (Z y i) (u i))
      cases a : x i <;> cases b : y i <;> rw [a] at h1 <;> rw [b] at h2
      · exact (dis h1 h2).elim
      · exact (dis h2 h1).elim
    funext i
    apply same
    induction i with
    | zero => rfl
    | succ j ih =>
      change step (Z x j) (u j) (x j) = step (Z y j) (u j) (y j)
      rw [same j ih, ih]
  by_contra h
  have meet (x : X) : (R x ∩ Y).Nonempty := by
    apply Set.not_disjoint_iff_nonempty_inter.mp
    exact fun d => h ⟨R x, hr x, (sub x 0).trans (le_of_eq hs), d⟩
  choose f hf using meet
  let g : X → Y := fun x => ⟨f x, (hf x).2⟩
  have inj : Function.Injective g := by
    intro x y hxy
    have he : f x = f y := congrArg Subtype.val hxy
    exact unique (hf x).1 (he.symm ▸ (hf y).1)
  exact hy.not_ge (Cardinal.mk_le_of_injective inj)

/-- Code each closed set by the basic open sets in its complement.
Unused codes are sent to T itself. -/
private lemma enumerate {T : Set X} (ht : Body T) :
    ∃ E : Date → Set X, (∀ a, Body (E a) ∧ E a ⊆ T) ∧
      ∀ Q, Body Q → Q ⊆ T → ∃ a, E a = Q := by
  classical
  obtain ⟨U, hU⟩ := TopologicalSpace.exists_seq_basis X
  let e : Date ≃ X := Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType _))
  let O (z : X) : Set X := {x | ∃ n, z n = true ∧ x ∈ U n}
  let D (a : Date) := (O (e a))ᶜ
  let E (a : Date) := if Body (D a) ∧ D a ⊆ T then D a else T
  refine ⟨E, ?_, ?_⟩
  · intro a
    dsimp only [E]
    split
    · assumption
    · exact ⟨ht, Subset.rfl⟩
  intro Q hQ sub
  let z : X := fun n => decide (U n ⊆ Qᶜ)
  have ho : O z = Qᶜ := by
    ext x
    constructor
    · rintro ⟨n, hn, hx⟩
      exact (of_decide_eq_true hn : U n ⊆ Qᶜ) hx
    · intro hx
      obtain ⟨_, ⟨n, rfl⟩, hn, hs⟩ := hU.exists_subset_of_mem_open hx hQ.1.isOpen_compl
      exact ⟨n, decide_eq_true hs, hn⟩
  have hd : D (e.symm z) = Q := by simp only [D, e.apply_symm_apply, ho, compl_compl]
  exact ⟨e.symm z, by simp only [E, hd, if_pos (And.intro hQ sub)]⟩

end SplittingBodies

open SplittingBodies

theorem OMA.solution : OMA.R_arxiv_2004_10840_R2_H2_R1.H2 := by
  intro T ht
  obtain ⟨E, good, onto⟩ := enumerate (T := T) ht
  exact ⟨E, good, onto, fun a _ h => avoid (good a).1 h⟩
