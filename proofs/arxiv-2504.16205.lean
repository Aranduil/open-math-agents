import OMAStatements.S_arxiv_2504_16205
/-
Adapted from https://github.com/remidebette/music-conjectures/tree/dc6ceb4602478abf9f75b471f58b174d6279ec79/KnownResults/Combinatorics/Graph
and https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti
with lemmas adapted from Mathlib.Combinatorics.SimpleGraph.Hamiltonian.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Authors include the Tau Ceti contributors, Chris Birkbeck, Claude, Wentao Li.
Copyright (c) 2023 Bhavik Mehta, Rishi Mehta, Linus Sommer. All rights reserved.
Authors include Bhavik Mehta, Rishi Mehta, Linus Sommer, Yue Sun, Snir Broshi.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include inlining selected dependencies, porting to Lean 4.33.1,
generating table data with Mathlib and checking it in the kernel, and using the upstream GP2.
-/
namespace SimpleGraph
theorem Reachable.apply_eq_apply {V β : Type*} {G : SimpleGraph V} {f : V → β}
    (hf : ∀ ⦃i j : V⦄, G.Adj i j → f i = f j) {i j : V} (h : G.Reachable i j) : f i = f j := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf hadj).trans ih
end SimpleGraph
theorem ZMod.zmultiples_coe_unit_eq_top {d : ℕ} (u : (ZMod d)ˣ) :
    AddSubgroup.zmultiples (u : ZMod d) = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).mpr fun y => ?_
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (y * ((u⁻¹ : (ZMod d)ˣ) : ZMod d))
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [zsmul_eq_mul, hk, Units.inv_mul_cancel_right]⟩
section
open Finset
namespace Function.Periodic
variable {p : ℕ → Prop} [DecidablePred p] {a : ℕ}
theorem card_filter_Ico_add_mul_eq (pp : Function.Periodic p a) (n q : ℕ) :
    #{k ∈ Ico n (n + q * a) | p k} = q * a.count p := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    rw [show n + (q + 1) * a = n + a + q * a by ring,
      ← Ico_union_Ico_eq_Ico (Nat.le_add_right n a) (Nat.le_add_right _ _), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      Nat.filter_Ico_card_eq_of_periodic n a p pp, ih]
    ring
end Function.Periodic
end
theorem QuotientAddGroup.addOrderOf_mk_dvd_iff_nsmul_mem {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (x : A) (i : ℕ) : addOrderOf (x : A ⧸ K) ∣ i ↔ i • x ∈ K := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
namespace SimpleGraph.Walk
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {a b : α}
theorem isHamiltonianCycle_iff_isCycle_and_forall_mem_support {p : G.Walk a a} :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ ∀ v, v ∈ p.support := by
  refine ⟨fun hp => ⟨hp.isCycle, hp.mem_support⟩, fun hp => ⟨hp.left, ?_⟩⟩
  refine IsPath.isHamiltonian_of_mem hp.left.isPath_tail fun v => ?_
  have h := hp.2 v
  rw [← cons_support_tail hp.1.not_nil, List.mem_cons] at h
  rcases h with rfl | h
  · exact end_mem_support _
  · exact h
variable [Fintype α]
theorem IsHamiltonianCycle.isHamiltonian {p : G.Walk a a} (hp : p.IsHamiltonianCycle) :
    G.IsHamiltonian := fun _ => ⟨a,p,hp⟩
theorem IsHamiltonian.isHamiltonian_of_adj {p : G.Walk a b} (hp : p.IsHamiltonian)
    (hadj : G.Adj a b) (hlen : p.length ≠ 1) : G.IsHamiltonian := by
  refine fun h => ⟨b, p.cons hadj.symm, ?_⟩
  have h₁ := hp.length_eq
  have h₂ : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨b⟩
  have ht : (p.cons hadj.symm).tail.IsHamiltonian := by
    intro v
    rw [support_tail_of_not_nil _ not_nil_cons, support_cons, List.tail_cons]
    exact hp v
  exact ⟨isCycle_iff_isPath_tail_and_le_length.mpr ⟨ht.isPath, by rw [length_cons]; omega⟩, ht⟩
end SimpleGraph.Walk
section
namespace SimpleGraph
variable {n : ℕ}
def cyclicHaar (S : Set (ZMod n)) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj
    | .inl x, .inr y => y - x ∈ S
    | .inr y, .inl x => y - x ∈ S
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> exact h⟩
  loopless := ⟨by rintro (x | x) h <;> exact h⟩
end SimpleGraph
end
section
variable {A : Type*} [AddCommGroup A]
structure HaarPath (S X Y : Set A) (a b : A) (l : List (A × A)) : Prop where
  edge : ∀ p ∈ l, p.2 - p.1 ∈ S
  chain : l.IsChain fun p q => p.2 - q.1 ∈ S
  nodup_fst : (l.map Prod.fst).Nodup
  nodup_snd : (l.map Prod.snd).Nodup
  mem_fst : ∀ x, x ∈ l.map Prod.fst ↔ x ∈ X
  mem_snd : ∀ y, y ∈ l.map Prod.snd ↔ y ∈ Y
  head : (l.map Prod.fst).head? = some a
  last : (l.map Prod.snd).getLast? = some b
namespace HaarPath
variable {S T X Y X' Y' : Set A} {a b a' b' : A} {l l' : List (A × A)}
theorem mono (h : HaarPath S X Y a b l) (hST : S ⊆ T) : HaarPath T X Y a b l :=
  { h with
    edge := fun p hp => hST (h.edge p hp)
    chain := h.chain.imp fun _ _ hpq => hST hpq }
theorem append (h : HaarPath S X Y a b l) (h' : HaarPath S X' Y' a' b' l') (hj : b - a' ∈ S)
    (hX : Disjoint X X') (hY : Disjoint Y Y') :
    HaarPath S (X ∪ X') (Y ∪ Y') a b' (l ++ l') where
  edge p hp := (List.mem_append.1 hp).elim (h.edge p) (h'.edge p)
  chain := by
    refine List.isChain_append.2 ⟨h.chain, h'.chain, fun p hp q hq => ?_⟩
    have h1 := h.last
    have h2 := h'.head
    rw [List.getLast?_map, Option.mem_def.1 hp] at h1
    rw [List.head?_map, Option.mem_def.1 hq] at h2
    simp only [Option.map_some, Option.some.injEq] at h1 h2
    rwa [h1, h2]
  nodup_fst := by
    rw [List.map_append]
    exact h.nodup_fst.append h'.nodup_fst fun x hx hx' =>
      Set.disjoint_left.1 hX ((h.mem_fst x).1 hx) ((h'.mem_fst x).1 hx')
  nodup_snd := by
    rw [List.map_append]
    exact h.nodup_snd.append h'.nodup_snd fun x hx hx' =>
      Set.disjoint_left.1 hY ((h.mem_snd x).1 hx) ((h'.mem_snd x).1 hx')
  mem_fst x := by rw [List.map_append, List.mem_append, h.mem_fst, h'.mem_fst]; rfl
  mem_snd x := by rw [List.map_append, List.mem_append, h.mem_snd, h'.mem_snd]; rfl
  head := by rw [List.map_append, List.head?_append, h.head]; rfl
  last := by rw [List.map_append, List.getLast?_append, h'.last]; rfl
theorem translate (h : HaarPath S X Y a b l) (c : A) :
    HaarPath S {x | x - c ∈ X} {y | y - c ∈ Y} (a + c) (b + c)
      (l.map fun p => (p.1 + c, p.2 + c)) where
  edge p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simpa using h.edge q hq
  chain := by
    rw [List.isChain_map]
    exact h.chain.imp fun p q hpq => by simpa using hpq
  nodup_fst := by
    have : (l.map fun p => (p.1 + c, p.2 + c)).map Prod.fst = (l.map Prod.fst).map (· + c) := by
      simp
    rw [this]; exact h.nodup_fst.map (add_left_injective c)
  nodup_snd := by
    have : (l.map fun p => (p.1 + c, p.2 + c)).map Prod.snd = (l.map Prod.snd).map (· + c) := by
      simp
    rw [this]; exact h.nodup_snd.map (add_left_injective c)
  mem_fst x := by
    rw [Set.mem_ofPred_eq, ← h.mem_fst]
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    exact exists_congr fun p => and_congr_right fun _ => eq_sub_iff_add_eq.symm
  mem_snd x := by
    rw [Set.mem_ofPred_eq, ← h.mem_snd]
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    exact exists_congr fun p => and_congr_right fun _ => eq_sub_iff_add_eq.symm
  head := by
    have := h.head
    rw [List.head?_map] at this ⊢
    rw [List.head?_map, Option.map_map]
    cases hl : l.head? <;> simp_all
  last := by
    have := h.last
    rw [List.getLast?_map] at this ⊢
    rw [List.getLast?_map, Option.map_map]
    cases hl : l.getLast? <;> simp_all
def ends (S : Set A) (B : AddSubgroup A) : Set A :=
  {b | ∃ l, HaarPath S B {y | y - b ∈ B} 0 b l}
theorem ends_mono {B : AddSubgroup A} (hST : S ⊆ T) : ends S B ⊆ ends T B :=
  fun _ ⟨l, hl⟩ => ⟨l, hl.mono hST⟩
theorem sub_mem_of_mem_ends {B : AddSubgroup A} {r b : A} (hS : ∀ s ∈ S, s - r ∈ B)
    (hb : b ∈ ends S B) : b - r ∈ B := by
  obtain ⟨l, hl⟩ := hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hl.last)
  have h1 : p.1 ∈ B := (hl.mem_fst _).1 (List.mem_map_of_mem hp)
  have := B.add_mem (hS _ (hl.edge p hp)) h1
  rwa [show p.2 - p.1 - r + p.1 = p.2 - r by abel] at this
def Folds (E : Set A) (B : AddSubgroup A) (r : A) (l : ℕ) : Prop :=
  ∀ x, x - l • r ∈ B → ∃ L : List A, L.length = l ∧ (∀ b ∈ L, b ∈ E) ∧ L.sum = x
theorem Folds.succ {E : Set A} {B : AddSubgroup A} {r e : A} {l : ℕ} (h : Folds E B r l)
    (he : e ∈ E) (her : e - r ∈ B) : Folds E B r (l + 1) := fun x hx => by
  obtain ⟨L, hL, hLE, hs⟩ := h (x - e) (by
    have := B.sub_mem hx her
    rwa [show x - (l + 1) • r - (e - r) = x - e - l • r by rw [add_smul, one_smul]; abel] at this)
  exact ⟨e :: L, by simp [hL], by simpa [he] using hLE, by simp [hs]⟩
theorem Folds.mono {E : Set A} {B : AddSubgroup A} {r e : A} {l m : ℕ} (h : Folds E B r l)
    (hlm : l ≤ m) (he : e ∈ E) (her : e - r ∈ B) : Folds E B r m := by
  induction hlm with
  | refl => exact h
  | step _ ih => exact ih.succ he her
theorem exists_join {B : AddSubgroup A} {r s : A} (hS : ∀ t ∈ S, t - r ∈ B) (hsT : s ∈ T)
    (hST : S ⊆ T) :
    ∀ L : List A, L ≠ [] → (∀ b ∈ L, b ∈ ends S B) →
      (∀ i, 0 < i → i < L.length → i • (s - r) ∉ B) →
      ∃ l, HaarPath T {x | ∃ i < L.length, x + i • (s - r) ∈ B}
        {y | ∃ i < L.length, y - r + i • (s - r) ∈ B} 0 (L.sum - (L.length - 1) • s) l := by
  intro L
  induction L using List.reverseRecOn with
  | nil => exact fun h => absurd rfl h
  | append_singleton L b ih =>
    intro _ hb hi
    obtain ⟨l₁, h₁⟩ := hb b (by simp)
    have hbr := sub_mem_of_mem_ends hS (hb b (by simp))
    rcases eq_or_ne L [] with rfl | hL
    · refine ⟨l₁, ?_⟩
      convert h₁.mono hST using 1
      · ext x; simp
      · ext y
        simp only [List.nil_append, List.length_singleton, Nat.lt_one_iff, exists_eq_left,
          zero_smul, add_zero, Set.mem_ofPred_eq]
        exact ⟨fun h => by simpa using B.sub_mem h hbr, fun h => by simpa using B.add_mem h hbr⟩
      · simp
    obtain ⟨l₀, h₀⟩ := ih hL (fun c hc => hb c (by simp [hc]))
      fun i h0 h1 => hi i h0 (by simp; omega)
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
    set k := L.length with hk
    have hsum : L.sum - k • r ∈ B := by
      rw [hk]
      have hc : ∀ c ∈ L, c - r ∈ B := fun c hc => sub_mem_of_mem_ends hS (hb c (by simp [hc]))
      clear * - hc
      induction L with
      | nil => simp
      | cons c L ih =>
        have := B.add_mem (hc c (by simp)) (ih fun d hd => hc d (by simp [hd]))
        rwa [show c - r + (L.sum - L.length • r) = (c :: L).sum - (c :: L).length • r by
          simp only [List.sum_cons, List.length_cons, add_smul, one_smul]; abel] at this
    set c := L.sum - k • s with hcdef
    have hcB : c + k • (s - r) ∈ B := by
      rw [hcdef, smul_sub]; simpa using hsum
    have h₂ := (h₁.mono hST).translate c
    have hjoin : L.sum - (k - 1) • s - (0 + c) ∈ T := by
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have : L.sum - (k - 1) • s - (0 + c) = s := by
        rw [hcdef, hj, Nat.add_sub_cancel, add_smul, one_smul]; abel
      rwa [this]
    have hdis : ∀ z, (∃ i < k, z + i • (s - r) ∈ B) → z + k • (s - r) ∉ B := by
      rintro z ⟨i, hik, h⟩ h'
      refine hi (k - i) (by omega) (by simp; omega) ?_
      have := B.sub_mem h' h
      obtain ⟨j, hj⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
      rw [hj, add_smul] at this
      rw [hj, Nat.add_sub_cancel_left]
      simpa using this
    have hX : ∀ x, x - c ∈ B ↔ x + k • (s - r) ∈ B := fun x => by
      rw [show x + k • (s - r) = x - c + (c + k • (s - r)) by abel]
      exact (B.add_mem_cancel_right hcB).symm
    have hY : ∀ y, y - c - b ∈ B ↔ y - r + k • (s - r) ∈ B := fun y => by
      rw [show y - r + k • (s - r) = y - c - b + ((c + k • (s - r)) + (b - r)) by abel]
      exact (B.add_mem_cancel_right (B.add_mem hcB hbr)).symm
    refine ⟨l₀ ++ l₁.map fun p => (p.1 + c, p.2 + c), ?_⟩
    convert h₀.append h₂ hjoin ?_ ?_ using 1
    · ext x
      simp only [List.length_append, List.length_singleton, Set.mem_ofPred_eq, Set.mem_union,
        SetLike.mem_coe, hX, ← hk, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
        exists_eq_left]
    · ext y
      simp only [List.length_append, List.length_singleton, Set.mem_ofPred_eq, Set.mem_union,
        hY, ← hk, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
    · simp only [List.sum_append, List.sum_singleton, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, ← hk, hcdef]
      abel
    · exact Set.disjoint_left.2 fun x hx hx' => hdis x hx ((hX x).1 hx')
    · exact Set.disjoint_left.2 fun y hy hy' => hdis _ hy ((hY y).1 hy')
theorem mem_ends_of_folds {B C : AddSubgroup A} {r s x : A} {l m : ℕ}
    (hS : ∀ t ∈ S, t - r ∈ B) (hsT : s ∈ T) (hST : S ⊆ T) (hm : 0 < m) (hms : m • (s - r) ∈ B)
    (hmin : ∀ i, 0 < i → i < m → i • (s - r) ∉ B)
    (hC : ∀ z, z ∈ C ↔ ∃ i < m, z + i • (s - r) ∈ B)
    (hne : (ends S B).Nonempty) (hf : Folds (ends S B) B r l) (hlm : l ≤ m) (hx : x - s ∈ B) :
    x ∈ ends T C := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨L, hL, hLE, hsum⟩ := hf.mono hlm he (sub_mem_of_mem_ends hS he) (x + (m - 1) • s) (by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have := B.add_mem hx hms
    rwa [show x - s + (j + 1) • (s - r) = x + (j + 1 - 1) • s - (j + 1) • r by
      rw [Nat.add_sub_cancel, smul_sub, add_smul j 1 s, one_smul]; abel] at this)
  obtain ⟨p, hp⟩ := exists_join hS hsT hST L (List.ne_nil_of_length_pos (by omega)) hLE
    (by rwa [hL])
  rw [hL, hsum, add_sub_cancel_right] at hp
  refine ⟨p, ?_⟩
  convert hp using 1
  · ext z; exact hC z
  · have hxr : x - r ∈ C := by
      rw [show x - r = x - s + (s - r) by abel]
      refine C.add_mem ((hC _).2 ⟨0, hm, by simpa using hx⟩) ?_
      refine (hC _).2 ⟨m - 1, by omega, ?_⟩
      rwa [← succ_nsmul', Nat.sub_add_cancel hm]
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hC, ← C.add_mem_cancel_right hxr]
    simp
theorem exists_of_seq {C : AddSubgroup A} [Finite C] {u : A} {N : ℕ} (hu : u ∈ S) (y : ℕ → A)
    (h0 : y 0 = 0) (hN : N + 1 = Nat.card C) (hC : ∀ i ≤ N, y i ∈ C)
    (hinj : ∀ i ≤ N, ∀ j ≤ N, y i = y j → i = j)
    (hstep : ∀ i < N, y i + u - y (i + 1) ∈ S) :
    ∃ l, HaarPath S C {z | z - (y N + u) ∈ C} 0 (y N + u) l ∧ ∀ x ∈ C, (x, x + u) ∈ l := by
  classical
  have hsurj : ∀ x ∈ C, ∃ i ≤ N, y i = x := by
    have : Fintype C := Fintype.ofFinite C
    let f : Fin (N + 1) → C := fun i => ⟨y i, hC i (by omega)⟩
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j h => Fin.ext (hinj i (by omega) j (by omega) (congrArg Subtype.val h)), ?_⟩
      rw [Fintype.card_fin, hN, Nat.card_eq_fintype_card]
    intro x hx
    obtain ⟨i, hi⟩ := hf.2 ⟨x, hx⟩
    exact ⟨i, by omega, congrArg Subtype.val hi⟩
  have hfst : ((List.range (N + 1)).map fun i => (y i, y i + u)).map Prod.fst =
      (List.range (N + 1)).map y := by simp
  have hsnd : ((List.range (N + 1)).map fun i => (y i, y i + u)).map Prod.snd =
      ((List.range (N + 1)).map y).map (· + u) := by simp
  have hnd : ((List.range (N + 1)).map y).Nodup :=
    List.nodup_range.map_on fun i hi j hj h =>
      hinj i (by simpa [Nat.lt_succ_iff] using hi) j (by simpa [Nat.lt_succ_iff] using hj) h
  have hmem : ∀ x, x ∈ (List.range (N + 1)).map y ↔ x ∈ C := fun x => by
    simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hC i hi, hsurj x⟩
  refine ⟨(List.range (N + 1)).map fun i => (y i, y i + u),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hu]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simpa using hstep i (by simpa using hi)
  · rw [hfst]; exact hnd
  · rw [hsnd]; exact hnd.map (add_left_injective u)
  · rw [hfst]; exact hmem
  · intro z
    rw [hsnd, Set.mem_ofPred_eq, List.mem_map, ← C.add_mem_cancel_right (hC N le_rfl)]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using (hmem x).1 hx
    · intro h
      exact ⟨z - u, (hmem _).2 (by simpa [sub_add_eq_sub_sub, sub_right_comm] using h), by simp⟩
  · rw [hfst, List.head?_map, List.head?_range]; simp [h0]
  · rw [hsnd, List.map_map, List.range_succ]; simp
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := hsurj x hx
    exact List.mem_map.2 ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩
private theorem exists_reverse {y : A} : ∀ (l : List (A × A)) (x₀ x b : A),
    (∀ p ∈ l, p.2 - p.1 ∈ S) → (((x₀, y) :: l).IsChain fun p q => p.2 - q.1 ∈ S) →
      (((x₀, y) :: l).map Prod.snd).getLast? = some b → b - x ∈ S →
      ∃ l' : List (A × A), (∀ p ∈ l', p.2 - p.1 ∈ S) ∧ (l'.IsChain fun p q => p.2 - q.1 ∈ S) ∧
        (l'.map Prod.fst).Perm (x :: l.map Prod.fst) ∧
        (l'.map Prod.snd).Perm (y :: l.map Prod.snd) ∧
        (l'.map Prod.fst).head? = some x ∧ (l'.map Prod.snd).getLast? = some y := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro x₀ x b _ _ hb hx
    obtain rfl : y = b := by simpa using hb
    exact ⟨[(x, y)], by simpa using hx, List.isChain_singleton _, by simp, by simp, rfl, rfl⟩
  | append_singleton l q ih =>
    obtain ⟨z, w⟩ := q
    intro x₀ x b he hc hb hx
    obtain rfl : w = b := by
      rw [← List.cons_append, List.map_append, List.getLast?_append] at hb
      simpa using hb
    rw [← List.cons_append, List.isChain_append] at hc
    obtain ⟨p, hp⟩ : ∃ p, ((x₀, y) :: l).getLast? = some p :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := ih x₀ z p.2 (fun p hp => he p (by simp [hp])) hc.1
      (by rw [List.getLast?_map, hp]; rfl) (hc.2.2 p hp (z, w) (by simp))
    refine ⟨(x, w) :: l', ?_, ?_, ?_, ?_, by simp, ?_⟩
    · rintro r (_ | ⟨_, hr⟩)
      · exact hx
      · exact h1 r hr
    · refine List.isChain_cons.2 ⟨fun r hr => ?_, h2⟩
      rw [List.head?_map, Option.mem_def.1 hr] at h5
      simp only [Option.map_some, Option.some.injEq] at h5
      rw [h5]
      exact he (z, w) (by simp)
    · simp only [List.map_cons, List.map_append, List.map_nil]
      exact (h3.trans (List.perm_append_singleton _ _).symm).cons _
    · simp only [List.map_cons, List.map_append, List.map_nil]
      rw [← List.cons_append]
      exact (h4.cons _).trans (List.perm_append_singleton _ _).symm
    · rw [List.map_cons, List.getLast?_cons, h6]; rfl
theorem rotate (h : HaarPath S X Y a b l) {x y : A} (hp : (x, y) ∈ l) (hx : b - x ∈ S) :
    ∃ l', HaarPath S X Y a y l' := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
  have hc := List.isChain_append.1 h.chain
  have hlast := h.last
  rw [List.map_append, List.getLast?_append, List.map_cons, List.getLast?_cons, Option.some_or]
    at hlast
  obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := exists_reverse (y := y) l₂ x x b
    (fun p hp => h.edge p (by simp [hp])) hc.2.1 (by rw [List.map_cons, List.getLast?_cons, hlast])
    hx
  have p1 : ((l₁ ++ l').map Prod.fst).Perm ((l₁ ++ (x, y) :: l₂).map Prod.fst) := by
    simpa using h3.append_left _
  have p2 : ((l₁ ++ l').map Prod.snd).Perm ((l₁ ++ (x, y) :: l₂).map Prod.snd) := by
    simpa using h4.append_left _
  refine ⟨l₁ ++ l', ?_, ?_, p1.nodup_iff.2 h.nodup_fst, p2.nodup_iff.2 h.nodup_snd,
    fun z => p1.mem_iff.trans (h.mem_fst z), fun z => p2.mem_iff.trans (h.mem_snd z), ?_, ?_⟩
  · intro p hp
    exact (List.mem_append.1 hp).elim (fun hp => h.edge p (by simp [hp])) (h1 p)
  · refine List.isChain_append.2 ⟨hc.1, h2, fun p hp q hq => ?_⟩
    rw [List.head?_map, Option.mem_def.1 hq] at h5
    simp only [Option.map_some, Option.some.injEq] at h5
    rw [h5]
    exact hc.2.2 p hp (x, y) (by simp)
  · have := h.head
    rw [List.map_append, List.head?_append] at this ⊢
    rw [h5]; simpa using this
  · rw [List.map_append, List.getLast?_append, h6]; rfl
def toVertices {n : ℕ} (l : List (ZMod n × ZMod n)) : List (ZMod n ⊕ ZMod n) :=
  l.flatMap fun p => [.inl p.1, .inr p.2]
theorem isChain_toVertices {n : ℕ} {S : Set (ZMod n)} : ∀ {l : List (ZMod n × ZMod n)},
    (∀ p ∈ l, p.2 - p.1 ∈ S) → (l.IsChain fun p q => p.2 - q.1 ∈ S) →
      (toVertices l).IsChain (SimpleGraph.cyclicHaar S).Adj
  | [], _, _ => .nil
  | [p], h, _ => List.isChain_pair.2 (h p (by simp))
  | p :: q :: l, h, hc => by
    have ih := isChain_toVertices (l := q :: l) (fun x hx => h x (by simp [hx]))
      (List.isChain_cons_cons.1 hc).2
    exact List.isChain_cons_cons.2 ⟨h p (by simp),
      List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 hc).1, ih⟩⟩
theorem isHamiltonian_cyclicHaar {n : ℕ} [NeZero n] (hn : 2 ≤ n) {S : Set (ZMod n)} {s : ZMod n}
    (hs : s ∈ S) (h : s ∈ ends S (⊤ : AddSubgroup (ZMod n))) :
    (SimpleGraph.cyclicHaar S).IsHamiltonian := by
  obtain ⟨l, hl⟩ := h
  have hmem : ∀ v : ZMod n ⊕ ZMod n, v ∈ toVertices l := by
    rintro (x | y)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hl.mem_fst x).2 trivial)
      exact List.mem_flatMap.2 ⟨p, hp, by simp⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hl.mem_snd y).2 (AddSubgroup.mem_top _))
      exact List.mem_flatMap.2 ⟨p, hp, by simp⟩
  have hl0 : l.length = n := by
    have := (List.toFinset_card_of_nodup hl.nodup_fst).symm
    rw [List.length_map, Finset.eq_univ_of_forall fun x =>
      List.mem_toFinset.2 ((hl.mem_fst x).2 trivial), Finset.card_univ, ZMod.card] at this
    exact this
  have hlen : (toVertices l).length = Fintype.card (ZMod n ⊕ ZMod n) := by
    simp [toVertices, List.length_flatMap, hl0, ZMod.card, mul_two]
  have hchain := isChain_toVertices hl.edge hl.chain
  have hne : toVertices l ≠ [] := List.ne_nil_of_mem (hmem (.inl 0))
  have hp : (SimpleGraph.Walk.ofSupport _ hne hchain).IsHamiltonian := by
    rw [SimpleGraph.Walk.isHamiltonian_iff_support_get_bijective, SimpleGraph.Walk.support_ofSupport]
    exact (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun v => List.mem_iff_get.1 (hmem v), by rw [Fintype.card_fin, hlen]⟩
  have hfirst : (toVertices l).head hne = .inl 0 := by
    obtain ⟨p, l', rfl⟩ : ∃ p l', l = p :: l' := List.exists_cons_of_length_pos (by omega)
    have := hl.head
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at this
    simp [toVertices, this]
  have hlast : (toVertices l).getLast hne = .inr s := by
    obtain ⟨l', p, rfl⟩ : ∃ l' p, l = l' ++ [p] :=
      ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
    have := hl.last
    simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.some.injEq] at this
    simp [toVertices, this]
  refine hp.isHamiltonian_of_adj ?_ ?_
  · rw [hfirst, hlast]
    simpa [SimpleGraph.cyclicHaar] using hs
  · rw [SimpleGraph.Walk.length_ofSupport, hlen, Fintype.card_sum, ZMod.card]
    omega
end HaarPath
end
section
def cutShift (m : ℕ) [NeZero m] (a : ℕ) (j : Fin m) : Equiv.Perm (Fin m) :=
  (Fin.cycleRange j).trans (Equiv.addRight (Fin.ofNat m a))
namespace HaarPath
variable {A : Type*} [AddCommGroup A] {S : Set A} {δ v s t u : A} {m h α k : ℕ} [NeZero m]
omit [NeZero m] in
private theorem smul_add_val (hδ : addOrderOf δ = m) (x y : Fin m) :
    (x + y).val • δ = x.val • δ + y.val • δ := by
  have := mod_addOrderOf_nsmul δ (x.val + y.val)
  rwa [hδ, ← Fin.val_add, add_smul] at this
private theorem smul_ofNat_val (hδ : addOrderOf δ = m) (a : ℕ) :
    (Fin.ofNat m a).val • δ = a • δ := by
  have := mod_addOrderOf_nsmul δ a
  rwa [hδ] at this
omit [NeZero m] in
private theorem smul_val_injective (hδ : addOrderOf δ = m) {x y : Fin m}
    (hxy : x.val • δ = y.val • δ) : x = y :=
  Fin.ext (nsmul_injOn_Iio_addOrderOf (by simp [hδ]) (by simp [hδ]) hxy)
theorem exists_of_isCycleOn {C : AddSubgroup A} [Finite C] (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (hst : s - t = δ) (hus : u - s = v) (hδ : addOrderOf δ = m) (hh : 0 < h)
    (hmin : ∀ i, 0 < i → i < h → i • v ∉ AddSubgroup.zmultiples δ) (hα : h • v = α • δ)
    (hδC : δ ∈ C) (hvC : v ∈ C) (hcard : Nat.card C = m * h) (hk : k < h) {j : Fin m}
    (hj : (cutShift m (α + k) j).IsCycleOn Set.univ) :
    ∃ l, HaarPath S C {z | z - (s + j.val • δ) ∈ C} 0 (s + j.val • δ) l ∧
      ∀ x ∈ C, (x, x + u) ∈ l := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set σ := cutShift m (α + k) j with hσ
  have hσu : σ.IsCycleOn ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by simpa using hj
  have hστ : ∀ x, (σ x).val • δ = (Fin.cycleRange j x).val • δ + (α + k) • δ := fun x => by
    rw [hσ, cutShift, Equiv.trans_apply, Equiv.coe_addRight, smul_add_val hδ, smul_ofNat_val hδ]
  let L : ℕ → Fin m := fun i => (σ ^ (i + 1)) j
  have hLs : ∀ i, L (i + 1) = σ (L i) := fun i => by
    simp only [L, pow_succ' σ (i + 1), Equiv.Perm.mul_apply]
  have hLm : L (m - 1) = j := by
    have := hσu.pow_card_apply (Finset.mem_univ j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    simp only [L, Nat.sub_add_cancel hm, this]
  have hLinj : ∀ i < m, ∀ i' < m, L i = L i' → i = i' := fun i hi i' hi' he => by
    have := (hσu.pow_apply_eq_pow_apply (Finset.mem_univ j)).1 he
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 this) hi hi'
  let y : ℕ → A := fun r =>
    (L (r / h)).val • δ - (α + k) • δ + (r % h) • v + (min (r % h) k) • δ
  have hL0 : (L 0).val • δ = (α + k) • δ := by
    have : L 0 = σ j := by simp [L]
    rw [this, hστ, Fin.cycleRange_self]; simp
  have hNpos : 0 < m * h := Nat.mul_pos hm hh
  have hdiv : ∀ i ≤ m * h - 1, i / h < m := fun i hi =>
    (Nat.div_lt_iff_lt_mul hh).2 (by omega)
  have hlast : y (m * h - 1) + u = s + j.val • δ := by
    have e : m * h - 1 = h * (m - 1) + (h - 1) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring_nf; omega
    have e1 : (m * h - 1) / h = m - 1 := by
      rw [e, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
    have e2 : (m * h - 1) % h = h - 1 := by
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hv : (h - 1) • v = α • δ - v := by
      rw [← hα, eq_sub_iff_add_eq, ← succ_nsmul, Nat.sub_add_cancel hh]
    simp only [y, e1, e2, hLm, hv, Nat.min_eq_right (by omega : k ≤ h - 1), add_smul]
    rw [← hus]; abel
  rw [← hlast]
  refine exists_of_seq hu y ?_ (by omega) (fun i _ => ?_) (fun i hi i' hi' he => ?_) fun i hi => ?_
  · simp [y, hL0]
  · exact C.add_mem (C.add_mem (C.sub_mem (C.nsmul_mem hδC _) (C.nsmul_mem hδC _))
      (C.nsmul_mem hvC _)) (C.nsmul_mem hδC _)
  ·
    have hcol : ∀ i i' : ℕ, y i = y i' → i % h ≤ i' % h → i % h = i' % h := by
      intro i i' he hle
      by_contra hne
      refine hmin (i' % h - i % h) (by omega) ((Nat.sub_le _ _).trans_lt (Nat.mod_lt _ hh)) ?_
      obtain ⟨d, hd⟩ : ∃ d, i' % h = i % h + d := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
      have hz := AddSubgroup.mem_zmultiples δ
      have : d • v = (L (i / h)).val • δ - (L (i' / h)).val • δ + (min (i % h) k) • δ
          - (min (i' % h) k) • δ := by
        have he' := he
        simp only [y] at he'
        rw [hd, add_smul (i % h) d v, ← hd] at he'
        have h0 := sub_eq_zero.2 he'
        rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
        abel
      rw [hd, Nat.add_sub_cancel_left, this]
      exact AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ (AddSubgroup.sub_mem _
        (AddSubgroup.nsmul_mem _ hz _) (AddSubgroup.nsmul_mem _ hz _))
        (AddSubgroup.nsmul_mem _ hz _)) (AddSubgroup.nsmul_mem _ hz _)
    have hc : i % h = i' % h :=
      (le_total (i % h) (i' % h)).elim (hcol i i' he) fun hle => (hcol i' i he.symm hle).symm
    simp only [y, hc, add_left_inj, sub_left_inj] at he
    have hq := hLinj _ (hdiv i hi) _ (hdiv i' hi') (smul_val_injective hδ he)
    rw [← Nat.div_add_mod i h, ← Nat.div_add_mod i' h, hq, hc]
  · rcases Nat.lt_or_ge (i % h + 1) h with hc | hc
    ·
      have e1 : (i + 1) / h = i / h := by
        rw [Nat.succ_div, if_neg, add_zero]
        intro hd
        have := Nat.mod_eq_zero_of_dvd hd
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i % h + 1 % h)] at this
        · rcases Nat.lt_or_ge 1 h with h1 | h1
          · rw [Nat.mod_eq_of_lt h1] at this; omega
          · omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < h)]; exact hc
      have e2 : (i + 1) % h = i % h + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < h), Nat.mod_eq_of_lt hc]
      rcases Nat.lt_or_ge (i % h) k with hck | hck
      · have : y i + u - y (i + 1) = t := by
          simp only [y, e1, e2, Nat.min_eq_left hck.le, Nat.min_eq_left (Nat.succ_le_of_lt hck),
            add_smul (i % h) 1, one_smul]
          rw [← hus, ← hst]; abel
        rwa [this]
      · have : y i + u - y (i + 1) = s := by
          simp only [y, e1, e2, Nat.min_eq_right hck, Nat.min_eq_right (hck.trans (Nat.le_succ _)),
            add_smul (i % h) 1, one_smul]
          rw [← hus]; abel
        rwa [this]
    ·
      have hcm : i % h = h - 1 := by have := Nat.mod_lt i hh; omega
      have hi1 : i + 1 = h * (i / h + 1) := by
        have := Nat.div_add_mod i h; rw [Nat.mul_succ]; omega
      have e1 : (i + 1) / h = i / h + 1 := by rw [hi1, Nat.mul_div_cancel_left _ hh]
      have e2 : (i + 1) % h = 0 := by rw [hi1, Nat.mul_mod_right]
      have hv : (h - 1) • v = α • δ - v := by
        rw [← hα, eq_sub_iff_add_eq, ← succ_nsmul, Nat.sub_add_cancel hh]
      have hrow : i / h + 1 < m := by
        have : h * (i / h + 1) < h * m := by rw [← hi1, Nat.mul_comm h m]; omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hne : L (i / h) ≠ j := fun he => by
        have := hLinj (i / h) (by omega) (m - 1) (by omega) (he.trans hLm.symm)
        omega
      have hy : y i + u - y (i + 1) =
          (L (i / h)).val • δ - (Fin.cycleRange j (L (i / h))).val • δ + s := by
        simp only [y, e1, e2, hcm, hLs, hστ, hv, Nat.min_eq_right (by omega : k ≤ h - 1),
          Nat.zero_min, zero_smul, add_smul]
        rw [← hus]; abel
      rw [hy]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Fin.coe_cycleRange_of_lt hlt, add_smul, one_smul]
        have : (L (i / h)).val • δ - ((L (i / h)).val • δ + δ) + s = t := by rw [← hst]; abel
        rwa [this]
      · rw [Fin.cycleRange_of_gt hgt, sub_self, zero_add]; exact hs
theorem mem_ends_of_isCycleOn {C : AddSubgroup A} [Finite C] (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (hst : s - t = δ) (hus : u - s = v) (hδ : addOrderOf δ = m) (hh : 0 < h)
    (hmin : ∀ i, 0 < i → i < h → i • v ∉ AddSubgroup.zmultiples δ) (hα : h • v = α • δ)
    (hδC : δ ∈ C) (hvC : v ∈ C) (hcard : Nat.card C = m * h) (hk : k < h) {j : Fin m}
    (hj : (cutShift m (α + k) j).IsCycleOn Set.univ) :
    s + j.val • δ ∈ ends S C ∧ u + j.val • δ ∈ ends S C ∧ u + (j.val + 1) • δ ∈ ends S C := by
  obtain ⟨l, hl, hall⟩ := exists_of_isCycleOn hs ht hu hst hus hδ hh hmin hα hδC hvC hcard hk hj
  have key : ∀ i : ℕ, s + j.val • δ - i • δ ∈ S → u + i • δ ∈ ends S C := fun i hi => by
    obtain ⟨l', hl'⟩ := hl.rotate (hall _ (C.nsmul_mem hδC i)) hi
    refine ⟨l', ?_⟩
    rw [add_comm u]
    convert hl' using 1
    ext z
    have : i • δ + u - (s + j.val • δ) ∈ C := by
      rw [show i • δ + u - (s + j.val • δ) = v + i • δ - j.val • δ by rw [← hus]; abel]
      exact C.sub_mem (C.add_mem hvC (C.nsmul_mem hδC _)) (C.nsmul_mem hδC _)
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← C.add_mem_cancel_right this]
    simp
  refine ⟨⟨l, hl⟩, key _ (by simpa using hs), key _ ?_⟩
  rw [add_smul, one_smul, ← hst]
  simpa [sub_add_eq_sub_sub] using ht
end HaarPath
end
section
def cutEnds (m : ℕ) [NeZero m] (a : ℕ) : Set (Fin m) :=
  {x | ∃ j, (cutShift m a j).IsCycleOn Set.univ ∧ (x = j ∨ x = j + 1)}
def HasManyCuts : Prop := ∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ a, ∃ k < 3, m < 2 * (cutEnds m (a + k)).ncard
namespace CyclicCut
variable {m a j x : ℕ}
def step (m a j x : ℕ) : ℕ := ((if x < j then x + 1 else if x = j then 0 else x) + a) % m
def IsCut (m a j : ℕ) : Prop := j < m ∧ ∀ x < m, ∃ k, (step m a j)^[k] x = 0
theorem coe_cutShift [NeZero m] (a : ℕ) (j x : Fin m) :
    (cutShift m a j x : ℕ) = step m a j x := by
  have h : ((Fin.cycleRange j x : Fin m) : ℕ) =
      if x.val < j.val then x.val + 1 else if x.val = j.val then 0 else x.val := by
    split_ifs with h1 h2
    · exact Fin.coe_cycleRange_of_lt h1
    · rw [Fin.cycleRange_of_eq (Fin.ext h2)]; simp
    · rw [Fin.cycleRange_of_gt (Fin.lt_def.2 (by omega))]
  rw [cutShift, Equiv.trans_apply, Equiv.coe_addRight, Fin.val_add, h, Fin.val_ofNat,
    Nat.add_mod_mod, step]
theorem coe_iterate [NeZero m] (a : ℕ) (j x : Fin m) (k : ℕ) :
    (((cutShift m a j) ^ k) x : ℕ) = (step m a j)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_cutShift, ih, Function.iterate_succ_apply']
theorem isCycleOn_iff [NeZero m] (a : ℕ) (j : Fin m) :
    (cutShift m a j).IsCycleOn Set.univ ↔ IsCut m a j := by
  constructor
  · refine fun h => ⟨j.2, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := h.exists_pow_eq' Set.finite_univ (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ 0)
    exact ⟨k, by simpa [coe_iterate] using congrArg Fin.val hk⟩
  · refine fun h => ⟨Set.bijOn_univ.2 (Equiv.bijective _), fun x _ y _ => ?_⟩
    have key : ∀ z : Fin m, (cutShift m a j).SameCycle z 0 := fun z => by
      obtain ⟨k, hk⟩ := h.2 z z.2
      exact ⟨k, Fin.ext (by rw [zpow_natCast, coe_iterate, hk]; simp)⟩
    exact (key x).trans (key y).symm
theorem IsCut.exists_iterate_eq (h : IsCut m a j) {x y : ℕ} (hx : x < m) (hy : y < m) :
    ∃ k, (step m a j)^[k] x = y := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨k, hk⟩ := ((isCycleOn_iff a ⟨j, h.1⟩).2 h).exists_pow_eq' Set.finite_univ
    (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨y, hy⟩)
  exact ⟨k, by simpa [coe_iterate] using congrArg Fin.val hk⟩
theorem step_lt (hm : 0 < m) : step m a j x < m := Nat.mod_lt _ hm
theorem step_reflect (ha : a < m) (hj : j < m) (hx : x < m) :
    step m (m - 1 - a) (m - 1 - j) (m - 1 - x) = m - 1 - step m a j x := by
  have key : ∀ y < m, (y + a) % m = if y + a < m then y + a else y + a - m := by
    intro y hy
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have key' : ∀ y < m, (y + (m - 1 - a)) % m =
      if y + (m - 1 - a) < m then y + (m - 1 - a) else y + (m - 1 - a) - m := by
    intro y hy
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold step
  rw [key _ (by split_ifs <;> omega), key' _ (by split_ifs <;> omega)]
  split_ifs <;> omega
theorem IsCut.reflect (h : IsCut m a j) (ha : a < m) : IsCut m (m - 1 - a) (m - 1 - j) := by
  have hj := h.1
  refine ⟨by omega, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := h.exists_iterate_eq (x := m - 1 - x) (y := m - 1) (by omega) (by omega)
  have it : ∀ k, ∀ y < m, (step m (m - 1 - a) (m - 1 - j))^[k] (m - 1 - y) =
      m - 1 - (step m a j)^[k] y := by
    intro k
    induction k with
    | zero => intro y _; rfl
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_reflect ha hj hy,
        ih _ (step_lt (by omega))]
  refine ⟨k, ?_⟩
  have := it k (m - 1 - x) (by omega)
  rwa [hk, Nat.sub_self, show m - 1 - (m - 1 - x) = x by omega] at this
theorem exists_iterate_eq_mod (ha : a < m) (hj : j < m - a) :
    ∀ x < m, ∃ k, (step m a j)^[k] x = x % (m - a) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases h : x < m - a
    · exact ⟨0, (Nat.mod_eq_of_lt h).symm⟩
    · obtain ⟨k, hk⟩ := ih (x - (m - a)) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      have : step m a j x = x - (m - a) := by
        unfold step
        rw [if_neg (by omega), if_neg (by omega), Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [Function.iterate_succ_apply, this, hk]
      exact (Nat.mod_eq_sub_mod (by omega)).symm
theorem IsCut.of_return (h : IsCut (m - a) (a % (m - a)) j) (ha : a < m) : IsCut m a j := by
  have hj := h.1
  have one : ∀ x < m - a, ∃ k, (step m a j)^[k] x = step (m - a) (a % (m - a)) j x := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_iterate_eq_mod ha hj (step m a j x) (step_lt (by omega))
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, hk]
    unfold step
    set c := if x < j then x + 1 else if x = j then 0 else x with hc
    have hc' : c < m - a := by rw [hc]; split_ifs <;> omega
    rw [Nat.mod_eq_of_lt (by omega : c + a < m), Nat.add_mod_mod]
  have many : ∀ k, ∀ x < m - a,
      ∃ i, (step m a j)^[i] x = (step (m - a) (a % (m - a)) j)^[k] x := by
    intro k
    induction k with
    | zero => exact fun x _ => ⟨0, rfl⟩
    | succ k ih =>
      intro x hx
      obtain ⟨i, hi⟩ := one x hx
      obtain ⟨i', hi'⟩ := ih _ (step_lt (m := m - a) (a := a % (m - a)) (j := j) (x := x) (by omega))
      exact ⟨i' + i, by rw [Function.iterate_add_apply, hi, hi', Function.iterate_succ_apply]⟩
  refine ⟨by omega, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_iterate_eq_mod ha hj x hx
  obtain ⟨k', hk'⟩ := h.2 _ (Nat.mod_lt x (by omega : 0 < m - a))
  obtain ⟨i, hi⟩ := many k' _ (Nat.mod_lt x (by omega : 0 < m - a))
  exact ⟨i + k, by rw [Function.iterate_add_apply, hk, hi, hk']⟩
theorem IsCut.coprime (h : IsCut m a (m - 1)) : m.Coprime (a + 1) := by
  have hm := h.1
  have it : ∀ k, ∀ x < m, (step m a (m - 1))^[k] x ≡ x + k * (a + 1) [MOD m] := by
    intro k
    induction k with
    | zero => intro x _; simp [Nat.ModEq.refl]
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      refine (ih _ (step_lt (by omega))).trans ?_
      have : step m a (m - 1) x ≡ x + (a + 1) [MOD m] := by
        refine (Nat.mod_modEq _ _).trans ?_
        split_ifs with h1 h2
        · exact congrArg (· % m) (by ring)
        · have : x + (a + 1) = 0 + a + m := by omega
          rw [this]; exact (Nat.add_modEq_right).symm
        · omega
      exact (this.add_right _).trans (congrArg (· % m) (by ring))
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · obtain ⟨k, hk⟩ := h.2 1 h1
    have := it k 1 h1
    rw [hk] at this
    have d : m ∣ 1 + k * (a + 1) := (Nat.modEq_zero_iff_dvd).1 this.symm
    exact Nat.dvd_one.1 ((Nat.dvd_add_left ((Nat.gcd_dvd_right m (a + 1)).mul_left k)).1
      ((Nat.gcd_dvd_left m (a + 1)).trans d))
  · rw [show m = 1 by omega]; exact Nat.coprime_one_left _
def cuts (m a : ℕ) : Set ℕ := {j | IsCut m a j}
theorem finite_cuts (m a : ℕ) : (cuts m a).Finite := (Set.finite_Iio m).subset fun _ h => h.1
noncomputable def cutCount (m a : ℕ) : ℕ := (cuts m a).ncard
theorem cutCount_le_reflect (ha : a < m) : cutCount m a ≤ cutCount m (m - 1 - a) := by
  refine Set.ncard_le_ncard_of_injOn (fun j => m - 1 - j) (fun j hj => IsCut.reflect hj ha) ?_
    (finite_cuts _ _)
  intro i hi j hj h
  have hi := hi.1
  have hj := hj.1
  simp only at h
  omega
theorem cutCount_reflect (ha : a < m) : cutCount m (m - 1 - a) = cutCount m a := by
  refine le_antisymm ?_ (cutCount_le_reflect ha)
  have := cutCount_le_reflect (m := m) (a := m - 1 - a) (by omega)
  rwa [show m - 1 - (m - 1 - a) = a by omega] at this
theorem one_le_cutCount_zero (hm : 0 < m) : 1 ≤ cutCount m 0 := by
  refine (Set.ncard_pos (finite_cuts _ _)).2 ⟨m - 1, by omega, fun x hx => ⟨m - x, ?_⟩⟩
  have it : ∀ k, x + k < m → (step m 0 (m - 1))^[k] x = x + k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega), step, if_pos (by omega), add_zero,
        Nat.mod_eq_of_lt (by omega)]
      rfl
  rw [show m - x = (m - 1 - x) + 1 by omega, Function.iterate_succ_apply', it _ (by omega), step,
    if_neg (by omega), if_pos (by omega)]
  simp
theorem cutCount_add_le (ha : a < m) :
    cutCount (m - a) (a % (m - a)) + cutCount (a + 1) ((m - 1 - a) % (a + 1)) ≤
      cutCount m a + if (m + 1).Coprime (a + 1) then 1 else 0 := by
  set P := cuts (m - a) (a % (m - a)) with hP
  set Q := (fun j => m - 1 - j) '' cuts (a + 1) ((m - 1 - a) % (a + 1)) with hQ
  have hPs : P ⊆ cuts m a := fun j hj => IsCut.of_return hj ha
  have hQs : Q ⊆ cuts m a := by
    rintro _ ⟨j, hj, rfl⟩
    have h1 : IsCut m (m - 1 - a) j := by
      refine IsCut.of_return ?_ (by omega)
      rw [show m - (m - 1 - a) = a + 1 by omega]
      exact hj
    have := h1.reflect (by omega)
    rwa [show m - 1 - (m - 1 - a) = a by omega] at this
  have hQc : Q.ncard = cutCount (a + 1) ((m - 1 - a) % (a + 1)) := by
    refine Set.InjOn.ncard_image fun i hi j hj (h : m - 1 - i = m - 1 - j) => ?_
    have hi := hi.1
    have hj := hj.1
    omega
  have hPQ : P ∩ Q ⊆ {m - a - 1} := by
    rintro _ ⟨h1, j, hj, rfl⟩
    have h1 : m - 1 - j < m - a := h1.1
    have hj := hj.1
    simp only [Set.mem_singleton_iff]
    omega
  have hcard : (P ∩ Q).ncard ≤ if (m + 1).Coprime (a + 1) then 1 else 0 := by
    split_ifs with hc
    · exact (Set.ncard_le_ncard hPQ).trans (Set.ncard_singleton _).le
    · rw [Nat.le_zero, Set.ncard_eq_zero ((finite_cuts _ _).inter_of_left _)]
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hc ?_
      have hx1 : IsCut (m - a) (a % (m - a)) x := hx.1
      rw [hPQ hx] at hx1
      have h2 := hx1.coprime
      have h3 : (m - a).Coprime (a + 1) := by
        have e : a % (m - a) + 1 ≡ a + 1 [MOD m - a] := (Nat.mod_modEq _ _).add_right 1
        rw [Nat.Coprime, Nat.gcd_comm] at h2 ⊢
        rw [← e.gcd_eq]; exact h2
      rw [show m + 1 = (m - a) + (a + 1) by omega]
      exact (Nat.coprime_add_self_left).2 h3
  have := Set.ncard_union_add_ncard_inter P Q (finite_cuts _ _) ((finite_cuts _ _).image _)
  have hle := Set.ncard_le_ncard (Set.union_subset hPs hQs) (finite_cuts _ _)
  rw [← hQc]
  change P.ncard + Q.ncard ≤ (cuts m a).ncard + _
  omega
theorem IsCut.parity (h : IsCut m a j) : (Even j ↔ Even ((m - 1) * (a + 1))) := by
  have : NeZero m := ⟨by have := h.1; omega⟩
  have hc := (isCycleOn_iff a ⟨j, h.1⟩).2 h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := h.1; omega⟩
  have hadd : ∀ b : ℕ, Equiv.addRight (Fin.ofNat (n + 1) b) = finRotate (n + 1) ^ b := by
    intro b
    induction b with
    | zero => ext x; simp
    | succ b ih =>
      rw [pow_succ', ← ih]
      ext x
      simp only [Equiv.coe_addRight, Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add,
        Fin.val_ofNat, Nat.add_mod_mod, Fin.val_one', add_assoc]
      exact (((Nat.mod_modEq b (n + 1)).add_right 1).add_left x.val).symm
  have hs : Equiv.Perm.sign (cutShift (n + 1) a ⟨j, h.1⟩) = (-1) ^ (j + n * a) := by
    rw [cutShift, hadd, Equiv.Perm.sign_trans, Fin.sign_cycleRange, map_pow, sign_finRotate,
      ← pow_mul, Nat.add_sub_cancel, ← pow_add, add_comm]
  have hs' : Equiv.Perm.sign (cutShift (n + 1) a ⟨j, h.1⟩) = (-1) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e : cutShift (0 + 1) a ⟨j, h.1⟩ = 1 := Equiv.ext fun x => Subsingleton.elim (α := Fin 1) _ _
      rw [e]; simp
    · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      have hcyc : (cutShift (n + 1) a ⟨j, h.1⟩).IsCycle := by
        refine (Equiv.Perm.isCycle_iff_exists_isCycleOn).2 ⟨Set.univ, Set.nontrivial_univ, hc, ?_⟩
        simp
      have hsupp : (cutShift (n + 1) a ⟨j, h.1⟩).support = Finset.univ :=
        Finset.eq_univ_iff_forall.2 fun x => Equiv.Perm.mem_support.2
          (hc.apply_ne Set.nontrivial_univ (Set.mem_univ x))
      rw [hcyc.sign, hsupp, Finset.card_univ, Fintype.card_fin, pow_succ]
      simp
  have hp : Even (j + n * a) ↔ Even n := by
    have := hs.symm.trans hs'
    rcases Nat.even_or_odd (j + n * a) with h1 | h1 <;> rcases Nat.even_or_odd n with h2 | h2
    · exact iff_of_true h1 h2
    · rw [h1.neg_one_pow, h2.neg_one_pow] at this; exact absurd this (by decide)
    · rw [h1.neg_one_pow, h2.neg_one_pow] at this; exact absurd this (by decide)
    · exact iff_of_false (Nat.not_even_iff_odd.2 h1) (Nat.not_even_iff_odd.2 h2)
  rw [Nat.add_sub_cancel]
  simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one] at hp ⊢
  tauto
theorem isCut_mod_iff : IsCut m (a % m) j ↔ IsCut m a j := by
  have : step m (a % m) j = step m a j := funext fun x => by unfold step; rw [Nat.add_mod_mod]
  rw [IsCut, IsCut, this]
theorem two_mul_cutCount_le [NeZero m] (a : ℕ) :
    2 * cutCount m a ≤ (cutEnds m a).ncard + m % 2 := by
  set Z : Set (Fin m) := {j | IsCut m a j} with hZ
  have hval : Fin.val '' Z = cuts m a := by
    ext j
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun h => ⟨⟨j, h.1⟩, h, rfl⟩⟩
  have hZc : Z.ncard = cutCount m a := by
    rw [cutCount, ← hval, Set.ncard_image_of_injective _ Fin.val_injective]
  have hends : cutEnds m a = Z ∪ (· + 1) '' Z := by
    ext x
    simp only [cutEnds, isCycleOn_iff, hZ, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl | rfl⟩
      · exact .inl hj
      · exact .inr ⟨j, hj, rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact ⟨x, h, .inl rfl⟩
      · exact ⟨j, hj, .inr rfl⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hwrap : ∀ y ∈ Z, y + 1 ∈ Z → y.val = m - 1 ∧ m % 2 = 1 := by
    intro y hy hy1
    have p := (IsCut.parity hy).trans (IsCut.parity hy1).symm
    have hv : (y + 1).val = (y.val + 1) % m := by
      rw [Fin.val_add, show ((1 : Fin m) : ℕ) = 1 % m from Fin.val_ofNat .., Nat.add_mod_mod]
    rw [hv, Nat.even_iff, Nat.even_iff] at p
    have := y.2
    rcases Nat.lt_or_ge (y.val + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h] at p; omega
    · have e : y.val + 1 = m := by omega
      rw [e, Nat.mod_self] at p; omega
  have hinter : (Z ∩ (· + 1) '' Z).ncard ≤ m % 2 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [h, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)]
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨h1, y, hy, rfl⟩
      have := (hwrap y hy h1).2
      omega
    · rw [h]
      refine (Set.ncard_le_one (Set.toFinite _)).2 ?_
      rintro _ ⟨h1, y, hy, rfl⟩ _ ⟨h2, z, hz, rfl⟩
      rw [Fin.ext ((hwrap y hy h1).1.trans (hwrap z hz h2).1.symm)]
  have := Set.ncard_union_add_ncard_inter Z ((· + 1) '' Z) (Set.toFinite _) (Set.toFinite _)
  rw [← hends, Set.ncard_image_of_injective _ (add_left_injective 1), hZc] at this
  omega
theorem hasManyCuts_of_cutCount
    (H : ∀ m, 3 ≤ m → ∀ a, ∃ k < 3, m + 2 * (m % 2) < 4 * cutCount m ((a + k) % m)) :
    HasManyCuts := by
  intro m _ hm a
  obtain ⟨k, hk, h⟩ := H m hm a
  refine ⟨k, hk, ?_⟩
  have e : cutCount m ((a + k) % m) = cutCount m (a + k) :=
    congrArg Set.ncard (Set.ext fun _ => isCut_mod_iff)
  have := two_mul_cutCount_le (m := m) (a + k)
  omega
end CyclicCut
end
section
namespace CyclicCut
def fractions (m a : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ p.1 < m ∧ p.1.Coprime p.2 ∧ a * p.1 < m * p.2 ∧ m * p.2 < (a + 1) * p.1}
theorem finite_fractions (m a : ℕ) : (fractions m a).Finite := by
  refine ((Set.finite_Iio m).prod (Set.finite_Iio ((a + 1) * m))).subset ?_
  rintro ⟨y, x⟩ ⟨h0, h1, -, -, h4⟩
  simp only at h0 h1 h4
  refine ⟨h1, ?_⟩
  have h5 : (a + 1) * y ≤ (a + 1) * m := Nat.mul_le_mul_left _ h1.le
  have h6 : x ≤ m * x := Nat.le_mul_of_pos_left _ (by omega)
  exact h6.trans_lt (h4.trans_le h5)
theorem ncard_fractions_le_mod (m a : ℕ) :
    (fractions m a).ncard ≤ (fractions m (a % m)).ncard := by
  have ha := Nat.div_add_mod a m
  set d := a / m
  set r := a % m
  have hx : ∀ y x : ℕ, (y, x) ∈ fractions m a → d * y ≤ x := by
    rintro y x ⟨h0, h1, -, h3, -⟩
    simp only at h0 h1 h3
    rw [← ha] at h3
    by_contra! h
    nlinarith
  refine Set.ncard_le_ncard_of_injOn (fun p => (p.1, p.2 - d * p.1)) ?_ ?_ (finite_fractions _ _)
  · rintro ⟨y, x⟩ h
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (hx y x h)
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    simp only [Nat.add_sub_cancel_left] at h0 h1 h2 h3 h4 ⊢
    refine ⟨h0, h1, ?_, ?_, ?_⟩
    · simpa [Nat.coprime_mul_right_add_right, Nat.add_comm] using h2
    · simp only; rw [← ha] at h3; nlinarith
    · simp only; rw [← ha] at h4; nlinarith
  · rintro ⟨y, x⟩ h ⟨y', x'⟩ h' e
    have h1 := hx y x h
    have h2 := hx y' x' h'
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨rfl, e⟩ := e
    exact ⟨rfl, by omega⟩
theorem fractions_zero (m : ℕ) : fractions m 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨y, x⟩ ⟨h0, h1, -, h3, h4⟩
  simp only at h0 h1 h3 h4
  have : 0 < x := Nat.pos_of_ne_zero fun h => by simp [h] at h3
  nlinarith
theorem fractions_pred {m : ℕ} (hm : 0 < m) : fractions m (m - 1) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨y, x⟩ ⟨h0, h1, -, h3, h4⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0 h1 h3 h4
  have : x < y := lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
  nlinarith
theorem ncard_fractions_le {m a : ℕ} (h1 : 1 ≤ a) (h2 : a + 2 ≤ m) :
    (fractions m a).ncard + (if (m + 1).Coprime (a + 1) then 1 else 0) ≤
      (fractions (m - a) a).ncard + (fractions (a + 1) (m - 1 - a)).ncard + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = a + n + 2 := ⟨m - a - 2, by omega⟩
  rw [show a + n + 2 - a = n + 2 by omega, show a + n + 2 - 1 - a = n + 1 by omega]
  let g : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 - p.2, p.2)
  have hlt : ∀ y x : ℕ, (y, x) ∈ fractions (a + n + 2) a → 0 < x ∧ x < y := by
    rintro y x ⟨h0, h1', -, h3, h4⟩
    simp only at h0 h1' h3 h4
    refine ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h3, ?_⟩
    by_contra! h
    nlinarith
  let P : Set (ℕ × ℕ) := {p | p ∈ fractions (a + n + 2) a ∧ (n + 2) * p.2 < (a + 1) * (p.1 - p.2)}
  let Q : Set (ℕ × ℕ) := {p | p ∈ fractions (a + n + 2) a ∧ (a + 1) * (p.1 - p.2) < (n + 2) * p.2}
  let R : Set (ℕ × ℕ) := {p | p ∈ fractions (a + n + 2) a ∧ (n + 2) * p.2 = (a + 1) * (p.1 - p.2)}
  have hcover : fractions (a + n + 2) a ⊆ P ∪ Q ∪ R := by
    intro p hp
    rcases lt_trichotomy ((n + 2) * p.2) ((a + 1) * (p.1 - p.2)) with h | h | h
    · exact .inl (.inl ⟨hp, h⟩)
    · exact .inr ⟨hp, h⟩
    · exact .inl (.inr ⟨hp, h⟩)
  have hP : P.ncard ≤ (fractions (n + 2) a).ncard := by
    refine Set.ncard_le_ncard_of_injOn g ?_ ?_ (finite_fractions _ _)
    · rintro ⟨y, x⟩ ⟨hp, h⟩
      obtain ⟨hx0, hxy⟩ := hlt y x hp
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hxy
      obtain ⟨h0, h1', hc, h3, h4⟩ := hp
      simp only [show x + u + 1 - x = u + 1 by omega] at h0 h1' hc h3 h4 h ⊢
      have h5 : a * (u + 1) < (n + 2) * x := by nlinarith
      refine ⟨by simp [g], ?_, ?_, ?_, ?_⟩
      · simp only [g, show x + u + 1 - x = u + 1 by omega]
        by_contra! h6
        have : a < x := by
          by_contra! h7
          nlinarith
        omega
      · simp only [g, show x + u + 1 - x = u + 1 by omega]
        rwa [show x + u + 1 = (u + 1) + x by omega, Nat.coprime_add_self_left] at hc
      · simpa only [g, show x + u + 1 - x = u + 1 by omega] using h5
      · simpa only [g, show x + u + 1 - x = u + 1 by omega] using h
    · rintro ⟨y, x⟩ ⟨hp, -⟩ ⟨y', x'⟩ ⟨hp', -⟩ e
      have := hlt _ _ hp
      have := hlt _ _ hp'
      simp only [g, Prod.mk.injEq] at e ⊢
      omega
  have hQ : Q.ncard ≤ (fractions (a + 1) (n + 1)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun p => (g p).swap) ?_ ?_ (finite_fractions _ _)
    · rintro ⟨y, x⟩ ⟨hp, h⟩
      obtain ⟨hx0, hxy⟩ := hlt y x hp
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hxy
      obtain ⟨h0, h1', hc, h3, h4⟩ := hp
      simp only [show x + u + 1 - x = u + 1 by omega] at h0 h1' hc h3 h4 h ⊢
      have h5 : (n + 1) * x < (a + 1) * (u + 1) := by nlinarith
      refine ⟨hx0, ?_, ?_, ?_, ?_⟩
      · simp only [g, Prod.swap]
        by_contra! h6
        have : n + 1 < u + 1 := by
          by_contra! h7
          nlinarith
        omega
      · simp only [g, Prod.swap, show x + u + 1 - x = u + 1 by omega]
        rw [show x + u + 1 = (u + 1) + x by omega, Nat.coprime_add_self_left] at hc
        exact hc.symm
      · simpa only [g, Prod.swap, show x + u + 1 - x = u + 1 by omega] using h5
      · simpa only [g, Prod.swap, show x + u + 1 - x = u + 1 by omega] using h
    · rintro ⟨y, x⟩ ⟨hp, -⟩ ⟨y', x'⟩ ⟨hp', -⟩ e
      have := hlt _ _ hp
      have := hlt _ _ hp'
      simp only [g, Prod.swap, Prod.mk.injEq] at e ⊢
      omega
  have hR : R.ncard + (if (a + n + 2 + 1).Coprime (a + 1) then 1 else 0) ≤ 1 := by
    have hR1 : ∀ y x : ℕ, (y, x) ∈ R → ∃ g, n + 2 = g * (y - x) ∧ a + 1 = g * x := by
      rintro y x ⟨hp, h⟩
      obtain ⟨hx0, hxy⟩ := hlt y x hp
      have hc : (y - x).Coprime x := by
        have := hp.2.2.1
        simp only at this
        rwa [show y = (y - x) + x by omega, Nat.coprime_add_self_left] at this
      simp only at h
      obtain ⟨c, hc'⟩ : x ∣ a + 1 :=
        hc.symm.dvd_of_dvd_mul_right ⟨n + 2, by rw [← h]; ring⟩
      refine ⟨c, ?_, by rw [hc']; ring⟩
      rw [hc'] at h
      exact Nat.eq_of_mul_eq_mul_right hx0 (by rw [h]; ring)
    split_ifs with hg
    · have : R = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 ?_
        rintro ⟨y, x⟩ h
        obtain ⟨g, e1, e2⟩ := hR1 y x h
        have hc : (n + 2).Coprime (a + 1) := by
          rwa [show a + n + 2 + 1 = (n + 2) + (a + 1) by omega, Nat.coprime_add_self_left] at hg
        have hg1 : g = 1 := Nat.eq_one_of_dvd_coprimes hc ⟨_, e1⟩ ⟨_, e2⟩
        have hy : y < a + n + 2 := h.1.2.1
        have := hlt y x h.1
        subst hg1
        omega
      simp [this]
    · rw [add_zero, Set.ncard_le_one ((finite_fractions _ _).subset fun p (h : p ∈ R) => h.1)]
      rintro ⟨y, x⟩ h ⟨y', x'⟩ h'
      have hxy := hlt y x h.1
      have hxy' := hlt y' x' h'.1
      have hc : (y - x).Coprime x := by
        have := h.1.2.2.1
        simp only at this
        rwa [show y = (y - x) + x by omega, Nat.coprime_add_self_left] at this
      have hc' : (y' - x').Coprime x' := by
        have := h'.1.2.2.1
        simp only at this
        rwa [show y' = (y' - x') + x' by omega, Nat.coprime_add_self_left] at this
      obtain ⟨g, e1, e2⟩ := hR1 y x h
      obtain ⟨g', e1', e2'⟩ := hR1 y' x' h'
      have hgg : g = g' := by
        have h1 : (n + 2).gcd (a + 1) = g := by rw [e1, e2, Nat.gcd_mul_left, hc, mul_one]
        have h2 : (n + 2).gcd (a + 1) = g' := by rw [e1', e2', Nat.gcd_mul_left, hc', mul_one]
        exact h1.symm.trans h2
      subst hgg
      have hg0 : 0 < g := Nat.pos_of_ne_zero fun h => by simp [h] at e2
      have h1 := Nat.eq_of_mul_eq_mul_left hg0 (e1.symm.trans e1')
      have h2 := Nat.eq_of_mul_eq_mul_left hg0 (e2.symm.trans e2')
      simp only [Prod.mk.injEq]
      omega
  have hfin : (P ∪ Q ∪ R).Finite := (finite_fractions (a + n + 2) a).subset (by
    rintro p ((h | h) | h) <;> exact h.1)
  have h3 := Set.ncard_le_ncard hcover hfin
  have h4 := Set.ncard_union_le (P ∪ Q) R
  have h5 := Set.ncard_union_le P Q
  omega
theorem ncard_fractions_lt : ∀ m a : ℕ, a < m → (fractions m a).ncard < cutCount m a := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a ha
    have hbase := one_le_cutCount_zero (m := m) (by omega)
    rcases Nat.eq_zero_or_pos a with rfl | h1
    · rw [fractions_zero, Set.ncard_empty]; omega
    rcases Nat.lt_or_ge (a + 1) m with h2 | h2
    · have r := ncard_fractions_le h1 (by omega : a + 2 ≤ m)
      have r' := cutCount_add_le ha
      have i1 := ih (m - a) (by omega) _ (Nat.mod_lt a (by omega))
      have i2 := ih (a + 1) (by omega) _ (Nat.mod_lt (m - 1 - a) (by omega))
      have s1 := ncard_fractions_le_mod (m - a) a
      have s2 := ncard_fractions_le_mod (a + 1) (m - 1 - a)
      omega
    · obtain rfl : a = m - 1 := by omega
      have := cutCount_reflect (m := m) (a := 0) (by omega)
      rw [Nat.sub_zero] at this
      rw [fractions_pred (by omega), Set.ncard_empty, this]
      omega
end CyclicCut
end
section
namespace CyclicCut
def HasDiscrepancy (k : ℕ) (D : ℚ) : Prop :=
  ∀ α β : ℚ, (β - α) * (k.totient / k) - D ≤
    ({t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard : ℚ)
def column (m a p q k : ℕ) : Set (ℕ × ℕ) := {z | z ∈ fractions m a ∧ q * z.2 = p * z.1 + k}
theorem le_ncard_column {m a p q s k : ℕ} {D : ℚ} (hD : HasDiscrepancy k D) (hq : 0 < q)
    (hs : 0 < s) (hk : 0 < k) (hpq : p.Coprime q) (hr : q * a = p * m + s) (hm : 0 < m) :
    (m / q : ℚ) * (min 1 (k / s : ℚ) - k / (s + q)) * (k.totient / k) - D ≤
      ((column m a p q k).ncard : ℚ) := by
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, q * u - p * v = 1 := by
    obtain ⟨b, c, h⟩ := Nat.isCoprime_iff_coprime.2 hpq
    exact ⟨c, -b, by linear_combination h⟩
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  let α : ℚ := (m * k / (s + q) - k * v) / q
  let β : ℚ := (m * min 1 (k / s : ℚ) - k * v) / q
  have hαβ : (m / q : ℚ) * (min 1 (k / s : ℚ) - k / (s + q)) = β - α := by
    simp only [α, β]; field_simp; ring
  rw [hαβ]
  refine (hD α β).trans ?_
  norm_cast
  have key : ∀ t : ℤ, α < t → t < β → (m * k : ℤ) < (s + q) * (k * v + t * q) ∧
      (s * (k * v + t * q) : ℤ) < m * k ∧ (k * v + t * q : ℤ) < m := by
    intro t h1 h2
    simp only [α, β] at h1 h2
    rw [div_lt_iff₀ hq', sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)] at h1
    rw [lt_div_iff₀ hq', lt_sub_iff_add_lt] at h2
    refine ⟨?_, ?_, ?_⟩
    · have : (m * k : ℚ) < (s + q) * (k * v + t * q) := by linarith
      exact_mod_cast this
    · have h3 : (t * q + k * v : ℚ) < m * (k / s) :=
        h2.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hm'.le)
      rw [← mul_div_assoc, lt_div_iff₀ hs'] at h3
      have : (s * (k * v + t * q) : ℚ) < m * k := by linarith
      exact_mod_cast this
    · have h3 : (t * q + k * v : ℚ) < m * 1 :=
        h2.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hm'.le)
      have : (k * v + t * q : ℚ) < m := by linarith
      exact_mod_cast this
  have pos : ∀ t : ℤ, α < t → t < β → 0 < k * v + t * q ∧ 0 < k * u + t * p := by
    intro t h1 h2
    obtain ⟨h3, -, -⟩ := key t h1 h2
    have hy : (0 : ℤ) < k * v + t * q := by
      by_contra! h
      have : (0 : ℤ) ≤ m * k := by positivity
      nlinarith
    refine ⟨hy, ?_⟩
    have : (q : ℤ) * (k * u + t * p) = p * (k * v + t * q) + k := by linear_combination k * huv
    by_contra! h
    have h4 : (0 : ℤ) ≤ p * (k * v + t * q) := by positivity
    have h5 : (q : ℤ) * (k * u + t * p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    omega
  refine Set.ncard_le_ncard_of_injOn
    (fun t : ℤ => ((k * v + t * q).toNat, (k * u + t * p).toNat)) ?_ ?_
    ((finite_fractions m a).subset fun _ h => h.1)
  · rintro t ⟨h1, h2, hc⟩
    obtain ⟨h3, h4, h5⟩ := key t h1 h2
    obtain ⟨h6, h7⟩ := pos t h1 h2
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h6.le
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le h7.le
    have hyx : (q : ℤ) * x = p * y + k := by rw [← hx, ← hy]; linear_combination k * huv
    have hr' : (q * a : ℤ) = p * m + s := by exact_mod_cast hr
    have hqz : (0 : ℤ) < q := by exact_mod_cast hq
    simp only [hy, hx, Int.toNat_natCast] at h3 h4 h5 h6 ⊢
    refine ⟨⟨by exact_mod_cast h6, by exact_mod_cast h5, ?_, ?_, ?_⟩, by exact_mod_cast hyx⟩
    · obtain ⟨b, c, hbc⟩ := hc
      refine Nat.isCoprime_iff_coprime.1 ⟨b * u - c * p, c * q - b * v, ?_⟩
      have ht : t = u * y - v * x := by rw [← hx, ← hy]; linear_combination (-t) * huv
      simp only
      linear_combination hbc + c * hyx - b * ht
    · have : (q : ℤ) * (a * y) < q * (m * x) := by
        have e1 : (q : ℤ) * (a * y) = p * m * y + s * y := by linear_combination (y : ℤ) * hr'
        have e2 : (q : ℤ) * (m * x) = p * m * y + m * k := by linear_combination (m : ℤ) * hyx
        rw [e1, e2]; omega
      exact_mod_cast lt_of_mul_lt_mul_left this hqz.le
    · have : (q : ℤ) * (m * x) < q * ((a + 1) * y) := by
        have e1 : (q : ℤ) * ((a + 1) * y) = p * m * y + (s + q) * y := by
          linear_combination (y : ℤ) * hr'
        have e2 : (q : ℤ) * (m * x) = p * m * y + m * k := by linear_combination (m : ℤ) * hyx
        rw [e1, e2]; omega
      exact_mod_cast lt_of_mul_lt_mul_left this hqz.le
  · rintro t ⟨h1, h2, -⟩ t' ⟨h1', h2', -⟩ e
    have h3 := (pos t h1 h2).1
    have h3' := (pos t' h1' h2').1
    simp only [Prod.mk.injEq] at e
    have h4 : (k * v + t * q : ℤ) = k * v + t' * q := by omega
    have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    exact mul_right_cancel₀ hqz (add_left_cancel h4)
theorem sum_le_ncard_fractions {m a p q s : ℕ} (D : ℕ → ℚ) (K : Finset ℕ)
    (hD : ∀ k ∈ K, HasDiscrepancy k (D k)) (hK : ∀ k ∈ K, 0 < k) (hq : 0 < q) (hs : 0 < s)
    (hpq : p.Coprime q) (hr : q * a = p * m + s) (hm : 0 < m) :
    ∑ k ∈ K, ((m / q : ℚ) * (min 1 (k / s : ℚ) - k / (s + q)) * (k.totient / k) - D k) ≤
      ((fractions m a).ncard : ℚ) := by
  classical
  have hfin : ∀ k, (column m a p q k).Finite := fun k =>
    (finite_fractions m a).subset fun _ h => h.1
  refine (Finset.sum_le_sum fun k hk =>
    le_ncard_column (hD k hk) hq hs (hK k hk) hpq hr hm).trans ?_
  norm_cast
  calc ∑ k ∈ K, (column m a p q k).ncard = ∑ k ∈ K, (hfin k).toFinset.card :=
        Finset.sum_congr rfl fun k _ => Set.ncard_eq_toFinset_card _ (hfin k)
    _ = (K.biUnion fun k => (hfin k).toFinset).card := by
        refine (Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun z hz hz' => hij ?_).symm
        have h1 := ((hfin i).mem_toFinset.1 hz).2
        have h2 := ((hfin j).mem_toFinset.1 hz').2
        omega
    _ ≤ (finite_fractions m a).toFinset.card := by
        refine Finset.card_le_card fun z hz => ?_
        obtain ⟨k, -, h⟩ := Finset.mem_biUnion.1 hz
        exact (finite_fractions m a).mem_toFinset.2 ((hfin k).mem_toFinset.1 h).1
    _ = (fractions m a).ncard := (Set.ncard_eq_toFinset_card _ _).symm
end CyclicCut
end
section
namespace CyclicCut
def defect (k n : ℕ) : ℤ := n * k.totient - k * Nat.count (Nat.Coprime k) n
theorem count_add_mul (k n i : ℕ) :
    Nat.count (Nat.Coprime k) (n + i * k) = Nat.count (Nat.Coprime k) n + i * k.totient := by
  have h := (Nat.periodic_coprime k).card_filter_Ico_add_mul_eq n i
  rw [Nat.count_eq_card_filter_range, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le n) (Nat.le_add_right n (i * k)), Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), h,
    ← Finset.range_eq_Ico, ← Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range _ k,
    ← Nat.totient_eq_card_coprime]
theorem defect_mod (k n : ℕ) : defect k n = defect k (n % k) := by
  conv_lhs => rw [← Nat.mod_add_div n k, mul_comm k]
  unfold defect
  rw [count_add_mul]
  push_cast
  ring
theorem hasDiscrepancy_of_defect {k : ℕ} (hk : 0 < k) {lo hi : ℤ} {D : ℚ}
    (h : ∀ n < k, lo ≤ defect k n ∧ defect k n ≤ hi) (hD : (k.totient + hi - lo : ℚ) ≤ k * D) :
    HasDiscrepancy k D := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hall : ∀ n, lo ≤ defect k n ∧ defect k n ≤ hi := fun n => by
    rw [defect_mod]; exact h _ (Nat.mod_lt _ hk)
  have hlohi : (lo : ℚ) ≤ hi := by exact_mod_cast (hall 0).1.trans (hall 0).2
  intro α β
  rcases le_or_gt β α with hle | hlt
  · have h1 : (β - α) * (k.totient / k : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ D := by
      by_contra! h3
      have : (k : ℚ) * D < 0 := mul_neg_of_pos_of_neg hk' h3
      have : (0 : ℚ) ≤ k.totient := by positivity
      linarith
    have h3 : (0 : ℚ) ≤ ({t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard : ℚ) := by positivity
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 ≤ ⌊α⌋ + N * k := by
    refine ⟨⌊α⌋.natAbs, ?_⟩
    have : (⌊α⌋.natAbs : ℤ) ≤ ⌊α⌋.natAbs * k := le_mul_of_one_le_right (by positivity) (by omega)
    omega
  obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le hN
  have hαβ : ⌊α⌋ < ⌈β⌉ := by
    have : (⌊α⌋ : ℚ) < ⌈β⌉ := (Int.floor_le α).trans_lt (hlt.trans_le (Int.le_ceil β))
    exact_mod_cast this
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ⌈β⌉ = ⌊α⌋ + 1 + L := by
    obtain ⟨L, hL⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌈β⌉ - ⌊α⌋ - 1)
    exact ⟨L, by omega⟩
  have hcount : Nat.count (Nat.Coprime k) (A + 1 + L) - Nat.count (Nat.Coprime k) (A + 1) ≤
      {t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard := by
    rw [Nat.count_add, Nat.add_sub_cancel_left, Nat.count_eq_card_filter_range,
      ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun x : ℕ => (⌊α⌋ + 1 + x : ℤ)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
      refine ⟨?_, ?_, ?_⟩
      · have := Int.lt_floor_add_one α
        have : (0 : ℚ) ≤ x := by positivity
        push_cast; linarith
      · exact Int.lt_ceil.1 (by omega)
      · have h1 : IsCoprime (k : ℤ) ((A + 1 + x : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hx.2
        have h2 : ((A + 1 + x : ℕ) : ℤ) = (⌊α⌋ + 1 + x) + N * k := by push_cast; omega
        rw [h2] at h1
        exact (IsCoprime.add_mul_right_right_iff.1 h1).symm
    · intro x _ y _ hxy
      simp only at hxy
      omega
    · refine (Set.finite_Ioo ⌊α⌋ ⌈β⌉).subset ?_
      rintro t ⟨h1, h2, -⟩
      exact ⟨Int.floor_lt.2 h1, Int.lt_ceil.2 h2⟩
  have h1 := (hall (A + 1 + L)).2
  have h2 := (hall (A + 1)).1
  have hmono : Nat.count (Nat.Coprime k) (A + 1) ≤ Nat.count (Nat.Coprime k) (A + 1 + L) :=
    Nat.count_monotone _ (by omega)
  set c := {t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard
  have h3 : ((L : ℤ) * k.totient : ℤ) - k * c ≤ hi - lo := by
    unfold defect at h1 h2
    have h4 : (Nat.count (Nat.Coprime k) (A + 1 + L) : ℤ) -
        Nat.count (Nat.Coprime k) (A + 1) ≤ c := by omega
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℤ) ≤ k)
    push_cast at h1 h2
    linarith
  have h4 : β - α ≤ L + 1 := by
    have h5 := Int.le_ceil β
    have h6 := Int.floor_le α
    rw [hL] at h5
    push_cast at h5
    linarith
  have h5 : ((L : ℚ) * k.totient) - k * c ≤ hi - lo := by exact_mod_cast h3
  have h6 : (β - α) * k.totient ≤ (L + 1) * k.totient :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ hk']
  linarith
end CyclicCut
end
section
namespace CyclicCut
def Enough (m a : ℕ) : Prop := m + 2 * (m % 2) < 4 * cutCount m a
def IsGood (q s m : ℕ) : Prop :=
  ∀ a p : ℕ, a < m → p.Coprime q → q * a = p * m + s → Enough m a
def slope (q s k : ℕ) : ℚ := (min 1 (k / s : ℚ) - k / (s + q)) * (k.totient / k) / q
theorem isGood_of_le {q s M m : ℕ} (D : ℕ → ℚ) (K : Finset ℕ)
    (hD : ∀ k ∈ K, HasDiscrepancy k (D k)) (hK : ∀ k ∈ K, 0 < k) (hq : 0 < q) (hs : 0 < s)
    (hslope : 1 / 4 ≤ ∑ k ∈ K, slope q s k)
    (hM : (M + 2 : ℚ) < 4 * (1 + (∑ k ∈ K, slope q s k) * M - ∑ k ∈ K, D k)) (hMm : M ≤ m) :
    IsGood q s m := by
  intro a p ha hpq hr
  have h1 := sum_le_ncard_fractions D K hD hK hq hs hpq hr (by omega)
  have h2 : ∑ k ∈ K, ((m / q : ℚ) * (min 1 (k / s : ℚ) - k / (s + q)) * (k.totient / k) - D k) =
      (∑ k ∈ K, slope q s k) * m - ∑ k ∈ K, D k := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by unfold slope; ring
  have h3 : ((fractions m a).ncard : ℚ) + 1 ≤ cutCount m a := by
    exact_mod_cast ncard_fractions_lt m a ha
  have h4 : (M : ℚ) ≤ m := by exact_mod_cast hMm
  have h5 : (m + 2 : ℚ) < 4 * cutCount m a := by
    rw [h2] at h1
    nlinarith
  have h6 : m + 2 < 4 * cutCount m a := by exact_mod_cast h5
  unfold Enough
  omega
theorem Enough.of_isGood {q s m : ℕ} (h : IsGood q s m) (hq : 0 < q) (hs : s < m) {a p : ℤ}
    (hpq : IsCoprime p q) (e : q * a - p * m = s) : Enough m (a % m).toNat := by
  have hm : (0 : ℤ) < m := by omega
  have hb0 := Int.emod_nonneg a hm.ne'
  have hb1 := Int.emod_lt_of_pos a hm
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hb0
  have hab := Int.emod_add_mul_ediv a m
  rw [hb] at hb1 hab ⊢
  have e' : (q : ℤ) * b - (p - q * (a / m)) * m = s := by
    linear_combination e + q * hab
  have hp0 : 0 ≤ p - q * (a / m) := by
    by_contra! hneg
    have h1 : (p - q * (a / m)) * m ≤ -1 * m := mul_le_mul_of_nonneg_right (by omega) hm.le
    have h2 : (0 : ℤ) ≤ q * b := by positivity
    omega
  obtain ⟨p', hp'⟩ := Int.eq_ofNat_of_zero_le hp0
  rw [hp'] at e'
  refine h b p' (by simpa using hb1) ?_ (by zify; linarith)
  rw [← Nat.isCoprime_iff_coprime, ← hp', sub_eq_add_neg, ← mul_neg]
  exact IsCoprime.add_mul_left_left hpq _
theorem Enough.of_isGood' {q s m : ℕ} (h : IsGood q s m) (hq : 0 < q) (hs : s < m) {a p : ℤ}
    (hpq : IsCoprime p q) (e : p * m - q * a = s + q) : Enough m (a % m).toNat := by
  have hm : (0 : ℤ) < m := by omega
  have h1 := Enough.of_isGood (a := -1 - a) (p := -p) h hq hs hpq.neg_left (by linear_combination e)
  have hb0 := Int.emod_nonneg a hm.ne'
  have hb1 := Int.emod_lt_of_pos a hm
  have h2 : (-1 - a) % m = m - 1 - a % m := by
    have hab := Int.emod_add_mul_ediv a m
    rw [show -1 - a = (m - 1 - a % m) + m * (-1 - a / m) by linear_combination hab,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h2] at h1
  unfold Enough at h1 ⊢
  rwa [show (m - 1 - a % m : ℤ).toNat = m - 1 - (a % m).toNat by omega,
    cutCount_reflect (by omega)] at h1
theorem exists_shift_of_isGood {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (H : ∀ q : ℕ, 0 < q → q ≤ Q → ∀ r : ℤ, |2 * r + 3 * q| * (Q + 1) ≤ 2 * m →
      ∃ k : ℕ, k < 3 ∧ ∃ s : ℕ, s < m ∧ IsGood q s m ∧
        (r + k * q = s ∨ -r - (k + 1) * q = s)) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  obtain ⟨x, hx, hxQ⟩ := Real.exists_rat_abs_sub_le_and_den_le ((2 * a + 3) / (2 * m) : ℝ) hQ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hbound : |2 * ((x.den : ℤ) * a - x.num * m) + 3 * (x.den : ℤ)| * (Q + 1) ≤ 2 * (m : ℤ) := by
    have h1 : ((2 * a + 3) / (2 * m) - (x : ℝ)) =
        (2 * (x.den * a - x.num * m) + 3 * x.den) / (2 * m * x.den) := by
      rw [Rat.cast_def]; field_simp; ring
    rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m * x.den),
      div_le_div_iff₀ (by positivity) (by positivity)] at hx
    have h2 : |(2 * (x.den * a - x.num * m) + 3 * x.den : ℝ)| * (Q + 1) ≤ 2 * m := by
      refine le_of_mul_le_mul_right ?_ hq'
      linarith
    exact_mod_cast h2
  obtain ⟨k, hk, s, hs, hg, h⟩ := H x.den x.den_pos hxQ _ hbound
  have hcop : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact x.reduced
  have hcast : (a + k) % m = (((a + k : ℕ) : ℤ) % m).toNat := by omega
  refine ⟨k, hk, ?_⟩
  rw [hcast]
  rcases h with h | h
  · exact Enough.of_isGood hg x.den_pos hs hcop (by push_cast; linear_combination h)
  · exact Enough.of_isGood' hg x.den_pos hs hcop (by push_cast; linear_combination h)
end CyclicCut
end
section
namespace CyclicCut
structure IsTable (W N : ℕ) (S G E : ℕ → ℕ) : Prop where
  pos : 0 < W
  zero : S 0 = 0
  sum : ∀ k < N, S (k + 1) = S k + k.totient
  quot : ∀ k < N, k * G (k + 1) ≤ k * G k + W * k.totient
  disc : ∀ k < N, 0 < k → HasDiscrepancy k (((E (k + 1) : ℚ) - E k) / W)
variable {W N : ℕ} {S G E : ℕ → ℕ}
theorem IsTable.sum_slope_le (h : IsTable W N S G E) {q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hN : s + q ≤ N) :
    (S s : ℚ) / (s * (s + q)) + ((G (s + q) : ℚ) - G s) / (W * q) -
      ((S (s + q) : ℚ) - S s) / (q * (s + q)) ≤ ∑ k ∈ Finset.Ico 1 (s + q), slope q s k := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hW : (0 : ℚ) < W := by exact_mod_cast h.pos
  have low : ∀ i, 1 ≤ i → i ≤ s →
      ∑ k ∈ Finset.Ico 1 i, slope q s k = (S i : ℚ) / (s * (s + q)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have := h.sum 0 (by omega)
      simp [this, h.zero]
    | succ i hi ih =>
      intro his
      have hi' : (0 : ℚ) < i := by exact_mod_cast hi
      have hle : (i / s : ℚ) ≤ 1 := by
        rw [div_le_one hs']; exact_mod_cast (by omega : i ≤ s)
      rw [Finset.sum_Ico_succ_top hi, ih (by omega), h.sum i (by omega), slope, min_eq_right hle]
      push_cast
      field_simp
      ring
  have high : ∀ i, s ≤ i → i ≤ s + q →
      (S s : ℚ) / (s * (s + q)) + ((G i : ℚ) - G s) / (W * q) -
        ((S i : ℚ) - S s) / (q * (s + q)) ≤ ∑ k ∈ Finset.Ico 1 i, slope q s k := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [low s hs le_rfl]; simp
    | succ i hi ih =>
      intro his
      have hi' : (0 : ℚ) < i := by exact_mod_cast (by omega : 0 < i)
      have hle : 1 ≤ (i / s : ℚ) := by
        rw [one_le_div hs']; exact_mod_cast hi
      rw [Finset.sum_Ico_succ_top (by omega), slope, min_eq_left hle, h.sum i (by omega)]
      have h1 := ih (by omega)
      have h2 : (i : ℚ) * G (i + 1) ≤ i * G i + W * i.totient := by
        exact_mod_cast h.quot i (by omega)
      have h3 : ((G (i + 1) : ℚ) - G i) / (W * q) ≤ i.totient / i / q := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h4 : (1 - i / (s + q) : ℚ) * (i.totient / i) / q =
          i.totient / i / q - i.totient / (q * (s + q)) := by field_simp
      rw [h4]
      push_cast
      have h5 : ((G (i + 1) : ℚ) - G s) / (W * q) =
          ((G i : ℚ) - G s) / (W * q) + ((G (i + 1) : ℚ) - G i) / (W * q) := by ring
      have h6 : ((S i : ℚ) + i.totient - S s) / (q * (s + q)) =
          ((S i : ℚ) - S s) / (q * (s + q)) + i.totient / (q * (s + q)) := by ring
      rw [h5, h6]
      linarith
  exact high (s + q) (by omega) le_rfl
theorem IsTable.sum_disc (h : IsTable W N S G E) {i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.Ico 1 i, (((E (k + 1) : ℚ) - E k) / W) ≤ (E i : ℚ) / W := by
  have hW : (0 : ℚ) < W := by exact_mod_cast h.pos
  have : ∑ k ∈ Finset.Ico 1 i, (((E (k + 1) : ℚ) - E k) / W) = ((E i : ℚ) - E 1) / W := by
    rw [← Finset.sum_div, Finset.sum_Ico_sub (fun k => (E k : ℚ)) hi]
  rw [this]
  gcongr
  have : (0 : ℚ) ≤ E 1 := by positivity
  linarith
def goodAt (W N : ℕ) (S G E : ℕ → ℕ) (M q s : ℕ) : Bool :=
  let c := s * (s + q)
  let P := W * q * c
  let A := W * (s + q) * S s + c * G (s + q)
  let B := c * G s + W * s * S (s + q)
  Nat.ble 1 s && (Nat.ble (s + q) N && (Nat.ble (s + 1) M && (Nat.ble (P + 4 * B) (4 * A) &&
    Nat.blt ((M + 2) * P + 4 * (E (s + q) * (q * c)) + 4 * B * M) (4 * P + 4 * A * M))))
theorem IsTable.isGood_of_goodAt (h : IsTable W N S G E) {M m q s : ℕ} (hq : 0 < q)
    (hg : goodAt W N S G E M q s = true) (hMm : M ≤ m) : IsGood q s m ∧ s < m := by
  simp only [goodAt, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hg
  obtain ⟨hs, hN, hsM, h1, h2⟩ := hg
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hW : (0 : ℚ) < W := by exact_mod_cast h.pos
  have hsl := h.sum_slope_le hq hs hN
  have hE := h.sum_disc (i := s + q) (by omega)
  set P : ℚ := W * q * (s * (s + q)) with hP
  have hP0 : 0 < P := by positivity
  set A : ℚ := W * (s + q) * S s + s * (s + q) * G (s + q) with hA
  set B : ℚ := s * (s + q) * G s + W * s * S (s + q) with hB
  have e : (S s : ℚ) / (s * (s + q)) + ((G (s + q) : ℚ) - G s) / (W * q) -
      ((S (s + q) : ℚ) - S s) / (q * (s + q)) = (A - B) / P := by
    rw [hA, hB, hP]; field_simp; ring
  rw [e] at hsl
  have h1' : P + 4 * B ≤ 4 * A := by rw [hP, hA, hB]; exact_mod_cast h1
  have h2' : (M + 2) * P + 4 * (E (s + q) * (q * (s * (s + q)))) + 4 * B * M <
      4 * P + 4 * A * M := by rw [hP, hA, hB]; exact_mod_cast h2
  have h3 : (E (s + q) : ℚ) / W = E (s + q) * (q * (s * (s + q))) / P := by
    rw [hP]; field_simp
  have h4 : 1 / 4 ≤ (A - B) / P := by rw [div_le_div_iff₀ (by norm_num) hP0]; linarith
  refine ⟨isGood_of_le _ (Finset.Ico 1 (s + q))
    (fun k hk => h.disc k (by have := Finset.mem_Ico.1 hk; omega) (Finset.mem_Ico.1 hk).1)
    (fun k hk => (Finset.mem_Ico.1 hk).1) hq hs (h4.trans hsl) ?_ hMm, by omega⟩
  have h5 : (M + 2 : ℚ) < 4 * (1 + (A - B) / P * M - E (s + q) / W) := by
    rw [h3]
    have : 4 * (1 + (A - B) / P * M - E (s + q) * (q * (s * (s + q))) / P) =
        (4 * P + 4 * A * M - 4 * B * M - 4 * (E (s + q) * (q * (s * (s + q))))) / P := by
      field_simp
      ring
    rw [this, lt_div_iff₀ hP0]
    linarith
  have h6 : (A - B) / P * M ≤ (∑ k ∈ Finset.Ico 1 (s + q), slope q s k) * M :=
    mul_le_mul_of_nonneg_right hsl (by positivity)
  linarith
def coveredAt (W N : ℕ) (S G E : ℕ → ℕ) (M q h : ℕ) : Bool :=
  goodAt W N S G E M q ((h - 3 * q) / 2) || (goodAt W N S G E M q ((h - q + (q - h)) / 2) ||
    goodAt W N S G E M q ((h + q) / 2))
def rowCheck (W N : ℕ) (S G E : ℕ → ℕ) (M q : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => coveredAt W N S G E M q (q % 2 + 2 * i) && rowCheck W N S G E M q i
def blockCheck (W N : ℕ) (S G E : ℕ → ℕ) (M M' Q : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => rowCheck W N S G E M (q + 1) (M' / (Q + 1) + 1) && blockCheck W N S G E M M' Q q
theorem coveredAt_of_rowCheck {M q : ℕ} : ∀ {n : ℕ}, rowCheck W N S G E M q n = true →
    ∀ i < n, coveredAt W N S G E M q (q % 2 + 2 * i) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [rowCheck, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact coveredAt_of_rowCheck h.2 i h1
    · exact h.1
theorem rowCheck_of_blockCheck {M M' Q : ℕ} : ∀ {n : ℕ}, blockCheck W N S G E M M' Q n = true →
    ∀ q, 0 < q → q ≤ n → rowCheck W N S G E M q (M' / (Q + 1) + 1) = true
  | 0, _, _, h0, hi => absurd h0 (by omega)
  | n + 1, h, q, h0, hq => by
    rw [blockCheck, Bool.and_eq_true] at h
    rcases Nat.of_le_succ hq with h1 | rfl
    · exact rowCheck_of_blockCheck h.2 q h0 h1
    · exact h.1
theorem enough_of_blockCheck (h : IsTable W N S G E) {M M' Q m : ℕ} (hQ : 0 < Q)
    (hc : blockCheck W N S G E M M' Q Q = true) (h1 : M ≤ m) (h2 : m ≤ M') (hm : 0 < m) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  refine exists_shift_of_isGood hm hQ (fun q hq hqQ r hr => ?_) a
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg (2 * r + 3 * q))
  rw [hw] at hr
  have hr' : w * (Q + 1) ≤ 2 * M' := by
    have : w * (Q + 1) ≤ 2 * m := by exact_mod_cast hr
    omega
  have hpar : w % 2 = q % 2 := by
    rcases abs_cases (2 * r + 3 * (q : ℤ)) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  have hi : w / 2 < M' / (Q + 1) + 1 := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
    have : w / 2 * (Q + 1) * 2 ≤ w * (Q + 1) := by
      rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self w 2)
    omega
  have hcov := coveredAt_of_rowCheck (rowCheck_of_blockCheck hc q hq hqQ) _ hi
  rw [show q % 2 + 2 * (w / 2) = w by omega, coveredAt, Bool.or_eq_true, Bool.or_eq_true] at hcov
  have pack : ∀ {s : ℕ}, goodAt W N S G E M q s = true → 0 < s ∧ IsGood q s m ∧ s < m :=
    fun {s} hs => ⟨by
      simp only [goodAt, Bool.and_eq_true, Nat.ble_eq] at hs; exact hs.1,
      h.isGood_of_goodAt hq hs h1⟩
  rcases abs_cases (2 * r + 3 * (q : ℤ)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [hw] at e <;>
    rcases hcov with hg | hg | hg <;> obtain ⟨hs0, hs1, hs2⟩ := pack hg
  · exact ⟨0, by omega, _, hs2, hs1, .inl (by push_cast; omega)⟩
  · rcases le_total q w with hqw | hqw
    · exact ⟨1, by omega, _, hs2, hs1, .inl (by push_cast [Nat.cast_sub hqw]; omega)⟩
    · exact ⟨0, by omega, _, hs2, hs1, .inr (by push_cast; omega)⟩
  · exact ⟨2, by omega, _, hs2, hs1, .inl (by push_cast; omega)⟩
  · exact ⟨2, by omega, _, hs2, hs1, .inr (by push_cast; omega)⟩
  · rcases le_total q w with hqw | hqw
    · exact ⟨1, by omega, _, hs2, hs1, .inr (by push_cast; omega)⟩
    · exact ⟨2, by omega, _, hs2, hs1, .inl (by push_cast; omega)⟩
  · exact ⟨0, by omega, _, hs2, hs1, .inr (by push_cast; omega)⟩
def discLoop (W k f e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, hi, lo => Nat.beq c f && Nat.ble (W * (f + hi + lo)) (k * e)
  | n + 1, t, c, hi, lo =>
    discLoop W k f e n (t + 1) (bif Nat.beq (Nat.gcd k t) 1 then c + 1 else c)
      (Nat.max hi (t * f - k * c)) (Nat.max lo (k * c - t * f))
def discCheck (W k f e : ℕ) : Bool := discLoop W k f e k 0 0 0 0
theorem discLoop_spec {k f e : ℕ} : ∀ {n t c hi lo : ℕ}, c = Nat.count (Nat.Coprime k) t →
    (∀ i < t, i * f ≤ k * Nat.count (Nat.Coprime k) i + hi ∧
      k * Nat.count (Nat.Coprime k) i ≤ i * f + lo) →
    discLoop W k f e n t c hi lo = true →
    Nat.count (Nat.Coprime k) (t + n) = f ∧ ∃ hi lo : ℕ, W * (f + hi + lo) ≤ k * e ∧
      ∀ i < t + n, i * f ≤ k * Nat.count (Nat.Coprime k) i + hi ∧
        k * Nat.count (Nat.Coprime k) i ≤ i * f + lo
  | 0, t, c, hi, lo, hc, hb, h => by
    simp only [discLoop, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    exact ⟨by rw [add_zero, ← hc]; exact h.1, hi, lo, h.2, hb⟩
  | n + 1, t, c, hi, lo, hc, hb, h => by
    have := discLoop_spec (n := n) (t := t + 1) (hi := Nat.max hi (t * f - k * c))
      (lo := Nat.max lo (k * c - t * f)) ?_ ?_ h
    · rwa [show t + 1 + n = t + (n + 1) by omega] at this
    · rw [Nat.count_succ, ← hc]
      by_cases hk : Nat.Coprime k t
      · have h1 : Nat.beq (Nat.gcd k t) 1 = true := by rw [Nat.beq_eq]; exact hk
        rw [h1]; simp [hk]
      · have h1 : Nat.beq (Nat.gcd k t) 1 = false := by
          rw [Bool.eq_false_iff]; exact fun h => hk (Nat.eq_of_beq_eq_true h)
        rw [h1]; simp [hk]
    · intro i hi'
      have m1 : hi ≤ Nat.max hi (t * f - k * c) := Nat.le_max_left _ _
      have m2 : t * f - k * c ≤ Nat.max hi (t * f - k * c) := Nat.le_max_right _ _
      have m3 : lo ≤ Nat.max lo (k * c - t * f) := Nat.le_max_left _ _
      have m4 : k * c - t * f ≤ Nat.max lo (k * c - t * f) := Nat.le_max_right _ _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h1 | rfl
      · have := hb i h1
        exact ⟨by omega, by omega⟩
      · rw [← hc]; exact ⟨by omega, by omega⟩
theorem of_discCheck {k f e : ℕ} (hW : 0 < W) (hk : 0 < k) (h : discCheck W k f e = true) :
    k.totient = f ∧ HasDiscrepancy k (e / W : ℚ) := by
  obtain ⟨h1, hi, lo, h2, h3⟩ := discLoop_spec (by simp) (by simp) h
  rw [zero_add] at h1 h3
  have hφ : k.totient = f := by
    rw [← h1, Nat.count_eq_card_filter_range]; rfl
  refine ⟨hφ, hasDiscrepancy_of_defect (lo := -lo) (hi := hi) hk (fun n hn => ?_) ?_⟩
  · have := h3 n hn
    unfold defect
    rw [hφ]
    zify at this
    constructor <;> linarith [this.1, this.2]
  · have hW' : (0 : ℚ) < W := by exact_mod_cast hW
    rw [hφ, ← mul_div_assoc, le_div_iff₀ hW']
    push_cast
    have : (W * (f + hi + lo) : ℚ) ≤ k * e := by exact_mod_cast h2
    linarith
def tableCheck (W : ℕ) (S G E : ℕ → ℕ) : ℕ → Bool
  | 0 => Nat.ble 1 W && Nat.beq (S 0) 0
  | 1 => Nat.ble 1 W && (Nat.beq (S 0) 0 && Nat.beq (S 1) 0)
  | k + 2 => discCheck W (k + 1) (S (k + 2) - S (k + 1)) (E (k + 2) - E (k + 1)) &&
    (Nat.ble (S (k + 1)) (S (k + 2)) && (Nat.ble (E (k + 1)) (E (k + 2)) &&
    (Nat.ble ((k + 1) * G (k + 2)) ((k + 1) * G (k + 1) + W * (S (k + 2) - S (k + 1))) &&
      tableCheck W S G E (k + 1))))
theorem isTable_of_tableCheck : ∀ {N : ℕ}, tableCheck W S G E N = true → IsTable W N S G E
  | 0, h => by
    simp only [tableCheck, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    exact ⟨h.1, h.2, by simp, by simp, by simp⟩
  | 1, h => by
    simp only [tableCheck, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun k hk => ?_, fun k hk => ?_, fun k hk h0 => absurd h0 (by omega)⟩
    · obtain rfl : k = 0 := by omega
      simp [h2, h3]
    · obtain rfl : k = 0 := by omega
      simp
  | n + 2, h => by
    simp only [tableCheck, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have ih := isTable_of_tableCheck h5
    obtain ⟨hf, hd⟩ := of_discCheck ih.pos (Nat.succ_pos n) h1
    refine ⟨ih.pos, ih.zero, fun k hk => ?_, fun k hk => ?_, fun k hk h0 => ?_⟩ <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · exact ih.sum k hk'
    · rw [hf]
      change S (n + 2) = S (n + 1) + (S (n + 2) - S (n + 1))
      omega
    · exact ih.quot k hk'
    · rw [hf]; exact h4
    · exact ih.disc k hk' h0
    · rwa [Nat.cast_sub h3] at hd
end CyclicCut
end
section
namespace CyclicCut
def cutSData : ℕ :=
  0x501800004f4000004eec00004dec00004d6c00004cec00004c6e00004b9200004b4a00004a50000049ec00004948000048d0000047f8000047a80000470000004688000045e60000457800004488000044480000435a000042fa0000425e000041ea00004132000040ea0000400200003f9200003f1a00003ec200003dde00003d9600003cb400003c4400003bcc00003b6c00003a8e00003a460000398600003936000038a60000383a000037860000373e000036960000362c000035a000003538000034660000343600003382000033220000329e000032380000319800003158000030b00000304c00002fc800002f7800002eb200002e7600002db200002d5e00002cfe00002c9e00002bde00002b9e00002ae000002a9800002a2c000029d000002930000028f4000028640000280c000027940000274c0000269800002668000025b60000255e000024ea0000249a00002422000023ea0000233e000022ea0000227e0000223e000021a200002172000020cc0000207a0000202a00001fda00001f3800001f0200001e7e00001e3e00001dd600001d8800001cec00001cbc00001c4400001c0800001ba800001b6000001aca00001aa200001a0e000019c6000019720000192a000018ba0000188a00001812000017cc0000177000001740000016b60000168a00001602000015c20000157a00001538000014cc000014a400001422000013f20000139e0000135e000012e0000012bc000012580000121c000011cc000011900000112200001102000010a2000010680000102000000fe800000f9000000f6c00000efc00000ecc00000e8400000e5c00000df000000dcc00000d6200000d2e00000cfe00000cce00000c6800000c4800000be400000bbc00000b8000000b5600000af600000ad600000a8e00000a6000000a24000009f8000009b0000009980000094000000918000008e0000008b6000008760000085e0000080c000007e4000007ae0000078e0000074000000728000006ec000006c8000006a00000067c000006340000061c000005d6000005be0000059200000572000005300000051c000004ec000004cc000004a80000048a0000044e0000043e00000404000003e8000003c4000003ac00000384000003720000033e0000032600000306000002f2000002c8000002b80000028a000002740000025c000002480000021e00000212000001ea000001da000001c2000001b00000018c0000018000000168000001580000014400000134000001160000010e000000f2000000e6000000d4000000c8000000b4000000ac000000960000008c000000800000007800000066000000600000005000000048000000400000003a0000002e0000002a000000200000001c00000016000000120000000c0000000a000000060000000400000002000000010000000000000000
def cutS (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight cutSData (Nat.mul 32 i)) 4294967296
def cutGData : ℕ :=
  0x96938ee095c7f36095787690948545d0940b33d09390a75093178b7092433fa091fd7e80910a539090a8ab909007def08f91bd108ebc3d408e6cd8108dc56ef08d4d5d408caa9aa08c3ba1908b4880f08b0766508a1447e089b1cdd089111aa088991a5087d9f230878ed370869bbbb08625df5085a70bd08549a2d084568fc0840976f083166650829d68e0821b339081b291e080bf8630807057f07f9c3d507f4376107ea2ee307e29faf07d5f77a07d0e16507c4f51207bd663307b35eb707abe271079cb2b5079935da078c119e078506bc077b4bcb0773bda20767d4db07630b5e07566a9c074edcd30744d787073ebd07072f8e69072aeeb3071bc0480715362d070db31a0706261d06f6f81b06f1e20606e2b43a06dcebf706d433d306ccbc4206bfae0406bac1f006aee16606a79532069d93b906978a6506885dba06844c1006751fa3066d94750663946e065ca4dd06522e4b064d451c063e19710636a5bd062d02a30627440d06192e490614d2370605a75c05fe1dc505f6b7d505ef465905e01c1005db05fb05ce835805c868d805be6dd005b6e56a05a7bc0c05a30a20059739ef059148050587b50b05807ab705715256056d40ac055e18a40556ac4e054df42a05466dcc053aa48f05358e7a0528c08205213ae50517462305120ada0502e4b504fe073d04eee18104e7b34504df8ff004d80bf704cba7f904c7084304b7e3d504b2418704a851ed04a0b0cd04918d50048d313e0480fc3e04799a20046fad7a04682c5f045a4d3d04563b930449ec5104426c4c043908740431aaae0425fd8d04212c0004120c52040b823704019c6f03fc0ffb03ecf19203e7db7d03d8bdbf03d1417903ca47c303c33ce103b4208e03af571103a03b7e039a20fe0390e192038a5777037b3d7d03762768036a96e203631f51035947280351faf40345e84c0341d6a20332c046032bd0b50321fe57031a8aa3030f0d76030ab16402fb9e3502f42cb902ea008f02e3e60f02d4d54202d0235602c43f8202bd052e02b4e1d902ad7583029e68c6029952b1028a477602850c2d027b513c0274230002651b0e02607b58025536bb024d959b0244dd77023d7b59022e7923022a6779021b676f021409a9020a668f0203dc7401f8c38c01f3ad7701e4b4eb01ddaa0901d4170f01cdfc8f01c0e85901bbd24401ace32101a596ed019d73980196840701879c9f0183408d01745d94016e43140164df3c015da4e8014ecc3c0149b627013f3f9501381159012ed1ed012730cd01186c9001145ae601059f5900ff153e00f4e91400edde3200e1a93200dc931d00cdfab400c70b2300be52ff00b8387f00a9c3d700a4adc20096514a008eb02a00868cd5008002ba0071ecf6006cd6e1005ef7bf0058dd3f004eb11500470ff50039fbbf0034e5aa0028b0aa00210f8a0016e360000f42400000000000000000
def cutG (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight cutGData (Nat.mul 32 i)) 4294967296
def cutEData : ℕ :=
  0x20cd8696209b54ae20739642205530282045ede82013c8e51ff581e91fc06ef41f9d8e611f7f29011f66bf011f3eca971f21421b1eef18811ec7e4ef1ea187811e8383131e6f2abd1e536c771e3508611e188cb61dfa28e61dcbffab1da3d2db1d85d2c51d568db41d30fe511d129b581cf5243d1cb424a01c878f941c692d311c42a0c51c243eaf1c05ff521be983a71bcf5b391bb0f9c11b89629e1b5954941b2cf0f11b04cef81ae692241ab5a1561aa149001a72ba651a547ee81a2caa4f1a0eb93619f059bc19c2236019946f50197843c619523a74193401cd19045ead18df452018acc217188e8af0186675be184e0bbe182fae80180c8a4917ee2d7117d40503179d8eb4177f5abe1760feb8174ca662172e4ac91703e38516e102f216c324ab1691b1e9166a5143163b7804161e473015f6414915c84f9b15a9f644158d7a99156f21be1550f50515294d2e150d8ee814e7317a14c09b9a14a2444214847571145de905143163f51415386b13f257d813d4022013b5dbc01384d866136712721348bddf1334658913037e2012eb142012c38a4512a568a9128715eb12618688123245c11207128011e1f8f311c50fa211a6bedf118a4334116bf322114e41c8112b6135110d47ba10e0a95010cc50fa109b3b6a107d24f31055c0ba102f634c101117000feb0dae0fccc2340fb009430f938d980f757db20f496f7f0f264b480f08026b0edeb17e0eb6f3120ea7b0d20e8969d60e6689430e4e1f430e3096c70e0963350deb5ec70dcfa0810db324d60d84fb9b0d66fb850d416c220d23f5070cf75ffb0cd0d38f0cb294320c986bc40c70d4a10c4470fe0c26342a0c11dbd40bf3a0570bd5af3e0ba778e20b8b4d580b6d14b10b47fb240b29c3fd0b1159fd0aee35c60ad40d580ab5d9620aa1810c0a7719c80a593b810a31dadb0a14aa0709e6b85909ca3cae09ac0ff5099051af0969bbcf094becfe091f67ee08fc875b08de60fb08c09b0708ac42b10893d8b10875b715085027b20824f47108080b2007eb8f7507cdde1b07afc4a0079b6c4a077d55d30756f8650730ef130714362206f6263c06d3020506a9b118069a6ed806778e45065a05c9063c015b061f85b00601859a05e40e7f05bd821305a359a50576f60205629dac0544ac93052881090503677c04eafd7c04d0d50e04bc7cb8049e9e7104816d9d0464f1f2044933ac042b64db0408844803eabe5403d2545403acc4f1038fdba003722a46035dd1f003377482031abb9102f7975a02e8551a02cacc9e02ae50f30290d9d80276b16a0262591402462d8a022dc38a02196b3401fc3a6001e07c1a01bd9b8701a53187018848360173efe0015736ef0147f4af012b79040111509600f5250c00e0ccb600c50e7000aca47000984c1a008909da006ee16c005a891600421f160032dcd6001e8480000f42400000000000000000
def cutE (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight cutEData (Nat.mul 32 i)) 4294967296
theorem isTable_cut : IsTable 1000000 260 cutS cutG cutE :=
  isTable_of_tableCheck (by decide +kernel)
private theorem block1 : blockCheck 1000000 260 cutS cutG cutE 2000 2047 31 31 = true := by
  decide +kernel
private theorem block2 : blockCheck 1000000 260 cutS cutG cutE 2048 2144 32 32 = true := by
  decide +kernel
private theorem block3 : blockCheck 1000000 260 cutS cutG cutE 2145 2311 33 33 = true := by
  decide +kernel
private theorem block4 : blockCheck 1000000 260 cutS cutG cutE 2312 2591 35 35 = true := by
  decide +kernel
private theorem block5 : blockCheck 1000000 260 cutS cutG cutE 2592 3199 39 39 = true := by
  decide +kernel
private theorem block6 : blockCheck 1000000 260 cutS cutG cutE 3200 4511 47 47 = true := by
  decide +kernel
private theorem block7 : blockCheck 1000000 260 cutS cutG cutE 4512 8191 63 63 = true := by
  decide +kernel
private theorem block8 : blockCheck 1000000 260 cutS cutG cutE 8192 23327 107 107 = true := by
  decide +kernel
theorem enough_of_le_23327 {m : ℕ} (h1 : 2000 ≤ m) (h2 : m ≤ 23327) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  rcases Nat.lt_or_ge 2047 m with h | h
  swap
  · exact enough_of_blockCheck isTable_cut (by norm_num) block1 (by omega) h (by omega) a
  rcases Nat.lt_or_ge 2144 m with h | h
  swap
  · exact enough_of_blockCheck isTable_cut (by norm_num) block2 (by omega) h (by omega) a
  rcases Nat.lt_or_ge 2311 m with h | h
  swap
  · exact enough_of_blockCheck isTable_cut (by norm_num) block3 (by omega) h (by omega) a
  rcases Nat.lt_or_ge 2591 m with h | h
  swap
  · exact enough_of_blockCheck isTable_cut (by norm_num) block4 (by omega) h (by omega) a
  rcases Nat.lt_or_ge 3199 m with h | h
  swap
  · exact enough_of_blockCheck isTable_cut (by norm_num) block5 (by omega) h (by omega) a
  rcases Nat.lt_or_ge 4511 m with h | h
  swap
  · exact enough_of_blockCheck isTable_cut (by norm_num) block6 (by omega) h (by omega) a
  rcases Nat.lt_or_ge 8191 m with h | h
  swap
  · exact enough_of_blockCheck isTable_cut (by norm_num) block7 (by omega) h (by omega) a
  exact enough_of_blockCheck isTable_cut (by norm_num) block8 (by omega) h2 (by omega) a
end CyclicCut
end
section
namespace CyclicCut
def primeTo (k : ℕ) (α β : ℚ) : Set ℤ := {t | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}
theorem finite_primeTo (k : ℕ) (α β : ℚ) : (primeTo k α β).Finite := by
  refine (Set.finite_Ioo ⌊α⌋ ⌈β⌉).subset ?_
  rintro t ⟨h1, h2, -⟩
  exact ⟨Int.floor_lt.2 h1, Int.lt_ceil.2 h2⟩
def IsTwoSided (k : ℕ) (D : ℚ) : Prop :=
  ∀ α β : ℚ, α ≤ β → |((primeTo k α β).ncard : ℚ) - (β - α) * (k.totient / k)| ≤ D
theorem IsTwoSided.hasDiscrepancy {k : ℕ} {D : ℚ} (h : IsTwoSided k D) : HasDiscrepancy k D := by
  intro α β
  rcases le_total α β with hle | hle
  · have := (abs_le.1 (h α β hle)).1
    change _ ≤ ((primeTo k α β).ncard : ℚ)
    linarith
  · have h1 : (β - α) * (k.totient / k : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ D := (abs_nonneg _).trans (h 0 0 le_rfl)
    have h3 : (0 : ℚ) ≤ ({t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard : ℚ) := by positivity
    linarith
theorem isTwoSided_one : IsTwoSided 1 1 := by
  intro α β h
  have e : primeTo 1 α β = Set.Ioo ⌊α⌋ ⌈β⌉ := by
    ext t
    simp only [primeTo, Set.mem_ofPred_eq, Set.mem_Ioo, Int.floor_lt, Int.lt_ceil, Nat.cast_one]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isCoprime_one_right⟩⟩
  have hc : (Set.Ioo ⌊α⌋ ⌈β⌉).ncard = (⌈β⌉ - ⌊α⌋ - 1).toNat := by
    rw [← Finset.coe_Ioo, Set.ncard_coe_finset, Int.card_Ioo]
  rw [e, hc]
  have h1 := Int.floor_le α
  have h2 := Int.lt_floor_add_one α
  have h3 := Int.le_ceil β
  have h4 := Int.ceil_lt_add_one β
  simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one]
  rcases le_or_gt 0 (⌈β⌉ - ⌊α⌋ - 1) with h5 | h5
  · have h6 : (((⌈β⌉ - ⌊α⌋ - 1).toNat : ℤ) : ℚ) = ((⌈β⌉ - ⌊α⌋ - 1 : ℤ) : ℚ) := by
      rw [Int.toNat_of_nonneg h5]
    rw [Int.cast_natCast] at h6
    rw [h6, abs_le]
    push_cast
    constructor <;> linarith
  · have h6 : ((⌈β⌉ : ℤ) : ℚ) ≤ ⌊α⌋ := by exact_mod_cast (by omega : ⌈β⌉ ≤ ⌊α⌋)
    rw [Int.toNat_of_nonpos h5.le, abs_le]
    push_cast
    constructor <;> linarith
theorem IsTwoSided.prime_mul {k p : ℕ} {D : ℚ} (h : IsTwoSided k D) (hk : 0 < k) (hp : p.Prime) :
    IsTwoSided (p * k) (if p ∣ k then D else 2 * D) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hk0 : (0 : ℚ) < k := by exact_mod_cast hk
  intro α β hle
  split_ifs with hd
  · have h1 : primeTo (p * k) α β = primeTo k α β := by
      ext t
      simp only [primeTo, Set.mem_ofPred_eq, Nat.cast_mul]
      refine ⟨fun ⟨a, b, c⟩ => ⟨a, b, c.of_mul_right_right⟩, fun ⟨a, b, c⟩ => ⟨a, b, ?_⟩⟩
      exact (c.of_isCoprime_of_dvd_right (by exact_mod_cast hd)).mul_right c
    have h2 : (((p * k).totient : ℕ) : ℚ) / ((p * k : ℕ) : ℚ) = k.totient / k := by
      rw [Nat.totient_mul_of_prime_of_dvd hp hd]; push_cast; field_simp
    rw [h1, h2]
    exact h α β hle
  ·
    have hcop : IsCoprime (p : ℤ) (k : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
    have h1 : primeTo k α β =
        primeTo (p * k) α β ∪ (fun u : ℤ => p * u) '' primeTo k (α / p) (β / p) := by
      ext t
      simp only [primeTo, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Nat.cast_mul]
      constructor
      · rintro ⟨a, b, c⟩
        by_cases ht : (p : ℤ) ∣ t
        · obtain ⟨u, rfl⟩ := ht
          push_cast at a b
          exact .inr ⟨u, ⟨by rwa [div_lt_iff₀' hp0], by rwa [lt_div_iff₀' hp0],
            c.of_mul_left_right⟩, rfl⟩
        · refine .inl ⟨a, b, IsCoprime.mul_right ?_ c⟩
          have hpt : Int.gcd (p : ℤ) t = 1 :=
            (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ht (Int.natCast_dvd.2 h)
          exact (Int.isCoprime_iff_gcd_eq_one.2 hpt).symm
      · rintro (⟨a, b, c⟩ | ⟨u, ⟨a, b, c⟩, rfl⟩)
        · exact ⟨a, b, c.of_mul_right_right⟩
        · push_cast
          exact ⟨by rwa [div_lt_iff₀' hp0] at a, by rwa [lt_div_iff₀' hp0] at b, hcop.mul_left c⟩
    have h2 : Disjoint (primeTo (p * k) α β)
        ((fun u : ℤ => p * u) '' primeTo k (α / p) (β / p)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨-, -, c⟩ ⟨u, -, rfl⟩
      rw [Nat.cast_mul] at c
      have := c.of_mul_left_left.of_mul_right_left
      rw [isCoprime_self] at this
      exact (Nat.prime_iff_prime_int.1 hp).not_isUnit this
    have h3 := Set.ncard_union_eq h2 (finite_primeTo _ _ _) ((finite_primeTo _ _ _).image _)
    rw [← h1, Set.ncard_image_of_injective _
      (mul_right_injective₀ (by exact_mod_cast hp.ne_zero))] at h3
    have h4 := h α β hle
    have h5 := h (α / p) (β / p) (by gcongr)
    have h6 : (((p * k).totient : ℕ) : ℚ) / ((p * k : ℕ) : ℚ) =
        k.totient / k - k.totient / k / p := by
      rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 hd), Nat.totient_prime hp]
      push_cast [Nat.cast_sub hp.one_le]
      field_simp
    have h7 : ((primeTo k α β).ncard : ℚ) =
        (primeTo (p * k) α β).ncard + (primeTo k (α / p) (β / p)).ncard := by exact_mod_cast h3
    have h8 : (β / p - α / p) * (k.totient / k : ℚ) = (β - α) * (k.totient / k / p) := by
      field_simp
    rw [h8] at h5
    rw [h6, mul_sub]
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
theorem isTwoSided_card_divisors (k : ℕ) (hk : 0 < k) : IsTwoSided k (k.divisors.card : ℚ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · have hp := Nat.minFac_prime (by omega : k ≠ 1)
      obtain ⟨a, ha⟩ := Nat.minFac_dvd k
      set p := k.minFac
      have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h] at ha; omega
      have hak : a < k := by rw [ha]; exact lt_mul_of_one_lt_left ha0 hp.one_lt
      intro α β hle
      have := (ih a hak ha0).prime_mul ha0 hp α β hle
      rw [← ha] at this
      refine this.trans ?_
      split_ifs with hd
      · exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' ⟨p, by rw [ha]; ring⟩)
      · rw [ha, ((Nat.Prime.coprime_iff_not_dvd hp).2 hd).card_divisors_mul,
          Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]
        push_cast; rfl
    · obtain rfl : k = 1 := by omega
      simpa using isTwoSided_one
end CyclicCut
end
section
namespace CyclicCut
def totientSum (n : ℕ) : ℕ := ∑ k ∈ Finset.Ico 1 (n + 1), k.totient
theorem le_sum_slope {q s : ℕ} {c : ℚ} (hq : 0 < q) (hs : 0 < s)
    (hc : ∀ n, 0 < n → n < s + q → c * (n * (n + 1)) ≤ totientSum n) :
    c ≤ ∑ k ∈ Finset.Ico 1 (s + q), slope q s k := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  let F : ℕ → ℚ := fun i => ∑ k ∈ Finset.Ico 1 i, min 1 (k / s : ℚ) * (k.totient / k)
  let T : ℕ → ℚ := fun i => ∑ k ∈ Finset.Ico 1 i, (k.totient : ℚ)
  have hT : ∀ i, 0 < i → T (i + 1) = T i + i.totient := fun i hi => Finset.sum_Ico_succ_top hi _
  have hF : ∀ i, 0 < i → F (i + 1) = F i + min 1 (i / s : ℚ) * (i.totient / i) := fun i hi =>
    Finset.sum_Ico_succ_top hi _
  have hTs : ∀ n, T (n + 1) = totientSum n := fun n => by simp [T, totientSum]
  have low : ∀ i, 1 ≤ i → i ≤ s → F i = T i / s := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; simp [F, T]
    | succ i hi ih =>
      intro his
      have hi' : (0 : ℚ) < i := by exact_mod_cast hi
      have hle : (i / s : ℚ) ≤ 1 := by
        rw [div_le_one hs']; exact_mod_cast (by omega : i ≤ s)
      rw [hF i hi, hT i hi, ih (by omega), min_eq_right hle]
      field_simp
  have high : ∀ i, s ≤ i → i ≤ s + q → c * (i - s) ≤ F i - T i / i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [low s hs le_rfl]; simp
    | succ i hi ih =>
      intro his
      have hi0 : 0 < i := by omega
      have hi' : (0 : ℚ) < i := by exact_mod_cast hi0
      have hle : 1 ≤ (i / s : ℚ) := by rw [one_le_div hs']; exact_mod_cast hi
      have h1 := ih (by omega)
      have h2 : c ≤ T (i + 1) / (i * (i + 1)) := by
        rw [le_div_iff₀ (by positivity), hTs]; exact hc i hi0 (by omega)
      have h3 : F (i + 1) - T (i + 1) / ((i + 1 : ℕ) : ℚ) =
          (F i - T i / i) + T (i + 1) / (i * (i + 1)) := by
        rw [hF i hi0, hT i hi0, min_eq_left hle]
        push_cast
        field_simp
        ring
      rw [h3]
      push_cast
      linarith
  have h := high (s + q) (by omega) le_rfl
  have e : ∑ k ∈ Finset.Ico 1 (s + q), slope q s k =
      (F (s + q) - T (s + q) / ((s + q : ℕ) : ℚ)) / q := by
    rw [eq_div_iff hq'.ne', Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (0 : ℚ) < k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
    unfold slope
    push_cast
    field_simp
  rw [e, le_div_iff₀ hq']
  push_cast at h ⊢
  linarith
theorem enough_of_ratio {m r : ℕ} {c : ℚ} (D : ℕ → ℚ) (hr : 2 ≤ r) (h1 : r * r ≤ m)
    (h2 : m < (r + 1) * (r + 1)) (hc4 : 1 / 4 ≤ c)
    (hc : ∀ n, 0 < n → n < 2 * r → c * (n * (n + 1)) ≤ totientSum n)
    (hD : ∀ k, 0 < k → k < 2 * r → HasDiscrepancy k (D k)) (hD0 : ∀ k, 0 ≤ D k)
    (hE : (r * r + 2 : ℚ) < 4 * (1 + c * (r * r) - ∑ k ∈ Finset.Ico 1 (2 * r), D k)) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  have hrm : r < m := by nlinarith
  have good : ∀ q s : ℕ, 0 < q → q ≤ r → 0 < s → s ≤ r → IsGood q s m := by
    intro q s hq hqr hs hsr
    have hslope := le_sum_slope hq hs fun n h0 hn => hc n h0 (by omega)
    refine isGood_of_le (M := r * r) D (Finset.Ico 1 (s + q))
      (fun k hk => hD k (Finset.mem_Ico.1 hk).1 (by have := Finset.mem_Ico.1 hk; omega))
      (fun k hk => (Finset.mem_Ico.1 hk).1) hq hs (hc4.trans hslope) ?_ h1
    have h3 : ∑ k ∈ Finset.Ico 1 (s + q), D k ≤ ∑ k ∈ Finset.Ico 1 (2 * r), D k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
        fun k _ _ => hD0 k
    have h4 : c * (r * r) ≤ (∑ k ∈ Finset.Ico 1 (s + q), slope q s k) * (r * r) :=
      mul_le_mul_of_nonneg_right hslope (by positivity)
    push_cast
    linarith
  refine exists_shift_of_isGood (by omega) (by omega : 0 < r) (fun q hq hqr x hx => ?_) a
  have hq' : (q : ℤ) ≤ r := by exact_mod_cast hqr
  have hw : |2 * x + 3 * (q : ℤ)| ≤ 2 * r + 1 := by
    by_contra! h
    have h5 : ((2 * r + 2 : ℕ) : ℤ) * (r + 1) ≤ 2 * m :=
      (mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)).trans hx
    have h6 : (2 * r + 2) * (r + 1) ≤ 2 * m := by exact_mod_cast h5
    nlinarith
  rw [abs_le] at hw
  have pick : ∀ (k s : ℕ), k < 3 → 0 < s → s ≤ r →
      (x + k * q = s ∨ -x - (k + 1) * q = s) →
      ∃ k : ℕ, k < 3 ∧ ∃ s : ℕ, s < m ∧ IsGood q s m ∧ (x + k * q = s ∨ -x - (k + 1) * q = s) :=
    fun k s hk hs hsr h => ⟨k, hk, s, by omega, good q s hq hqr hs hsr, h⟩
  rcases lt_trichotomy (x + q) 0 with h | h | h
  · rcases lt_trichotomy (x + 2 * q) 0 with h' | h' | h'
    · exact pick 1 (-x - 2 * q).toNat (by omega) (by omega) (by omega) (.inr (by push_cast; omega))
    · exact pick 0 q (by omega) hq hqr (.inr (by push_cast; omega))
    · exact pick 2 (x + 2 * q).toNat (by omega) (by omega) (by omega) (.inl (by push_cast; omega))
  · exact pick 2 q (by omega) hq hqr (.inl (by push_cast; omega))
  · exact pick 1 (x + q).toNat (by omega) (by omega) (by omega) (.inl (by push_cast; omega))
end CyclicCut
end
section
namespace CyclicCut
def leastFactor (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, d => bif Nat.blt k (d * d) then k else
      bif Nat.beq (Nat.mod k d) 0 then d else leastFactor k n (d + 1)
theorem leastFactor_spec {k : ℕ} (hk : 2 ≤ k) : ∀ {n d : ℕ}, 2 ≤ d →
    (∀ i, 2 ≤ i → i < d → ¬ i ∣ k) → leastFactor k n d ≠ 0 →
    (leastFactor k n d).Prime ∧ leastFactor k n d ∣ k
  | 0, _, _, _, h => absurd rfl h
  | n + 1, d, hd, hi, h => by
    rw [leastFactor] at h ⊢
    cases h1 : Nat.blt k (d * d)
    · rw [h1, Bool.cond_false] at h
      rw [Bool.cond_false]
      cases h2 : Nat.beq (Nat.mod k d) 0
      · rw [h2, Bool.cond_false] at h
        rw [Bool.cond_false]
        refine leastFactor_spec hk (by omega) (fun i h3 h4 => ?_) h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | rfl
        · exact hi i h3 h5
        · intro h5
          have h6 : Nat.mod k i = 0 := Nat.mod_eq_zero_of_dvd h5
          rw [h6] at h2
          exact absurd h2 (by decide)
      · rw [Bool.cond_true]
        have hdk : d ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)
        refine ⟨Nat.prime_def.2 ⟨hd, fun i hid => ?_⟩, hdk⟩
        rcases Nat.lt_or_ge i 2 with h3 | h3
        · have : i ≠ 0 := by rintro rfl; have := Nat.eq_zero_of_zero_dvd hid; omega
          exact .inl (by omega)
        · refine .inr (le_antisymm (Nat.le_of_dvd (by omega) hid) ?_)
          by_contra! h4
          exact hi i h3 h4 (hid.trans hdk)
    · rw [Bool.cond_true]
      have h3 : k < d * d := by simpa using h1
      refine ⟨Nat.prime_def_le_sqrt.2 ⟨hk, fun i h4 h5 => hi i h4 ?_⟩, dvd_rfl⟩
      have h6 := Nat.le_sqrt.1 h5
      by_contra! h7
      exact absurd (Nat.mul_le_mul h7 h7) (by omega)
def factorRow (f u : ℕ → ℕ) (k : ℕ) : Bool :=
  let p := leastFactor k 50 2
  let a := Nat.div k p
  Nat.ble 1 p && bif Nat.beq (Nat.mod a p) 0 then
    Nat.beq (f k) (p * f a) && Nat.beq (u k) (u a)
  else Nat.beq (f k) ((p - 1) * f a) && Nat.beq (u k) (2 * u a)
def factorCheck (f u : ℕ → ℕ) : ℕ → Bool
  | 0 => Nat.beq (f 1) 1 && Nat.beq (u 1) 1
  | n + 1 => factorRow f u (n + 2) && factorCheck f u n
theorem of_factorCheck {f u : ℕ → ℕ} : ∀ {n : ℕ}, factorCheck f u n = true →
    ∀ k, 0 < k → k ≤ n + 1 → f k = k.totient ∧ IsTwoSided k (u k)
  | 0, h, k, h0, hk => by
    obtain rfl : k = 1 := by omega
    simp only [factorCheck, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, h.2]
    exact ⟨by simp, by simpa using isTwoSided_one⟩
  | n + 1, h, k, h0, hk => by
    rw [factorCheck, Bool.and_eq_true] at h
    have ih := of_factorCheck h.2
    rcases Nat.of_le_succ hk with hk | rfl
    · exact ih k h0 hk
    have h1 := h.1
    change f (n + 2) = (n + 2).totient ∧ IsTwoSided (n + 2) (u (n + 2))
    set k := n + 2 with hkn
    simp only [factorRow] at h1
    set p := leastFactor k 50 2 with hp
    rw [Bool.and_eq_true, Nat.ble_eq] at h1
    obtain ⟨hprime, a, ha⟩ := leastFactor_spec (k := k) (n := 50) (d := 2) (by omega) le_rfl
      (fun i h2 h3 => absurd h2 (by omega)) (by omega)
    rw [← hp] at hprime ha
    have hdiv : Nat.div k p = a := Nat.div_eq_of_eq_mul_right hprime.pos ha
    rw [hdiv] at h1
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h] at ha; omega
    have hak : a < k := by rw [ha]; exact lt_mul_of_one_lt_left ha0 hprime.one_lt
    obtain ⟨i1, i2⟩ := ih a ha0 (by omega)
    have h3 := i2.prime_mul ha0 hprime
    rw [← ha] at h3
    by_cases hd : p ∣ a
    · have h4 : Nat.beq (Nat.mod a p) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd
      rw [h4, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h1
      rw [if_pos hd] at h3
      refine ⟨?_, by rw [h1.2.2]; exact h3⟩
      rw [h1.2.1, i1]
      conv_rhs => rw [ha, Nat.totient_mul_of_prime_of_dvd hprime hd]
    · have h4 : Nat.beq (Nat.mod a p) 0 = false := by
        rw [Bool.eq_false_iff]
        exact fun h => hd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h))
      rw [h4, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h1
      rw [if_neg hd] at h3
      refine ⟨?_, by rw [h1.2.2]; push_cast; exact h3⟩
      rw [h1.2.1, i1]
      conv_rhs => rw [ha, Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hprime).2 hd),
        Nat.totient_prime hprime]
def rangeLoop (W N K e : ℕ) (f u : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, k, P, U =>
    let P' := P + f k
    let U' := bif Nat.ble N k then U + u k else U
    Nat.ble (2 * (k * (k + 1))) (7 * P') && ((Nat.blt k K || (Nat.beq (Nat.mod k 2) 0 ||
      Nat.blt (28 * (e + W * U')) (W * ((k + 1) / 2 * ((k + 1) / 2) + 14)))) &&
        rangeLoop W N K e f u n (k + 1) P' U')
theorem rangeLoop_spec {W N K e : ℕ} {f u : ℕ → ℕ} : ∀ {n k P U : ℕ}, 0 < k →
    P = ∑ i ∈ Finset.Ico 1 k, f i → U = ∑ i ∈ Finset.Ico 1 k, (if N ≤ i then u i else 0) →
    rangeLoop W N K e f u n k P U = true → ∀ j, k ≤ j → j < k + n →
      2 * (j * (j + 1)) ≤ 7 * ∑ i ∈ Finset.Ico 1 (j + 1), f i ∧
      (K ≤ j → j % 2 = 1 → 28 * (e + W * ∑ i ∈ Finset.Ico 1 (j + 1), (if N ≤ i then u i else 0)) <
        W * ((j + 1) / 2 * ((j + 1) / 2) + 14))
  | 0, k, _, _, _, _, _, _, j, h1, h2 => absurd h1 (by omega)
  | n + 1, k, P, U, hk, hP, hU, h, j, h1, h2 => by
    have hP' : P + f k = ∑ i ∈ Finset.Ico 1 (k + 1), f i := by
      rw [Finset.sum_Ico_succ_top hk, hP]
    have hU' : (bif Nat.ble N k then U + u k else U) =
        ∑ i ∈ Finset.Ico 1 (k + 1), (if N ≤ i then u i else 0) := by
      rw [Finset.sum_Ico_succ_top hk, ← hU]
      by_cases hN : N ≤ k
      · rw [if_pos hN, (by rw [Nat.ble_eq]; exact hN : Nat.ble N k = true), Bool.cond_true]
      · have : Nat.ble N k = false := by
          rw [Bool.eq_false_iff]; exact fun h => hN (Nat.le_of_ble_eq_true h)
        rw [if_neg hN, this, Bool.cond_false, add_zero]
    simp only [rangeLoop, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
      Nat.beq_eq] at h
    obtain ⟨h3, h4, h5⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h6
    · rw [← hP', ← hU']
      refine ⟨h3, fun h7 h8 => ?_⟩
      rcases h4 with h4 | h4 | h4
      · omega
      · have h9 : k % 2 = 0 := h4
        omega
      · exact h4
    · exact rangeLoop_spec (Nat.succ_pos k) hP' hU' h5 j h6 (by omega)
theorem enough_of_rangeCheck {W N K R : ℕ} {S G E f u : ℕ → ℕ} (hT : IsTable W N S G E)
    (hE : ∀ k < N, E k ≤ E (k + 1)) (hN : 1 ≤ N)
    (hf : factorCheck f u (2 * R) = true) (hr : rangeLoop W N K (E N) f u (2 * R) 1 0 0 = true)
    {m r : ℕ} (hr2 : 2 ≤ r) (hNr : N ≤ 2 * r) (hK : K < 2 * r) (hR : r ≤ R) (h1 : r * r ≤ m)
    (h2 : m < (r + 1) * (r + 1)) (a : ℕ) : ∃ k < 3, Enough m ((a + k) % m) := by
  have hf' := of_factorCheck hf
  have hr' := rangeLoop_spec (by omega) (by simp) (by simp) hr
  have hW : (0 : ℚ) < W := by exact_mod_cast hT.pos
  let D : ℕ → ℚ := fun k => if k < N then ((E (k + 1) : ℚ) - E k) / W else u k
  refine enough_of_ratio (c := 2 / 7) D hr2 h1 h2 (by norm_num) (fun n h0 hn => ?_)
    (fun k h0 hk => ?_) (fun k => ?_) ?_ a
  · have h3 := (hr' n h0 (by omega)).1
    have h4 : ∑ i ∈ Finset.Ico 1 (n + 1), f i = totientSum n :=
      Finset.sum_congr rfl fun i hi => (hf' i (Finset.mem_Ico.1 hi).1
        (by have := Finset.mem_Ico.1 hi; omega)).1
    rw [h4] at h3
    have h5 : (2 * (n * (n + 1)) : ℚ) ≤ 7 * totientSum n := by exact_mod_cast h3
    linarith
  · by_cases h : k < N
    · simp only [D, h, ite_true]; exact hT.disc k h h0
    · simp only [D, h, ite_false]; exact (hf' k h0 (by omega)).2.hasDiscrepancy
  · simp only [D]
    split_ifs with h
    · have : (E k : ℚ) ≤ E (k + 1) := by exact_mod_cast hE k h
      exact div_nonneg (by linarith) hW.le
    · positivity
  · have h3 := (hr' (2 * r - 1) (by omega) (by omega)).2 (by omega) (by omega)
    rw [show 2 * r - 1 + 1 = 2 * r by omega, show 2 * r / 2 = r by omega] at h3
    have h4 : ∑ k ∈ Finset.Ico 1 (2 * r), D k ≤ (E N : ℚ) / W +
        ∑ i ∈ Finset.Ico 1 (2 * r), (if N ≤ i then (u i : ℚ) else 0) := by
      rw [← Finset.sum_Ico_consecutive D hN hNr, ← Finset.sum_Ico_consecutive _ hN hNr]
      have h5 : ∑ k ∈ Finset.Ico 1 N, D k ≤ (E N : ℚ) / W := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (hT.sum_disc hN)
        simp only [D, (Finset.mem_Ico.1 hk).2, ite_true]
      have h6 : (0 : ℚ) ≤ ∑ i ∈ Finset.Ico 1 N, (if N ≤ i then (u i : ℚ) else 0) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
      have h7 : ∑ k ∈ Finset.Ico N (2 * r), D k =
          ∑ i ∈ Finset.Ico N (2 * r), (if N ≤ i then (u i : ℚ) else 0) :=
        Finset.sum_congr rfl fun i hi => by
          have := (Finset.mem_Ico.1 hi).1
          simp only [D, not_lt.2 this, ite_false, this, ite_true]
      linarith
    set U : ℚ := ∑ i ∈ Finset.Ico 1 (2 * r), (if N ≤ i then (u i : ℚ) else 0) with hU
    have h5 : 28 * ((E N : ℚ) + W * U) < W * (r * r + 14) := by
      rw [hU]; exact_mod_cast h3
    have h6 : 28 * ((E N : ℚ) / W + U) < r * r + 14 := by
      have : (E N : ℚ) / W + U = (E N + W * U) / W := by field_simp
      rw [this, ← mul_div_assoc, div_lt_iff₀ hW]
      linarith
    linarith
end CyclicCut
end
section
namespace CyclicCut
def cutPhiData : ℕ :=
  0x80a0280095e043805c004ac0778028809580420063803b809540318070804a804e004a0094e0318094c030005a00460094802d0070804a2054004a00942027008c40480062403a80690031008a0049c062403a007e0030c0934043804e00424087002a0092e039805e80494092a02c0063004900578049209240240092203e405a0048007480308091c0410051003a0088003000858048a04b003d8089802f4083403800608043807bc03000738042006000440090601e0090404800600048007300300078c047e0570037007bc02fc08f803c00480043808f402f808880390051003c008ee02f40720047405f003cc08e80240088804200528047005a002f408e0046005e8038808dc028808da03fc04b00468087002a006c0038005dc0468087002e00640039c05dc046408ca02580810046004f804620700028008c2041405c4030008be02e808bc03f004a0045c069002d00840037805cc04580820027006e00450051003e808ac02400768045405c4045006e802d008a403a805280300087202c0089e044e03f003f0089a02dc0834032005b803a807ec02d006d80448054004400750024007bc044405b20444063002400828044205ac036008820294074404000460043e082002d007c802d005a0043807a802ac06c0043804c803f40870024007e003d8059c034806b802cc0868043005940348072c02c807e003f003c00420085e0240085c03500528042c085802c005a003c0057c03c0085202300850036005880426064002b80780042404b00340079802c007e003f40450038408400280083e0348051003c006e40288069004180578041a076c01e00832041805700410068802b806300414050002d0082802a00826037804500410082202b4082003000438040e07bc02b0066803c005640360079802100814039804e00408057002a0080e04060558033007a8024c06e00400044003a80804028806d80320055404000790025806600360054c03fc0750020007f603fa048003f805a002a0077403f0054802a007ec027007ea03f404380370066002a0078c0320054003f007e0024005a003a804b003ec07da0210069003e8053403a00640029807d202d004d0032007ce028807cc03e4036003e407c80290070803180480034807c20294063003c0052803de069c01e007ba039c052403600618022807b403800510031006f40280069003d6041003d407080288075002a005180370072c0288058003d0043803c0079e01e0079c03cc0488033c06100288073803ca050c03000678024006f0037003f003c6078c0210078a0300050403c00730027c04b00360050003a2070002000708033004ec03bc05f80230077803b803f002f8070c0270077203b803f0030006b80278076c02d004ec03600654027005e803b204ec0348070801b0076003a00480037005400270064803ac043802e0075602700754031803e803a807500240074e0280042003a4074a026c05d003a004a402f4074401e0061803a004d4038004e0026406c0039c04d002d0070e01e00736034803c0039806c00264062402c004c80396067c024005b8030c04500390072601e006cc039003f0033405a00240071e038e04bc024006a0025806b403880370038a05e80258071202d004a40380067801f80558032004b00340070801e00600034804ac0380059802100654030004a402c806fc025006fa033c0300037806f6021c066002c004a002f406f002400578037604980374052801d00690030004380372058001f8069003700494028006de024805dc036c0360036c06d80240066002580410031806d202400570036003d8031806cc01c00678030c048002d00568022006c40360048002b0051002400618035e0370035c06ba01e006b802a00474035a064001e00498035804740350065801b006ac02d00470035404b002300618031803cc028006a2023406a0034003800294069c0228063002700464034805a002300540034803c0032c066801800630034603f003440528021c059402d00458029806840228068202a003600300067e022805dc029003a8033c067802100528033a03f002b805e80190060003300438033604500220061803340444028005c801b006640330036002f40604020005700288043802d0065a021c04b002a00438032a065401b0065203280348032004800218064c02d0042c021006480210064602d003500320055802100640028003c002e0063c01b00460031c0414031805e801a0054c031803f402d004f001e0062e02a003c00270062a020c05c4031002d003120528020806220270041402a0061e01f804e002c0041002bc05340180061602d00408030804d801b00610030003980258060c01f804800304033003000606020005ac01e003cc030005b0020004c802b8036002fc05fa0180056402f803f8028804b001f805f202f803a8024004ec01b805a002f4032002f4058001b005e6025803ec02a0055001f403f002e003e402ee057c019005da027c03e40280042001ec05d402e80348025005d001e005ce02e602d0027005ca01b005c80240038002e204ec01e00488029403d402c005be0150054002dc03cc02dc049001e0043802a003cc024005b201e605640240030002d605ac01b805aa0230031802d005a601e0044002ac0360026405140180059e02ce03bc02cc03c001dc059802c803a801e0059401800592029402d002c0058e01d404980230034802c4051001d00468025803a802c0052001700580028003180288046001b0052802bc03a401e0057601d004ec02b802d0028004a401c004f80228039c02b405100168045002b0039802b20564016004980270036002a003e801c8055c024c03900220053401b0055602aa02400258050801c4055002000384024004fc01c0043802a4032002700480016804ec02a0038002a00430018004e002580378021004c801bc0474029802c0026804ec01b004ba01b003740290052e01800410029402f402940528014005260292036c0228041801b004b002800318020803c001b0051a028c02a0028805160168051401e003600244051001b003600286035c0240050a01500508021002d00282040001a80502028002d0020004fe01a404fc0230028001f804a401a004b001f8033c0278043801a403700270034802760480012004ea02400344027003e80168042c0270033c01f404e00180049802100290026c0460018c048001e002b8026a04d4019803600268033001e004ce014004cc0264033002640348018004c6022802d001e00478015004c002400288025e04bc0190040801b802d002580460018c03c001f80320025804b00140043802560288021003b8018c04a80250031801800460016804a202500270024003a80188049c01d0030c021c042401500398024a02c002480492012003e402400308020803a00180048a01ec02f401c0043801800420022001e0024004800180047e01b802fc01e00438017c039001e002f4023a03cc01200420023802f402300388014403fc023402a001c004680170039c023202580230046201400414018002e801f8045c01680378022c0270022803e801200454022802d001d403000160044e01f802dc019003a80168044802200240022204440120044201b002940200043e016802d0021c02ac021c03f4012003d801a402cc02180348016403f00210024001a8042c016003c001e0023001b00426015c042401a002c001fa03840140034801e00288020c041a00f00418020802b8020a02d001500378020802b40180040e015803c001b0021001cc0408015004060198024c020003a8014403200200025801b003fc010003fa01fc02a001f802a0013803f401b802a0019003f0012003a801f6021001f403a0014c02d00190028801f203e40148031801a4029401e003de00f0039c01b0022801c00310014003d601ea028801500370014403d001e001e001e6033c014403ca0180024001b803c60108030001e0027c01b003a20100033001de023001dc02f8013803b80180027801680360013803b201a401b001d00370013803ac01700270018c03a80120028001d2026c01d002f400f003a001c0026401ce02d000f0034801cc0264016003960120030c01c801e001c803340120038e0120025801c4038a012c02d001c001f80190034000f0034801c00210018002c80128033c01bc021c016002f40120037601ba01d00180037200fc03700140024801b6036c01200258018c024001b0031800e0030c0168022001b002b00120035e01ae01e00150035a00f0035801a801b001680354011803180140023401a002940114027001a4023001a4032c00c0034601a2021c01680298011402a0018002280148033c0108033a015c01900198033601100334014001b0019802f4010002880168021c0150032a00d803280190021801680210010802d001900210014002e000d8031c018c01a0018c02d000f002a00138020c0188031201040270015001f8016002bc00c002d0018401b00180025800fc03040180020000f00300010002b8017e0180017c028800fc02f8012001b8017a02f400d80258015001f4017002ee00c8027c014001ec0174025000f002e6013801b0012002e200f0029401600150016e02dc00f002a0012001e6012002d600dc0230016801e00156026400c002ce016601dc016401e000c00294016001d4011802c400e80258016001700140028800d802bc00f001d0015c028000e00228015a0168015802b200b00270015001c80126022000d802aa012c01c40100024000e002a401380168015002a000c00258010801bc014c026800d801b001480180014a029400a00292011401b00140020800d8028c0144016800f0024400d80286012001500108028200d40280010001a4011801f800d001f8013c01a4013802760090024001380168013801f400c002100136018c00f0026a00cc026800f001400132026400c0022800f001500120025e00c801b8012c018c00fc025800a002560108018c0128018000b402500120018800e8021c00a8024a012401200120020800c001ec00e001800110024000c001b800f0017c00f0023a0090023801180144011a01c000b802320118014000c001f800b4022c01140120011401d400b001f800c8016801100222009001b001000168010e021c009001a4010c0164010801a800b001e000d8015c00d001fa00a001e0010600f00104020a00a8020800c0015800d801cc00a8019801000144010001b0008001fc00fc013800dc0190009001f600fa014c00c801f200a401a400f000f000d801c000a001ea00a8014400f001e600a2018000dc010800f001b0008001de00ee013800c00168009c01a400e8013800b8018c009001d200e800f000e001ce007801cc00b0012000e401c80090012000e2012c00e00190007801c000c0012800de0160009001ba00c000fc00a001b60090018c00d800e000b401b0009001ae00a800f000d40168008c014000d0011400d201a4006001a200b4011400c001480084015c00cc011000a001980080016800a800d800c801680084019000a000d800c6018c0078013800c4010400a801600060018400c000fc00c000f00080017e00be00fc0090017a006c015000b800c800a0017400780138009000f000b0016e00780120009000dc00b401560060016600b200c000b001180074016000a000d80078015c0070015a00ac00b000a80126006c012c008000e0009c01500060010800a600d800a4014a0050011400a000d800a200f0006c0120008400d4008001180068013c009c0090009c013800600136007800cc00780132006000f0009000c8009600fc00500108009400b4009000e800540124009000c000700110006000f000780090008c011a005c0118006000b4008a0114005800c8008800900080010e0048010c008400b0006c00d000500106008200a8006000d80054010000800080007e00dc004800fa006400a4007800d8005000a8007800a2006e00f0004000ee0060009c007400b8004800e800700078005800e4004800e200700078006000de004800c000500090006c00b4004800a8006a008c006800d2003000b400600084006600a0004000a800640084005000c6003c00c400540060006000c0004000be0048006c005c00a0003c009000580078004800b4003000b20058007400500078003800ac0054006c0040009c003000a600520050005000a20036008400400068004e009c00300078003c006000480096002800940048005400480070003000780046005c0030008a002c0088004000480042006c00280082003000540040007e00240064003c0050003c006e00200060003a00480038005800240070003000480028006c0024006a0034003000300066002000640028003c002a006000200048002e003c002c00480018005800280038002a004000180052002800360020004e0018003c0024002800240048001800460018002c002000420014003000200024001e003c0010003a001c00240018002800120034001800200014002a0010002e001600180014002a000c00280010001800120024000c0018001000140010001e0008001c000c0012000c001400080016000a000c0008001200060010000800080006000c0004000a00040006000400060002000400020002000100010000
def cutPhi (k : ℕ) : ℕ := Nat.mod (Nat.shiftRight cutPhiData (Nat.mul 16 k)) 65536
def cutTwoData : ℕ :=
  0x20008000200080008000400040010000200080004000800020008000800040008000400020008000200100008000800020008000400040008000400020010000400040004000800080008000400040004000800040008000200080008000800040008000200080004000400020010000800040008000400020010000200080008000400040008000200080008000800040008000400040008000800040008000400080004000800040008000400080004000400020020000200040004000400040004000400040008000800040008000200080008000800020008000400080008000800020008000400040004000800020010000400080008000400080008000200040004000800020008000200080008000400040010000800080004000400040008000800080004000400020008000400040008000400040010000200080004000800020008000200080008000400080008000400080004000400040010000400040008000800020010000400040004000400040008000200080008001000020008000200040008000800020008000400080004000800020008000400040008000400040010000400040002000400080010000400040004000800020008000400040008000400040008000400100004000400040008000400040008000800020008000400080004000800040008000200040004000800040008000400080010000400020010000200080008000400020008000800080004000800020010000200080004000400040008000400040008000800040008000400040008000800020008000200080008000800040008000400040004000400040010000200040004000400040008000800040008001000020008000200080008000400020008000200080008000400040008000400080004000800040010000200080008000400080008000200040004000800040008000400040008000800020008000400080004000200040010000400080004000400040010000200040008000400080008000400040004001000020008000200040004000800040008000400080004000400020008000800080008000400020010000400040004000800040008000200100008000400020008000200040010000400020008000400080008000800020008000400040004000400040010000200080004000800040010000200080004000800040008000400040008000400040008000400080004000800040008000800040008000400020010000200040008000800040004000400040004000800040010000400040008000400020010000200080004000400040008000800080004000400040008000400080004000400040010000200040008000800040008000200040008000800040008000200080004000800040008000400040004000800040010000200040008000800080008000400040008000800020008000200080004000400020008000200100008000400020008000400040004000800020010000400040004000400080008000400040004000800020010000200080008000400040008000400080004000400040008000400080008000400020010000400040008000800040008000200040004001000040008000400040008000400040008000200080004000400040010000400080004000800020008000400080004000400040010000400040004000800020008000200080010000400020008000400080004000800020008000400040004000400080010000400080008000400040008000400040004000800020008000400040008000400020008000400080008000800020008000400040008000800020010000400080004000800040008000200040004000800080004000400040008000400020010000200080004000400040010000400040004000400040010000200080004000400080008000400080004000800020008000200040008000800020008000400080004000400040008000400040008000400020010000400040008000400040008000400080004000800020008000200080008000400020008000400080008000400020008000400040008000800040010000400040004000400080008000400040004000800040010000200040008000800040008000400080004000800020008000400080004000400020008000200040008000400080008000200080004001000020008000200080008000400040008000200040008000800020010000800040004000400040010000400040004000800040008000200080008000800020008000400040008000400040008000200080004000400020008000400080004000800040010000200080004000400040010000200040008000800020008000800040008000400020008000400100004000400040004000400080008000400020010000400040004000800040008000200040004000800040010000400040008000400040008000200080004000800040008000800040004000400040008000200080004000800080008000200040008000800020008000200040008000800020010000200080008000400040008000400080004000400020010000400040004000400040008000800080004000800020004000400080008000400020008000200080008000400020008000400040008000800040008000200040004000400080008000200040004001000020010000200080008000400020008000400080008000400040008000400080004000400040010000200040008000800040008000400040004000800020008000400040008000800040008000400080004000400040010000400040004000400020010000400080004000400040008000200040004000800020008000200040010000800040008000200080004000800040008000400040008000400040008000400040004000400040008000400080004000800040008000400040008000800040008000200100004000400020010000400040004000400020010000200040004000800040008000400040008000800080008000200040008000400020010000200080004000800020004000800040004000800020010000200080008000400040008000200040008000400020008000200080008000800040008000400080004000400040008000800040004000400040010000200080004000400040010000400040004000400020008000400080008000400040008000400080008000400020008000800040004000800020010000200040004000400040008000200080008000800040010000200040004000400020008000400080008000400040008000400080004000400020008000400040008000800040008000200040004001000040008000200040008000400040008000200080004000800040008000400040008000400020010000400040004000800040008000200080004000800040008000400040010000400020004000200080004000800040008000400080004000400040010000400040004000400040008000400040008000800020008000400040004000400020010000400080004000800020008000400040008000400040010000200040004000800080008000200080004000800040008000200040008000400020010000200080004000400020008000800040004000400040008000400080004000400040008000400040008000800020008000400080008000800020008000200080004000400040008000400080004000400020010000200040004000400080008000400040004000800020008000400080008000800020008000200080004000400040008000400020008000800020010000200040004000400080008000200080004000800020008000400040008000400040008000800040004000400020008000400080004000400020010000400080008000800040008000200040004000800040008000200040008000400040004000200080008000400020010000400040004000800020008000400040008000400040008000200080004000800040008000200080008000400040008000200080004000800020008000800040004000400040010000200040004000400040010000400040004000800020008000400040008000400040008000200100004000400020008000400040008000800040008000400040008000400040008000400040004000800040008000200040008000800020008000200080004000400020008000400080004000400040010000400080004000400040004000200040008000800020010000200040008000800020008000400080004000400040008000400040004000400020010000200040004000800040008000400040004000800020008000200080008000400020008000200080008000400040008000400080004000800020008000200040004000800080008000400040004000400040010000200040008000400040008000400080004000400020008000400040004000800040010000400040008000400040008000200040004001000020004000400040008000400040008000200080008000400020008000400080004000400020008000400080004000400040008000200080008000800020008000400040008000400020008000400080002000800020008000400040004000400040008000200040004000400080010000400040004000800020008000400040008000400040008000200080004000400040008000400040008000400020010000400040004000400040008000200080004000800040008000200040004000400020008000400080004000400040008000800040008000400020010000200080004000400040008000200040008000800040004000200080008000800020008000200040004000800040008000400040004000400020010000400040008000400020008000400040004000800020008000200080008000400020008000400080008000400020008000400040004000800020008000200080004000400080008000200040004000800040008000200040008000400040008000400080004000400020004000400080004000800020010000200040004000400040008000200040008000800040008000200040008000400040008000400080004000400020010000400040004000400020008000400040004000400040008000400080004000800020008000400040008000400020008000200080004000800040008000400040004000200040010000200040004000800040008000200040004000400020008000400040008000800040008000200080004000400020004000400040008000400040008000200040004000800040008000400040004000800040008000200040008000400020010000200080004000400020008000800040004000400040008000200040004000400040008000200080004000800020008000400040008000800020004000200080008000400040008000400040004000400020010000200080004000400040008000400040004000800020008000400080004000400040008000200040008000400020008000400040004000400040010000200040004000400080004000200040004000800020008000400040004000800020008000400080004000400020008000400080004000400020008000200040008000400040008000200040004000800020008000200040008000400020008000400080004000400020008000400040004000400020010000400040004000400040004000400080004000400040008000200040008000400020008000200080004000800020008000400040004000400040008000400040004000400040008000200040004000800020004000400080008000400020008000200080004000400020008000400040008000400020008000200040004000800040008000200040004000800040008000200020008000400040008000200040004000400040008000400040002000400020008000200080004000400040008000200040008000800020008000200040004000400020008000400080004000400040004000400040004000400020010000400040004000400040008000400040004000400020008000200040008000400020004000200080004000400040008000400040004000800020008000200040004000400040008000200040004000800020008000200040008000400020004000400040004000400020008000400080004000400020008000200040004000400040004000400040004000800020008000200040004000400040008000200080004000200020008000200040004000400020008000400040004000400040008000200040004000800020004000200040008000400020008000200040004000400020004000400040004000400040008000200040004000400040008000200040002000400020008000400040004000400020004000200080004000400020008000400020004000400020008000200040004000400040004000200040004000400020004000200040004000400020008000200040004000400020004000400040004000200020008000200040002000400020004000200040004000400020004000200020004000400020004000200040002000200020004000200020002000200010000
def cutTwo (k : ℕ) : ℕ := Nat.mod (Nat.shiftRight cutTwoData (Nat.mul 16 k)) 65536
private theorem factorCheck_cut : factorCheck cutPhi cutTwo (2 * 1200) = true := by
  decide +kernel
private theorem rangeLoop_cut :
    rangeLoop 1000000 260 259 (cutE 260) cutPhi cutTwo (2 * 1200) 1 0 0 = true := by
  decide +kernel
private theorem cutE_le : ∀ k < 260, cutE k ≤ cutE (k + 1) := by
  decide +kernel
theorem enough_of_range {m : ℕ} (h1 : 130 * 130 ≤ m) (h2 : m < 1201 * 1201) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  have h3 : 130 ≤ m.sqrt := Nat.le_sqrt.2 h1
  have h4 : m.sqrt < 1201 := Nat.sqrt_lt.2 h2
  exact enough_of_rangeCheck (R := 1200) isTable_cut cutE_le (by norm_num) factorCheck_cut
    rangeLoop_cut (by omega) (by omega) (by omega) (by omega) (Nat.sqrt_le m) (Nat.lt_succ_sqrt m) a
end CyclicCut
end
section
namespace CyclicCut
def digit (r a : ℕ) : ℕ := Nat.mod (Nat.shiftRight r (Nat.mul 10 a)) 1024
def half (r n a : ℕ) : ℕ := digit r (bif Nat.blt (Nat.mul 2 a) n then a else Nat.sub (Nat.sub n 1) a)
def entryCheck (m a u d e : ℕ) : Bool :=
  Nat.ble (Nat.add e (bif Nat.beq (Nat.gcd (Nat.add m 1) (Nat.add a 1)) 1 then 1 else 0))
    (Nat.add (half d (Nat.sub m a) a) (half u (Nat.add a 1) (Nat.mod m (Nat.add a 1))))
def checkRow (m : ℕ) (up : List ℕ) : List ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool) (fun _ _ s => Nat.beq s 0)
    (fun u _ ih down a s =>
      List.rec (motive := fun _ => Bool) (Nat.beq s 0)
        (fun d down' _ =>
          bif Nat.beq (Nat.mod s 1024) 0 then ih down' (Nat.succ a) (Nat.shiftRight s 10) else
          bif entryCheck m a u d (Nat.mod s 1024) then ih down' (Nat.succ a) (Nat.shiftRight s 10) else
          false) down) up
theorem checkRow_cons {m u d a s : ℕ} {up down : List ℕ}
    (h : checkRow m (u :: up) (d :: down) a s = true) :
    (Nat.mod s 1024 = 0 ∨ entryCheck m a u d (Nat.mod s 1024) = true) ∧
      checkRow m up down (a + 1) (Nat.shiftRight s 10) = true := by
  change (bif Nat.beq (Nat.mod s 1024) 0 then checkRow m up down (a + 1) (Nat.shiftRight s 10) else
    bif entryCheck m a u d (Nat.mod s 1024) then checkRow m up down (a + 1) (Nat.shiftRight s 10) else
    false) = true at h
  cases h1 : Nat.beq (Nat.mod s 1024) 0
  · rw [h1, Bool.cond_false] at h
    cases h2 : entryCheck m a u d (Nat.mod s 1024)
    · rw [h2, Bool.cond_false] at h; exact absurd h Bool.false_ne_true
    · rw [h2, Bool.cond_true] at h; exact ⟨.inr rfl, h⟩
  · rw [h1, Bool.cond_true] at h
    exact ⟨.inl (Nat.eq_of_beq_eq_true h1), h⟩
def more (r t a : ℕ) : Bool := Nat.blt t (Nat.mul 4 (digit r a))
def coverRow (r t h : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, a => Nat.ble h (Nat.add a 1) ||
      bif Nat.ble (Nat.add a 3) h && more r t (Nat.add a 3) then coverRow r t h n (Nat.add a 3) else
      bif more r t (Nat.add a 2) then coverRow r t h n (Nat.add a 2) else
      more r t (Nat.add a 1) && coverRow r t h n (Nat.add a 1)
def checkRows (up : List ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | _ + 1, _, [], _ => false
  | n + 1, m, r :: rest, down =>
    Nat.ble (Nat.mod r 1024) 1 && (checkRow m up down 1 (Nat.shiftRight r 10) &&
      (more r (Nat.add m (Nat.mul 2 (Nat.mod m 2))) 1 &&
        (coverRow r (Nat.add m (Nat.mul 2 (Nat.mod m 2))) (Nat.div (Nat.sub m 1) 2) m 1 &&
          checkRows up n (Nat.add m 1) rest (r :: down))))
def checkFrom (rows : List ℕ) (n m : ℕ) : Bool :=
  Nat.ble (m - 1) rows.length && checkRows rows.tail n m (rows.drop (m - 1)) (rows.take (m - 1)).reverse
def IsRow (r n : ℕ) : Prop := ∀ a, 2 * a < n → digit r a ≤ cutCount n a
theorem digit_zero_right (r : ℕ) : digit r 0 = Nat.mod r 1024 := by
  change (r >>> (10 * 0)) % 1024 = r % 1024
  simp
theorem digit_succ (r a : ℕ) : digit r (a + 1) = digit (Nat.shiftRight r 10) a := by
  change (r >>> (10 * (a + 1))) % 1024 = (r >>> 10 >>> (10 * a)) % 1024
  rw [show 10 * (a + 1) = 10 + 10 * a by ring, Nat.shiftRight_add]
theorem digit_zero (a : ℕ) : digit 0 a = 0 := by
  change (0 >>> (10 * a)) % 1024 = 0
  simp
theorem IsRow.half_le {r n a : ℕ} (h : IsRow r n) (ha : a < n) : half r n a ≤ cutCount n a := by
  unfold half
  by_cases h1 : 2 * a < n
  · have : Nat.blt (Nat.mul 2 a) n = true := by rw [Nat.blt_eq]; exact h1
    rw [this, Bool.cond_true]
    exact h a h1
  · have : Nat.blt (Nat.mul 2 a) n = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h1
    rw [this, Bool.cond_false, ← cutCount_reflect ha]
    exact h _ (by change 2 * (n - 1 - a) < n; omega)
theorem checkRow_spec {m : ℕ} : ∀ {up down : List ℕ} {a s : ℕ}, 0 < a → checkRow m up down a s = true →
    (∀ i, a + 1 + i < m → IsRow (up.getD i 0) (a + 1 + i)) →
    (∀ i, i + a < m → IsRow (down.getD i 0) (m - a - i)) →
    ∀ i, 2 * (a + i) < m → digit s i ≤ cutCount m (a + i)
  | [], _, _, s, _, h, _, _, i, _ => by
    obtain rfl : s = 0 := Nat.eq_of_beq_eq_true h
    rw [digit_zero]; exact Nat.zero_le _
  | _ :: _, [], _, s, _, h, _, _, i, _ => by
    obtain rfl : s = 0 := Nat.eq_of_beq_eq_true h
    rw [digit_zero]; exact Nat.zero_le _
  | u :: up, d :: down, a, s, h0, h, hu, hd, i, hi => by
    replace h := checkRow_cons h
    rcases i with - | i
    · rw [digit_zero_right, add_zero]
      rcases h.1 with h1 | h1
      · rw [h1]; exact Nat.zero_le _
      rw [entryCheck, Nat.ble_eq] at h1
      have h2 : half d (m - a) a ≤ cutCount (m - a) (a % (m - a)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        exact (show IsRow d (m - a) from hd 0 (by omega)).half_le (by omega)
      have h3 : half u (a + 1) (m % (a + 1)) ≤ cutCount (a + 1) ((m - 1 - a) % (a + 1)) := by
        rcases Nat.lt_or_ge (a + 1) m with h4 | h4
        · rw [show m - 1 - a = m - (a + 1) by omega, ← Nat.mod_eq_sub_mod h4.le]
          exact (show IsRow u (a + 1) from hu 0 h4).half_le (Nat.mod_lt _ (by omega))
        · omega
      have h4 := cutCount_add_le (m := m) (a := a) (by omega)
      have h5 : (bif Nat.beq (Nat.gcd (Nat.add m 1) (Nat.add a 1)) 1 then 1 else 0) =
          if (m + 1).Coprime (a + 1) then 1 else 0 := by
        by_cases hc : (m + 1).Coprime (a + 1)
        · have : Nat.beq (Nat.gcd (Nat.add m 1) (Nat.add a 1)) 1 = true := by rw [Nat.beq_eq]; exact hc
          rw [if_pos hc, this, Bool.cond_true]
        · have : Nat.beq (Nat.gcd (Nat.add m 1) (Nat.add a 1)) 1 = false := by
            rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact hc
          rw [if_neg hc, this, Bool.cond_false]
      rw [h5] at h1
      change Nat.mod s 1024 + _ ≤ half d (m - a) a + half u (a + 1) (m % (a + 1)) at h1
      omega
    · rw [digit_succ, show a + (i + 1) = a + 1 + i by ring]
      refine checkRow_spec (a := a + 1) (by omega) h.2 (fun j hj => ?_) (fun j hj => ?_) i (by omega)
      · have := hu (j + 1) (by omega)
        rwa [List.getD_cons_succ, show a + 1 + (j + 1) = a + 1 + 1 + j by ring] at this
      · have := hd (j + 1) (by omega)
        rwa [List.getD_cons_succ, show m - a - (j + 1) = m - (a + 1) - j by omega] at this
theorem coverRow_spec {r t h : ℕ} : ∀ {n a : ℕ}, coverRow r t h n a = true → more r t a = true →
    a ≤ h → ∀ b, a ≤ b → b < h →
      (more r t b = true ∨ more r t (b + 1) = true) ∨ b + 2 ≤ h ∧ more r t (b + 2) = true
  | 0, _, hc, _, _, _, _, _ => absurd hc Bool.false_ne_true
  | n + 1, a, hc, ha, hah, b, hab, hbh => by
    rw [coverRow, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · have : h ≤ a + 1 := by rwa [Nat.ble_eq] at hc
      obtain rfl : b = a := by omega
      exact .inl (.inl ha)
    · cases h3 : (Nat.ble (Nat.add a 3) h && more r t (Nat.add a 3))
      · rw [h3, Bool.cond_false] at hc
        cases h2 : more r t (Nat.add a 2)
        · rw [h2, Bool.cond_false, Bool.and_eq_true] at hc
          rcases Nat.eq_or_lt_of_le hab with rfl | hb
          · exact .inl (.inl ha)
          · exact coverRow_spec hc.2 hc.1 (by change a + 1 ≤ h; omega) b hb hbh
        · rw [h2, Bool.cond_true] at hc
          have h2' : more r t (a + 2) = true := h2
          rcases Nat.lt_or_ge b (a + 2) with hb | hb
          · rcases Nat.eq_or_lt_of_le hab with rfl | hb'
            · exact .inl (.inl ha)
            · obtain rfl : b = a + 1 := by omega
              exact .inl (.inr h2')
          · exact coverRow_spec hc h2 (by change a + 2 ≤ h; omega) b hb hbh
      · rw [h3, Bool.cond_true] at hc
        rw [Bool.and_eq_true, Nat.ble_eq] at h3
        have h3' : more r t (a + 3) = true := h3.2
        have h4 : a + 3 ≤ h := h3.1
        rcases Nat.lt_or_ge b (a + 3) with hb | hb
        · rcases Nat.eq_or_lt_of_le hab with rfl | hb'
          · exact .inl (.inl ha)
          · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hb') with h5 | h5
            · obtain rfl : b = a + 1 := h5.symm
              exact .inr ⟨h4, h3'⟩
            · obtain rfl : b = a + 2 := by omega
              exact .inl (.inr h3')
        · exact coverRow_spec hc h3.2 h4 b hb hbh
theorem enough_of_coverRow {r m n : ℕ} (hm : 3 ≤ m) (hr : IsRow r m)
    (h1 : more r (m + 2 * (m % 2)) 1 = true) (hc : coverRow r (m + 2 * (m % 2)) ((m - 1) / 2) n 1 = true)
    (a : ℕ) : ∃ k < 3, Enough m ((a + k) % m) := by
  have low : ∀ b, 2 * b < m → more r (m + 2 * (m % 2)) b = true → Enough m b := by
    intro b hb h
    rw [more, Nat.blt_eq] at h
    exact lt_of_lt_of_le h (Nat.mul_le_mul_left 4 (hr b hb))
  have refl : ∀ b, b < m → Enough m (m - 1 - b) → Enough m b := by
    intro b hb h
    rwa [Enough, cutCount_reflect hb] at h
  have key := coverRow_spec hc h1 (by omega)
  have g1 := low 1 (by omega) h1
  have hlt := Nat.mod_lt a (by omega : 0 < m)
  have hmod : ∀ k, (a + k) % m = (a % m + k) % m := fun k => by rw [Nat.mod_add_mod]
  simp only [hmod]
  generalize a % m = b at hlt ⊢
  have pick : ∀ k c, k < 3 → Enough m c → c < m ∧ (b + k = c ∨ b + k = c + m) →
      ∃ k < 3, Enough m ((b + k) % m) := by
    rintro k c hk hc ⟨hcm, h | h⟩
    · exact ⟨k, hk, by rwa [h, Nat.mod_eq_of_lt hcm]⟩
    · exact ⟨k, hk, by rwa [h, Nat.add_mod_right, Nat.mod_eq_of_lt hcm]⟩
  rcases Nat.lt_or_ge b ((m - 1) / 2) with hb | hb
  · rcases Nat.eq_zero_or_pos b with rfl | hb0
    · exact pick 1 1 (by omega) g1 (by omega)
    · rcases key b hb0 hb with (h | h) | ⟨h', h⟩
      · exact pick 0 b (by omega) (low b (by omega) h) (by omega)
      · exact pick 1 (b + 1) (by omega) (low _ (by omega) h) (by omega)
      · exact pick 2 (b + 2) (by omega) (low _ (by omega) h) (by omega)
  ·
    rcases Nat.lt_or_ge (b + 3) m with hb3 | hb3
    · rcases Nat.lt_or_ge (m - 3 - b) ((m - 1) / 2) with hd | hd
      · rcases key (m - 3 - b) (by omega) hd with (h | h) | ⟨h', h⟩
        · exact pick 2 (b + 2) (by omega) (refl _ (by omega) (by
            rw [show m - 1 - (b + 2) = m - 3 - b by omega]; exact low _ (by omega) h)) (by omega)
        · exact pick 1 (b + 1) (by omega) (refl _ (by omega) (by
            rw [show m - 1 - (b + 1) = m - 3 - b + 1 by omega]; exact low _ (by omega) h)) (by omega)
        · exact pick 0 b (by omega) (refl _ (by omega) (by
            rw [show m - 1 - b = m - 3 - b + 2 by omega]; exact low _ (by omega) h)) (by omega)
      · omega
    · have g2 : Enough m (m - 2) := refl _ (by omega) (by
        rw [show m - 1 - (m - 2) = 1 by omega]; exact g1)
      rcases Nat.lt_or_ge b (m - 1) with h | h
      · exact pick (m - 2 - b) (m - 2) (by omega) g2 (by omega)
      · exact pick 2 1 (by omega) g1 (by omega)
def IsTableBelow (rows : List ℕ) (m : ℕ) : Prop := ∀ i, i + 1 < m → IsRow (rows.getD i 0) (i + 1)
theorem checkRows_spec {rows : List ℕ} : ∀ {n m : ℕ} {rest down : List ℕ}, 3 ≤ m →
    checkRows rows.tail n m rest down = true → IsTableBelow rows m →
    (∀ i, rest.getD i 0 = rows.getD (m - 1 + i) 0) →
    (∀ i, i + 1 < m → down.getD i 0 = rows.getD (m - 2 - i) 0) →
    IsTableBelow rows (m + n) ∧
      ∀ j, m ≤ j → j < m + n → ∀ a, ∃ k < 3, Enough j ((a + k) % j)
  | 0, m, _, _, _, _, hT, _, _ => ⟨hT, fun j h1 h2 => absurd h1 (by omega)⟩
  | n + 1, m, [], _, _, h, _, _, _ => absurd h Bool.false_ne_true
  | n + 1, m, r :: rest, down, hm, h, hT, hrest, hdown => by
    simp only [checkRows, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hr : r = rows.getD (m - 1) 0 := hrest 0
    have hrow : IsRow r m := by
      intro a ha
      rcases a with - | a
      · rw [digit_zero_right]; exact h1.trans (one_le_cutCount_zero (by omega))
      · rw [digit_succ, add_comm a 1]
        refine checkRow_spec (by omega) h2 (fun i hi => ?_) (fun i hi => ?_) a (by omega)
        · rw [show rows.tail.getD i 0 = rows.getD (i + 1) 0 by cases rows <;> simp,
            show 1 + 1 + i = i + 1 + 1 by ring]
          exact hT (i + 1) (by omega)
        · rw [hdown i hi, show m - 1 - i = m - 2 - i + 1 by omega]
          exact hT _ (by omega)
    have hT' : IsTableBelow rows (m + 1) := by
      intro i hi
      rcases Nat.lt_or_ge (i + 1) m with h6 | h6
      · exact hT i h6
      · obtain rfl : i = m - 1 := by omega
        rw [← hr, show m - 1 + 1 = m by omega]; exact hrow
    obtain ⟨g1, g2⟩ := checkRows_spec (m := m + 1) (by omega) h5 hT' (fun i => by
        rw [show m + 1 - 1 + i = m - 1 + (i + 1) by omega, ← hrest (i + 1), List.getD_cons_succ])
      (fun i hi => by
        rcases i with - | i
        · exact hr
        · rw [List.getD_cons_succ, hdown i (by omega)]
          congr 1
          omega)
    refine ⟨by rwa [show m + (n + 1) = m + 1 + n by ring], fun j h6 h7 => ?_⟩
    rcases Nat.eq_or_lt_of_le h6 with rfl | h8
    · exact enough_of_coverRow hm hrow h3 h4
    · exact g2 j h8 (by omega)
theorem of_checkFrom {rows : List ℕ} {n m : ℕ} (hm : 3 ≤ m) (h : checkFrom rows n m = true)
    (hT : IsTableBelow rows m) : IsTableBelow rows (m + n) ∧
      ∀ j, m ≤ j → j < m + n → ∀ a, ∃ k < 3, Enough j ((a + k) % j) := by
  rw [checkFrom, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hl, h⟩ := h
  refine checkRows_spec hm h hT (fun i => ?_) (fun i hi => ?_)
  · simp [List.getD_eq_getElem?_getD]
  · have hlen : (rows.take (m - 1)).length = m - 1 := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, hlen]; omega),
      List.getD_eq_getElem _ _ (by omega), List.getElem_reverse, List.getElem_take]
    congr 1
    omega
end CyclicCut
end
section
namespace CyclicCut
private def computeRows (T : Nat) : List Nat := Id.run do
  let half := fun (m a : Nat) => if 2 * a < m then a else m - 1 - a
  let mut z : Array (Array Nat) := #[#[], #[1]]
  for m in [2:T + 1] do
    let mut r : Array Nat := #[1]
    for a in [1:(m + 1) / 2] do
      r := r.push ((z[m - a]!)[half (m - a) a]! + (z[a + 1]!)[half (a + 1) (m % (a + 1))]! -
        (if Nat.gcd (m + 1) (a + 1) = 1 then 1 else 0))
    z := z.push r
  let mut need : Array (Array Bool) := z.map fun r => r.map fun _ => false
  let mut out : List Nat := []
  for i in [0:T] do
    let m := T - i
    let row := z[m]!
    let h := (m - 1) / 2
    let mut nd := need[m]!
    need := need.set! m #[]
    if 3 ≤ m then
      let good := fun a => decide (a ≤ h) && decide (m + 2 * (m % 2) < 4 * row[a]!)
      nd := nd.set! 1 true
      let mut a := 1
      for _ in [0:m] do
        if h ≤ a + 1 then break
        let c := ([a + 3, a + 2, a + 1].find? fun c => good c && nd[c]!) <|>
          [a + 3, a + 2, a + 1].find? good
        a := c.getD (a + 1)
        nd := nd.set! a true
    nd := nd.set! 0 true
    let mut packed := 0
    for j in [0:row.size] do
      let a := row.size - 1 - j
      packed := 1024 * packed + if nd[a]! then row[a]! else 0
      if nd[a]! && 0 < a then
        need := need.modify (m - a) fun r => r.set! (half (m - a) a) true
        need := need.modify (a + 1) fun r => r.set! (half (a + 1) (m % (a + 1))) true
    out := packed :: out
  return out
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def smallRows : List ℕ := eval% computeRows 1999
end CyclicCut
end
section
namespace CyclicCut
set_option maxRecDepth 100000 in
theorem checkFrom_3 : checkFrom smallRows 597 3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem checkFrom_600 : checkFrom smallRows 250 600 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem checkFrom_850 : checkFrom smallRows 200 850 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem checkFrom_1050 : checkFrom smallRows 200 1050 = true := by
  decide +kernel
end CyclicCut
end
section
namespace CyclicCut
set_option maxRecDepth 100000 in
theorem checkFrom_1250 : checkFrom smallRows 150 1250 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem checkFrom_1400 : checkFrom smallRows 150 1400 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem checkFrom_1550 : checkFrom smallRows 150 1550 = true := by
  decide +kernel
end CyclicCut
end
section
namespace CyclicCut
set_option maxRecDepth 100000 in
theorem checkFrom_1700 : checkFrom smallRows 150 1700 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem checkFrom_1850 : checkFrom smallRows 150 1850 = true := by
  decide +kernel
end CyclicCut
end
section
namespace CyclicCut
private theorem below_three : IsTableBelow smallRows 3 := by
  have h : smallRows.getD 0 0 = 1 ∧ smallRows.getD 1 0 = 1 := by decide +kernel
  intro i hi a ha
  obtain rfl : a = 0 := by omega
  have h1 : smallRows.getD i 0 = 1 := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact h.1
    · exact h.2
  rw [h1]
  exact one_le_cutCount_zero (by omega)
theorem enough_of_lt_2000 {m : ℕ} (h1 : 3 ≤ m) (h2 : m < 2000) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  have t3 := of_checkFrom (by norm_num) checkFrom_3 below_three
  have t600 := of_checkFrom (by norm_num) checkFrom_600 t3.1
  have t850 := of_checkFrom (by norm_num) checkFrom_850 t600.1
  have t1050 := of_checkFrom (by norm_num) checkFrom_1050 t850.1
  have t1250 := of_checkFrom (by norm_num) checkFrom_1250 t1050.1
  have t1400 := of_checkFrom (by norm_num) checkFrom_1400 t1250.1
  have t1550 := of_checkFrom (by norm_num) checkFrom_1550 t1400.1
  have t1700 := of_checkFrom (by norm_num) checkFrom_1700 t1550.1
  have t1850 := of_checkFrom (by norm_num) checkFrom_1850 t1700.1
  rcases Nat.lt_or_ge m 600 with h600 | h600
  · exact t3.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 850 with h850 | h850
  · exact t600.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1050 with h1050 | h1050
  · exact t850.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1250 with h1250 | h1250
  · exact t1050.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1400 with h1400 | h1400
  · exact t1250.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1550 with h1550 | h1550
  · exact t1400.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1700 with h1700 | h1700
  · exact t1550.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1850 with h1850 | h1850
  · exact t1700.2 m (by omega) (by omega) a
  exact t1850.2 m (by omega) (by omega) a
end CyclicCut
end
section
namespace CyclicCut
open Finset
theorem card_coprime_le (n : ℕ) :
    #{p ∈ Ioc 0 n ×ˢ Ioc 0 n | p.1.Coprime p.2} ≤ 2 * totientSum n := by
  classical
  have half : #((Ioc 0 n).sigma fun y => {x ∈ Ico 1 (1 + y) | y.Coprime x}) = totientSum n := by
    rw [card_sigma, totientSum]
    refine sum_congr (by ext; simp; omega) fun y _ => ?_
    exact Nat.filter_coprime_Ico_eq_totient y 1
  have h1 : ({p ∈ Ioc 0 n ×ˢ Ioc 0 n | p.1.Coprime p.2} : Finset (ℕ × ℕ)) ⊆
      ((Ioc 0 n).sigma fun y => {x ∈ Ico 1 (1 + y) | y.Coprime x}).image (fun z => (z.1, z.2)) ∪
      ((Ioc 0 n).sigma fun y => {x ∈ Ico 1 (1 + y) | y.Coprime x}).image (fun z => (z.2, z.1)) := by
    rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, mem_Ioc] at h
    simp only [mem_union, mem_image, mem_sigma, mem_filter, mem_Ioc, mem_Ico, Sigma.exists,
      Prod.mk.injEq]
    rcases le_total x y with hxy | hxy
    · exact .inr ⟨y, x, ⟨h.1.2, by omega, h.2.symm⟩, rfl, rfl⟩
    · exact .inl ⟨x, y, ⟨h.1.1, by omega, h.2⟩, rfl, rfl⟩
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (card_image_le.trans half.le) (card_image_le.trans half.le)
theorem card_dvd_pairs (n j : ℕ) :
    #{p ∈ Ioc 0 n ×ˢ Ioc 0 n | j ∣ p.1 ∧ j ∣ p.2} = (n / j) * (n / j) := by
  rw [filter_product, card_product, Nat.Ioc_filter_dvd_card_eq_div]
theorem sum_inv_sq_odd_le (K : ℕ) :
    ∑ i ∈ range K, 1 / ((17 + 2 * i : ℚ) ^ 2) ≤ 1 / 32 - 1 / (2 * (16 + 2 * (K : ℚ))) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ]
    have h : 1 / ((17 + 2 * K : ℚ) ^ 2) ≤
        1 / (2 * (16 + 2 * (K : ℚ))) - 1 / (2 * (16 + 2 * ((K + 1 : ℕ) : ℚ))) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith
theorem le_totientSum (n : ℕ) : (0.2665 : ℚ) * n ^ 2 ≤ totientSum n := by
  classical
  let J : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let f : ℕ → Finset (ℕ × ℕ) := fun j => {p ∈ Ioc 0 n ×ˢ Ioc 0 n | j ∣ p.1 ∧ j ∣ p.2}
  have hcover : Ioc 0 n ×ˢ Ioc 0 n ⊆ {p ∈ Ioc 0 n ×ˢ Ioc 0 n | p.1.Coprime p.2} ∪
      (J.biUnion f ∪ (range n).biUnion fun i => f (17 + 2 * i)) := by
    rintro ⟨x, y⟩ h
    by_cases hc : x.Coprime y
    · exact mem_union_left _ (mem_filter.2 ⟨h, hc⟩)
    refine mem_union_right _ ?_
    obtain ⟨p, hp, hx, hy⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    have hpn : p ≤ n := by
      have := mem_Ioc.1 (mem_product.1 h).1
      exact (Nat.le_of_dvd this.1 hx).trans this.2
    rcases Nat.lt_or_ge p 17 with h17 | h17
    · refine mem_union_left _ (mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨h, hx, hy⟩⟩)
      have h2 := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by decide)
    · have hodd := hp.eq_two_or_odd
      refine mem_union_right _ (mem_biUnion.2 ⟨(p - 17) / 2, mem_range.2 (by omega), ?_⟩)
      rw [show 17 + 2 * ((p - 17) / 2) = p by omega]
      exact mem_filter.2 ⟨h, hx, hy⟩
  have h1 := (card_le_card hcover).trans ((card_union_le _ _).trans (add_le_add (card_coprime_le n)
    ((card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le))))
  simp only [f, card_dvd_pairs, card_product, Nat.card_Ioc, Nat.sub_zero] at h1
  have h2 : (n * n : ℚ) ≤ 2 * totientSum n + (∑ j ∈ J, ((n / j : ℕ) : ℚ) * (n / j : ℕ) +
      ∑ i ∈ range n, ((n / (17 + 2 * i) : ℕ) : ℚ) * (n / (17 + 2 * i) : ℕ)) := by exact_mod_cast h1
  have h3 : ∀ j : ℕ, ((n / j : ℕ) : ℚ) * (n / j : ℕ) ≤ n ^ 2 * (1 / (j : ℚ) ^ 2) := fun j => by
    have := Nat.cast_div_le (α := ℚ) (m := n) (n := j)
    calc ((n / j : ℕ) : ℚ) * (n / j : ℕ) ≤ (n / j) * (n / j) := by gcongr
      _ = n ^ 2 * (1 / (j : ℚ) ^ 2) := by ring
  have h4 : ∑ j ∈ J, ((n / j : ℕ) : ℚ) * (n / j : ℕ) ≤ n ^ 2 * 0.43571 := by
    refine (sum_le_sum fun j _ => h3 j).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [J]
    norm_num
  have h5 : ∑ i ∈ range n, ((n / (17 + 2 * i) : ℕ) : ℚ) * (n / (17 + 2 * i) : ℕ) ≤
      n ^ 2 * (1 / 32) := by
    refine (sum_le_sum fun i _ => h3 (17 + 2 * i)).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := sum_inv_sq_odd_le n
    have h6 : (0 : ℚ) ≤ 1 / (2 * (16 + 2 * n)) := by positivity
    push_cast
    linarith
  nlinarith
end CyclicCut
end
section
section
open Finset ArithmeticFunction
theorem CyclicCut.sum_card_divisors_le {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Ico 1 n, (k.divisors.card : ℝ) ≤ n * (1 + Real.log n) := by
  refine le_trans (b := ∑ k ∈ Ioc 0 n, (sigma 0 k : ℝ)) ?_ ?_
  · simp only [sigma_zero_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
      have := Finset.mem_Ico.1 hk
      exact Finset.mem_Ioc.2 (by omega)) (by intros; positivity)
  rw [← Nat.cast_sum, sum_Ioc_sigma0_eq_sum_div, Nat.cast_sum]
  refine le_trans (b := (n : ℝ) * (harmonic n : ℝ)) ?_
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add, mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← div_eq_mul_inv]
  exact Nat.cast_div_le
end
namespace CyclicCut
theorem log_le_of_pow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 6.6247 + x / 2048 := by
  have h1 : Real.log (x / 2048) ≤ x / 2048 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log 2048 = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div hx.ne' (by norm_num), h2] at h1
  have := Real.log_two_lt_d9
  linarith
theorem enough_of_large {m : ℕ} (hm : 1440000 ≤ m) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  obtain ⟨r, h1, h2⟩ : ∃ r, r * r ≤ m ∧ m < (r + 1) * (r + 1) :=
    ⟨m.sqrt, Nat.sqrt_le m, Nat.lt_succ_sqrt m⟩
  have hr : 1200 ≤ r := by
    by_contra! h
    have : (r + 1) * (r + 1) ≤ 1200 * 1200 := Nat.mul_le_mul h h
    omega
  refine enough_of_ratio (c := 0.265) (fun k => (k.divisors.card : ℚ)) (by omega) h1 h2
    (by norm_num) (fun n h0 hn => ?_)
    (fun k hk _ => (isTwoSided_card_divisors k hk).hasDiscrepancy) (fun _ => by positivity) ?_ a
  · rcases Nat.lt_or_ge n 200 with h | h
    · have key : ∀ n < 200, 265 * (n * (n + 1)) ≤ 1000 * totientSum n := by decide +kernel
      have : (265 * (n * (n + 1)) : ℚ) ≤ 1000 * totientSum n := by exact_mod_cast key n h
      linarith
    · have h3 := le_totientSum n
      have h4 : (200 : ℚ) ≤ n := by exact_mod_cast h
      nlinarith
  · have h3 := sum_card_divisors_le (n := 2 * r) (by omega)
    have hr' : (1200 : ℝ) ≤ r := by exact_mod_cast hr
    have h4 := log_le_of_pow (x := ((2 * r : ℕ) : ℝ)) (by push_cast; linarith)
    have h5 : ∑ k ∈ Finset.Ico 1 (2 * r), (k.divisors.card : ℝ) ≤
        (2 * r) * (7.6247 + r / 1024) := by
      refine h3.trans ?_
      push_cast at h4 ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : (r * r + 2 : ℝ) <
        4 * (1 + 0.265 * (r * r) - ∑ k ∈ Finset.Ico 1 (2 * r), (k.divisors.card : ℝ)) := by
      nlinarith
    exact_mod_cast (by push_cast; norm_num at h6 ⊢; linarith :
      (((r * r + 2 : ℚ)) : ℝ) <
        ((4 * (1 + 0.265 * (r * r) - ∑ k ∈ Finset.Ico 1 (2 * r), (k.divisors.card : ℚ)) : ℚ) : ℝ))
end CyclicCut
end
section
namespace BrickHamiltonian
abbrev BrickVertex (d m : ℕ) : Type := Fin d × ZMod m × Bool
def brickStep (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m)
    (v : BrickVertex d m) (c : Fin 3) : BrickVertex d m :=
  match c, v with
  | 0, (k, j, b) => (k, j, !b)
  | 1, (k, j, true) => (k, j + 1, false)
  | 1, (k, j, false) => (k, j - 1, true)
  | 2, (k, j, true) =>
    if h : k.val + 1 < d then (⟨k.val + 1, h⟩, j, false)
    else (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, j + q, false)
  | 2, (k, j, false) =>
    if h : 0 < k.val then (⟨k.val - 1, by omega⟩, j, true)
    else (⟨d - 1, by have := Nat.pos_of_ne_zero (NeZero.ne d); omega⟩, j - q, true)
theorem brickStep_snd_snd (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m)
    (v : BrickVertex d m) (c : Fin 3) : (brickStep d m q v c).2.2 = !v.2.2 := by
  rcases v with ⟨k, j, _ | _⟩ <;> fin_cases c <;> simp [brickStep] <;> split_ifs <;> rfl
theorem brickStep_involutive (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m)
    (v : BrickVertex d m) (c : Fin 3) : brickStep d m q (brickStep d m q v c) c = v := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rcases v with ⟨k, j, b⟩
  fin_cases c
  · cases b <;> simp [brickStep]
  · cases b <;> simp [brickStep]
  · cases b
    · simp only [brickStep]
      by_cases hk : 0 < k.val
      · have hk1 : k.val - 1 + 1 < d := by omega
        simp [hk, Nat.sub_add_cancel hk]
      · have hk0 : k.val = 0 := by omega
        have hd1 : ¬ (d - 1) + 1 < d := by omega
        simp [hd1, Fin.ext_iff, hk0]
    · simp only [brickStep]
      by_cases hk : k.val + 1 < d
      · have hk0 : 0 < k.val + 1 := by omega
        simp [hk, hk0]
      · have hkd : k.val = d - 1 := by omega
        have hdk : ¬ d - 1 + 1 < d := by omega
        simp [hkd, hdk, Fin.ext_iff]
def isWrap (d : ℕ) {m : ℕ} (e : BrickVertex d m × Fin 3) : Prop :=
  e.2 = 2 ∧ ((e.1.1.val = d - 1 ∧ e.1.2.2 = true) ∨ (e.1.1.val = 0 ∧ e.1.2.2 = false))
instance instDecidablePredIsWrap (d m : ℕ) : DecidablePred (isWrap d (m := m)) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))
def IsCyclicBrickChain (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m)
    (L : List (BrickVertex d m × Fin 3)) : Prop :=
  ∀ p ∈ L.zip (L.rotate 1), p.2.1 = brickStep d m q p.1.1 p.1.2
structure BrickCycle (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m) where
  entries : List (BrickVertex d m × Fin 3)
  nodup : (entries.map Prod.fst).Nodup
  length_eq : entries.length = 2 * d * m
  chain : IsCyclicBrickChain d m q entries
  hasWrap : ∃ e ∈ entries, isWrap d e
  hasColor1 : 2 ≤ d → ∃ e ∈ entries, e.2 = 1
section ChainHelpers
theorem mem_zip_rotate_iff_exists_getElem {α : Type*} {L : List α} {p : α × α} :
    p ∈ L.zip (L.rotate 1) ↔
      ∃ (i : ℕ) (hi : i < L.length),
        p = (L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hil : i < L.length := by
      simpa [List.length_zip, List.length_rotate] using hi
    refine ⟨i, hil, ?_⟩
    simp [List.getElem_zip, List.getElem_rotate]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by simp [List.length_zip, List.length_rotate, hi], ?_⟩
    simp [List.getElem_zip, List.getElem_rotate]
theorem isCyclicBrickChain_of_forall_getElem {d m : ℕ} [NeZero d] [NeZero m] {q : ZMod m}
    {L : List (BrickVertex d m × Fin 3)}
    (h : ∀ (i : ℕ) (hi : i < L.length),
      (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1 =
        brickStep d m q (L[i]'hi).1 (L[i]'hi).2) :
    IsCyclicBrickChain d m q L := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_zip_rotate_iff_exists_getElem.mp hp
  exact h i hi
def IsBrickSeg {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) : Prop :=
  seg.IsChain fun a b => b.1 = brickStep d m q a.1 a.2
theorem isBrickSeg_of_forall_getElem {d m : ℕ} [NeZero d] [NeZero m] {q : ZMod m}
    {seg : List (BrickVertex d m × Fin 3)}
    (h : ∀ (i : ℕ) (hi : i + 1 < seg.length),
      (seg[i + 1]'hi).1 = brickStep d m q (seg[i]'(by omega)).1 (seg[i]'(by omega)).2) :
    IsBrickSeg q seg :=
  List.isChain_iff_getElem.mpr h
theorem isCyclicBrickChain_iff_isBrickSeg_and_last {d m : ℕ} [NeZero d] [NeZero m] {q : ZMod m}
    {L : List (BrickVertex d m × Fin 3)} (hL : L ≠ []) :
    IsCyclicBrickChain d m q L ↔
      IsBrickSeg q L ∧ (L.head hL).1 = brickStep d m q (L.getLast hL).1 (L.getLast hL).2 := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
  constructor
  · intro hc
    refine ⟨List.isChain_iff_getElem.mpr fun i hi => ?_, ?_⟩
    · have := hc _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨i, by omega, rfl⟩)
      simpa [Nat.mod_eq_of_lt hi] using this
    · have := hc _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨L.length - 1, by omega, rfl⟩)
      have hm : ((L.length - 1) + 1) % L.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm, List.head_eq_getElem_zero, List.getLast_eq_getElem] using this
  · rintro ⟨hseg, hlast⟩ p hp
    obtain ⟨i, hi, rfl⟩ := mem_zip_rotate_iff_exists_getElem.mp hp
    by_cases hi1 : i + 1 < L.length
    · have hc := (List.isChain_iff_getElem.mp hseg) i hi1
      simpa [Nat.mod_eq_of_lt hi1] using hc
    · have hieq : i = L.length - 1 := by omega
      subst hieq
      have hm : ((L.length - 1) + 1) % L.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm, List.head_eq_getElem_zero, List.getLast_eq_getElem] using hlast
theorem isCyclicBrickChain_flatMap {α : Type*} {d m : ℕ} [NeZero d] [NeZero m] {q : ZMod m}
    (L : List α) (nextStart : α → BrickVertex d m)
    (f : α → List (BrickVertex d m × Fin 3))
    (hf_ne : ∀ a ∈ L, f a ≠ [])
    (hf_seg : ∀ a ∈ L, IsBrickSeg q (f a))
    (hf_head : ∀ a ∈ L, (ha : f a ≠ []) → ((f a).head ha).1 = nextStart a)
    (hf_step : ∀ p ∈ L.zip (L.rotate 1), ∀ ha : f p.1 ≠ [],
      nextStart p.2 = brickStep d m q ((f p.1).getLast ha).1 ((f p.1).getLast ha).2) :
    IsCyclicBrickChain d m q (L.flatMap f) := by
  by_cases hL : L = []
  · subst hL; simp [IsCyclicBrickChain]
  have hseg_append : ∀ (M : List α), (∀ a ∈ M, f a ≠ []) → (∀ a ∈ M, IsBrickSeg q (f a)) →
      (∀ i (hi : i + 1 < M.length),
        ∀ ha : f (M[i]'(by omega)) ≠ [],
        ∀ hb : f (M[i + 1]'hi) ≠ [],
          ((f (M[i + 1]'hi)).head hb).1 =
            brickStep d m q ((f (M[i]'(by omega))).getLast ha).1
              ((f (M[i]'(by omega))).getLast ha).2) →
      IsBrickSeg q (M.flatMap f) := by
    intro M
    induction M with
    | nil => intro _ _ _; simp [IsBrickSeg]
    | cons x xs ih =>
      intro hne hseg hlink
      simp only [List.flatMap_cons]
      have hx_ne : f x ≠ [] := hne x List.mem_cons_self
      have hx_seg : IsBrickSeg q (f x) := hseg x List.mem_cons_self
      cases xs with
      | nil => simpa using hx_seg
      | cons y ys =>
        have hxs_ne : (y :: ys).flatMap f ≠ [] := by
          simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
          intro h0
          exact absurd h0 (hne y (by simp))
        have hy_ne : f y ≠ [] := hne y (by simp)
        have hxs_seg : IsBrickSeg q ((y :: ys).flatMap f) := by
          apply ih (fun a ha => hne a (by simp [ha])) (fun a ha => hseg a (by simp [ha]))
          intro i hi ha hb
          exact hlink (i + 1) (by simpa using hi) ha hb
        refine hx_seg.append hxs_seg ?_
        intro u hu v hv
        rw [List.getLast?_eq_some_getLast hx_ne, Option.mem_some_iff] at hu
        rw [List.head?_eq_some_head hxs_ne, Option.mem_some_iff] at hv
        have hhead : ((y :: ys).flatMap f).head hxs_ne = (f y).head hy_ne := by
          change (f y ++ ys.flatMap f).head _ = (f y).head hy_ne
          exact List.head_append_of_ne_nil hy_ne
        rw [← hu, ← hv, hhead]
        exact hlink 0 (by simp) hx_ne hy_ne
  have hFM_ne : L.flatMap f ≠ [] := by
    rcases L with _ | ⟨a, as⟩
    · exact absurd rfl hL
    · simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro h0
      exact absurd h0 (hf_ne a List.mem_cons_self)
  rw [isCyclicBrickChain_iff_isBrickSeg_and_last hFM_ne]
  refine ⟨hseg_append L hf_ne hf_seg ?_, ?_⟩
  · intro i hi ha hb
    have hmem : (L[i]'(by omega), L[i + 1]'hi) ∈ L.zip (L.rotate 1) := by
      rw [mem_zip_rotate_iff_exists_getElem]
      exact ⟨i, by omega, by simp [Nat.mod_eq_of_lt hi]⟩
    rw [hf_head _ (List.getElem_mem _) hb]
    exact hf_step _ hmem ha
  · obtain ⟨a, as, rfl⟩ : ∃ a as, L = a :: as := List.exists_cons_of_ne_nil hL
    have ha_ne : f a ≠ [] := hf_ne a List.mem_cons_self
    have hhead_fm : ((a :: as).flatMap f).head hFM_ne = (f a).head ha_ne := by
      simp only [List.flatMap_cons]
      exact List.head_append_of_ne_nil ha_ne
    have hlast_ne : f ((a :: as).getLast hL) ≠ [] := hf_ne _ (List.getLast_mem hL)
    have hlast_fm : ((a :: as).flatMap f).getLast hFM_ne =
        (f ((a :: as).getLast hL)).getLast hlast_ne := by
      have hfm : (a :: as).flatMap f = (a :: as).dropLast.flatMap f ++ f ((a :: as).getLast hL) := by
        conv_lhs => rw [← List.dropLast_append_getLast hL]
        simp [List.flatMap_append]
      exact (List.getLast_congr hFM_ne (List.append_ne_nil_of_right_ne_nil _ hlast_ne) hfm).trans
        (List.getLast_append_of_ne_nil _ hlast_ne)
    rw [hhead_fm, hlast_fm, hf_head a List.mem_cons_self ha_ne]
    have hmem : ((a :: as).getLast hL, (a :: as).head hL) ∈
        (a :: as).zip ((a :: as).rotate 1) := by
      rw [mem_zip_rotate_iff_exists_getElem]
      refine ⟨(a :: as).length - 1, by simp, ?_⟩
      simp [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    simpa using hf_step _ hmem hlast_ne
def revSeg {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m) :
    List (BrickVertex d m × Fin 3) → BrickVertex d m → List (BrickVertex d m × Fin 3)
  | [], _ => []
  | [e], v => [(v, e.2)]
  | e :: e' :: rest, v => revSeg q (e' :: rest) v ++ [(e'.1, e.2)]
theorem revSeg_ne_nil {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    {seg : List (BrickVertex d m × Fin 3)} (hseg : seg ≠ []) (v : BrickVertex d m) :
    revSeg q seg v ≠ [] := by
  cases seg with
  | nil => exact absurd rfl hseg
  | cons _ rest =>
    cases rest with
    | nil => simp [revSeg]
    | cons _ _ => simp [revSeg]
theorem revSeg_length {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (v : BrickVertex d m) :
    (revSeg q seg v).length = seg.length := by
  match seg with
  | [] => simp [revSeg]
  | [_] => simp [revSeg]
  | e :: e' :: rest =>
    simp only [revSeg, List.length_append, List.length_cons, List.length_nil]
    rw [revSeg_length q (e' :: rest) v]
    simp
theorem revSeg_head {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (hseg : seg ≠ []) (v : BrickVertex d m) :
    ((revSeg q seg v).head (revSeg_ne_nil q hseg v)).1 = v := by
  match seg with
  | [] => exact absurd rfl hseg
  | [_] => simp [revSeg]
  | e :: e' :: rest =>
    simp only [revSeg]
    rw [List.head_append_of_ne_nil (revSeg_ne_nil q (by simp) v)]
    exact revSeg_head q (e' :: rest) (by simp) v
theorem revSeg_getLast_step {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (hseg : seg ≠ []) (v : BrickVertex d m)
    (hchain : IsBrickSeg q seg)
    (hstep : v = brickStep d m q (seg.getLast hseg).1 (seg.getLast hseg).2) :
    (seg.head hseg).1 =
      brickStep d m q ((revSeg q seg v).getLast (revSeg_ne_nil q hseg v)).1
        ((revSeg q seg v).getLast (revSeg_ne_nil q hseg v)).2 := by
  match seg with
  | [] => exact absurd rfl hseg
  | [e] =>
    simp only [List.head_cons, List.getLast_singleton] at hstep ⊢
    simp only [revSeg, List.getLast_singleton]
    rw [hstep, brickStep_involutive]
  | e :: e' :: rest =>
    simp only [revSeg, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_singleton, List.head_cons]
    have hc := (List.isChain_cons_cons.mp hchain).1
    rw [hc, brickStep_involutive]
theorem isBrickSeg_revSeg {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (v : BrickVertex d m)
    (hchain : IsBrickSeg q seg)
    (hstep : ∀ hne : seg ≠ [], v = brickStep d m q (seg.getLast hne).1 (seg.getLast hne).2) :
    IsBrickSeg q (revSeg q seg v) := by
  match seg with
  | [] => simp [revSeg, IsBrickSeg]
  | [_] => simp [revSeg, IsBrickSeg]
  | e :: e' :: rest =>
    have hch := List.isChain_cons_cons.mp hchain
    have ih : IsBrickSeg q (revSeg q (e' :: rest) v) :=
      isBrickSeg_revSeg q (e' :: rest) v hch.2 (fun _ => hstep (by simp))
    simp only [revSeg]
    refine ih.append (List.isChain_singleton _) ?_
    intro u hu w hw
    have hne' : revSeg q (e' :: rest) v ≠ [] := revSeg_ne_nil q (by simp) v
    rw [List.getLast?_eq_some_getLast hne', Option.mem_some_iff] at hu
    simp only [List.head?_cons, Option.mem_some_iff] at hw
    rw [← hu, ← hw]
    exact revSeg_getLast_step q (e' :: rest) (by simp) v hch.2 (hstep (by simp))
theorem map_fst_revSeg_perm {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (hseg : seg ≠ []) (v : BrickVertex d m) :
    List.Perm ((revSeg q seg v).map Prod.fst) (v :: seg.tail.map Prod.fst) := by
  match seg with
  | [] => exact absurd rfl hseg
  | [_] => simp [revSeg]
  | e :: e' :: rest =>
    have ih := map_fst_revSeg_perm q (e' :: rest) (by simp) v
    simp only [revSeg, List.map_append, List.map_cons, List.map_nil, List.tail_cons]
    refine (List.Perm.append_right [e'.1] ih).trans ?_
    rw [List.cons_append]
    exact List.Perm.cons v (List.perm_append_singleton e'.1 (rest.map Prod.fst))
theorem exists_mem_color_revSeg_iff {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (v : BrickVertex d m) (c : Fin 3) :
    (∃ e ∈ revSeg q seg v, e.2 = c) ↔ (∃ e ∈ seg, e.2 = c) := by
  match seg with
  | [] => simp [revSeg]
  | [_] => simp [revSeg]
  | e :: e' :: rest =>
    have ih := exists_mem_color_revSeg_iff q (e' :: rest) v c
    simp only [revSeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x, hx | rfl, hxc⟩
      · obtain ⟨y, hy, rfl⟩ := ih.mp ⟨x, hx, hxc⟩
        exact ⟨y, Or.inr (List.mem_cons.mp hy), rfl⟩
      · exact ⟨e, Or.inl rfl, hxc⟩
    · rintro ⟨x, rfl | hx, hxc⟩
      · exact ⟨(e'.1, x.2), Or.inr rfl, hxc⟩
      · obtain ⟨y, hy, hyc⟩ := ih.mpr ⟨x, List.mem_cons.mpr hx, hxc⟩
        exact ⟨y, Or.inl hy, hyc⟩
theorem nodup_of_forall_mem_of_length_eq {α : Type*} [Fintype α] [DecidableEq α]
    {L : List α} (hmem : ∀ a : α, a ∈ L) (hlen : L.length = Fintype.card α) : L.Nodup := by
  change (L : Multiset α).Nodup
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  apply le_antisymm L.toFinset_card_le
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a =>
    List.mem_toFinset.mpr (hmem a)
  change L.length ≤ L.toFinset.card
  rw [huniv, Finset.card_univ, hlen]
end ChainHelpers
section CaseZero
def brickCycleMOne (d : ℕ) [NeZero d] (q : ZMod 1) : BrickCycle d 1 q where
  entries := (List.finRange d).flatMap fun k =>
    [((k, 0, false), if k.val = 0 then (1 : Fin 3) else 0), ((k, 0, true), 2)]
  nodup := by
    have hmap : ((List.finRange d).flatMap fun k : Fin d =>
        [((k, (0 : ZMod 1), false), if k.val = 0 then (1 : Fin 3) else 0),
         ((k, 0, true), 2)]).map Prod.fst =
        (List.finRange d).flatMap fun k : Fin d => [(k, (0 : ZMod 1), false), (k, 0, true)] := by
      simp [List.map_flatMap]
    rw [hmap, List.nodup_flatMap]
    refine ⟨fun k _ => by simp, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx hy
    simp only [List.length_finRange] at hi hj
    simp only [List.getElem_finRange, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · exact absurd (congrArg (Fin.val ∘ Prod.fst) hy) (by simp; omega)
    · simp at hy
    · simp at hy
    · exact absurd (congrArg (Fin.val ∘ Prod.fst) hy) (by simp; omega)
  length_eq := by
    simp [List.length_flatMap, List.map_const', mul_comm]
  chain := by
    let f : Fin d → List (BrickVertex d 1 × Fin 3) := fun k =>
      [((k, 0, false), if k.val = 0 then (1 : Fin 3) else 0), ((k, 0, true), 2)]
    have hlast_f : ∀ (k : Fin d) (hk : f k ≠ []), (f k).getLast hk = ((k, 0, true), 2) :=
      fun _ _ => rfl
    refine isCyclicBrickChain_flatMap (List.finRange d) (fun k => (k, 0, false)) f
      (fun k _ => by simp [f]) (fun k _ => ?_) (fun k _ _ => rfl)
      (fun p hp ha => ?_)
    · dsimp only [IsBrickSeg, f]
      rw [List.isChain_cons_cons]
      refine ⟨?_, List.isChain_singleton _⟩
      by_cases hk0 : k.val = 0 <;> simp [hk0, brickStep, Subsingleton.elim (0 - 1 : ZMod 1) 0]
    · obtain ⟨i, hi, hp_eq⟩ := mem_zip_rotate_iff_exists_getElem.mp hp
      simp only [List.length_finRange] at hi
      have hp1 : p.1 = ⟨i, hi⟩ := by simpa using congrArg Prod.fst hp_eq
      have hp2 : p.2 = ⟨(i + 1) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩ := by
        simpa using congrArg Prod.snd hp_eq
      rw [hlast_f p.1 ha, hp1, hp2]
      simp only [brickStep]
      by_cases hi1 : i + 1 < d
      · simp [hi1, Nat.mod_eq_of_lt hi1]
      · have hid : i = d - 1 := by omega
        have hm : (i + 1) % d = 0 := by
          rw [hid, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d)), Nat.mod_self]
        simp [hi1, hm, Subsingleton.elim (0 + q : ZMod 1) 0]
  hasWrap := by
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    refine ⟨((⟨d - 1, by omega⟩, 0, true), 2), ?_, rfl, Or.inl ⟨rfl, rfl⟩⟩
    rw [List.mem_flatMap]
    exact ⟨⟨d - 1, by omega⟩, List.mem_finRange _, by simp⟩
  hasColor1 := by
    intro _
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    refine ⟨((⟨0, hd⟩, 0, false), 1), ?_, rfl⟩
    rw [List.mem_flatMap]
    exact ⟨⟨0, hd⟩, List.mem_finRange _, by simp⟩
end CaseZero
section CaseEven
theorem zmod_eq_zero_of_abs_lt {m g : ℕ} (hgm : g ∣ m) (a : ℤ)
    (b : ℤ) (hb : b.natAbs < g) (heq : ((a : ZMod m) * (g : ZMod m)) = (b : ZMod m)) :
    b = 0 := by
  have hg : 0 < g := by omega
  have hsub : ((a * (g : ℤ) - b : ℤ) : ZMod m) = 0 := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero]
    exact heq
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  obtain ⟨k, hk⟩ := hsub
  obtain ⟨r, rfl⟩ := hgm
  have hgb : (g : ℤ) ∣ b := by
    refine ⟨a - k * (r : ℤ), ?_⟩
    have : (a * (g : ℤ) - b) = (g : ℤ) * (k * (r : ℤ)) := by
      rw [hk]; push_cast; ring
    linarith
  obtain ⟨q, rfl⟩ := hgb
  have hq : q.natAbs * g < g := by
    rwa [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at hb
  have hq0 : q.natAbs = 0 := by
    rcases Nat.eq_zero_or_pos q.natAbs with h0 | hpos
    · exact h0
    · exfalso
      have : g ≤ q.natAbs * g := Nat.le_mul_of_pos_left g hpos
      omega
  have hq0' : q = 0 := Int.natAbs_eq_zero.mp hq0
  simp [hq0']
private theorem nat_div_mod_four (b c q r₁ r₂ r₃ n : ℕ) (hb : 0 < b) (hc : 0 < c)
    (hr₁ : r₁ < b) (hr₂ : r₂ < c) (hr₃ : r₃ < 2)
    (hn : n = ((q * c + r₂) * b + r₁) * 2 + r₃) :
    n % 2 = r₃ ∧ (n / 2) % b = r₁ ∧ ((n / 2) / b) % c = r₂ ∧ ((n / 2) / b) / c = q := by
  have h1 : n / 2 = (q * c + r₂) * b + r₁ := by omega
  have h2 : n % 2 = r₃ := by omega
  have h3 : (n / 2) % b = r₁ := by
    rw [h1, mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁]
  have h4 : (n / 2) / b = q * c + r₂ := by
    rw [h1, mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr₁, add_zero]
  have h5 : ((n / 2) / b) % c = r₂ := by
    rw [h4, mul_comm q c, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂]
  have h6 : ((n / 2) / b) / c = q := by
    rw [h4, mul_comm q c, Nat.mul_add_div hc, Nat.div_eq_of_lt hr₂, add_zero]
  exact ⟨h2, h3, h5, h6⟩
theorem eq_of_nat_mul_u_g_eq_zero {m r g u a b : ℕ} (hg : 0 < g) (hrg : r * g = m)
    (hcop : Nat.Coprime r u) (ha : a < r) (hb : b < r)
    (heq : (a : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
      (b : ZMod m) * ((u : ZMod m) * (g : ZMod m))) : a = b := by
  have cancel_le : ∀ {x y : ℕ}, x ≤ y → x < r → y < r →
      (x : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
      (y : ZMod m) * ((u : ZMod m) * (g : ZMod m)) → x = y := by
    intro x y hxy _ hy hmul
    have hz : (((y - x) * u * g : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hxy]
      linear_combination -hmul
    rw [ZMod.natCast_eq_zero_iff] at hz
    have hdvd : r * g ∣ (y - x) * u * g := hrg ▸ hz
    have hdu : r ∣ (y - x) * u := Nat.dvd_of_mul_dvd_mul_right hg hdvd
    have hdr : r ∣ y - x := hcop.dvd_of_dvd_mul_right hdu
    have hsub0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdr (by omega)
    omega
  rcases le_total a b with hab | hba
  · exact cancel_le hab ha hb heq
  · exact (cancel_le hba hb ha heq.symm).symm
def evenPos (k m g : ℕ) (s : ZMod m) (p i t : ℕ) (b : Bool) : ZMod m :=
  let j0 : ZMod m := (p : ZMod m) * s
  if i < k then
    j0 + (i : ZMod m) * ((g : ZMod m) - 1) + (t : ZMod m)
  else
    let jBase : ZMod m := j0 + (k : ZMod m) * ((g : ZMod m) - 1) - ((i - k : ℕ) : ZMod m) * (g : ZMod m)
    if b then jBase - (t : ZMod m) - 1 else jBase - (t : ZMod m)
def evenColor (k g i t : ℕ) (b : Bool) : Fin 3 :=
  if i < k then if b then (if t + 1 < g then 1 else 2) else 0
  else if b then (if t + 1 < g then 0 else 2) else 1
def evenEntry (k m g : ℕ) (s : ZMod m) (p i t : ℕ) (b : Bool) (hi : i < 2 * k) :
    BrickVertex (2 * k) m × Fin 3 :=
  ((⟨i, hi⟩, evenPos k m g s p i t b, b), evenColor k g i t b)
theorem evenEntry_decode_inj (k m g r u : ℕ) (hk : 0 < k) (hg : 0 < g) (_hr : 0 < r)
    (hrg : r * g = m) (hcop : Nat.Coprime r u) (s : ZMod m) (hs : ((u * g : ℕ) : ZMod m) = s) :
    Function.Injective fun idx : Fin (r * (2 * k) * (2 * g)) =>
      (evenEntry k m g s ((idx.val / 2 / g) / (2 * k)) ((idx.val / 2 / g) % (2 * k))
        ((idx.val / 2) % g) (decide (idx.val % 2 = 1)) (Nat.mod_lt _ (by omega))).1 := by
  intro idx₁ idx₂ heq
  set idx1_1 := idx₁.val / 2
  set idx1_2 := idx₂.val / 2
  set idx2_1 := idx1_1 / g
  set idx2_2 := idx1_2 / g
  set i₁ := idx2_1 % (2 * k)
  set i₂ := idx2_2 % (2 * k)
  set p₁ := idx2_1 / (2 * k)
  set p₂ := idx2_2 / (2 * k)
  set t₁ := idx1_1 % g
  set t₂ := idx1_2 % g
  set b₁ := decide (idx₁.val % 2 = 1)
  set b₂ := decide (idx₂.val % 2 = 1)
  have hb_eq : b₁ = b₂ := congrArg (Prod.snd ∘ Prod.snd) heq
  have hi_eq : i₁ = i₂ := congrArg (Fin.val ∘ Prod.fst) heq
  have hj_eq : evenPos k m g s p₁ i₁ t₁ b₁ = evenPos k m g s p₂ i₂ t₂ b₂ :=
    congrArg (Prod.fst ∘ Prod.snd) heq
  rw [hi_eq, hb_eq] at hj_eq
  have hp1_lt : p₁ < r := by
    have h1 : idx1_1 < r * (2 * k) * g := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [idx₁.isLt]
    have h2 : idx2_1 < r * (2 * k) := by
      rw [Nat.div_lt_iff_lt_mul hg]; exact h1
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm (2 * k) r])
  have hp2_lt : p₂ < r := by
    have h1 : idx1_2 < r * (2 * k) * g := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [idx₂.isLt]
    have h2 : idx2_2 < r * (2 * k) := by
      rw [Nat.div_lt_iff_lt_mul hg]; exact h1
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm (2 * k) r])
  have ht1_lt : t₁ < g := Nat.mod_lt _ hg
  have ht2_lt : t₂ < g := Nat.mod_lt _ hg
  have hgm : g ∣ m := ⟨r, by rw [← hrg, mul_comm]⟩
  have hs' : s = (u : ZMod m) * (g : ZMod m) := by simpa [Nat.cast_mul] using hs.symm
  have hpt : p₁ = p₂ ∧ t₁ = t₂ := by
    have hp1s : (((p₁ : ℤ) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) = (p₁ : ZMod m) * s := by
      rw [hs']; simp [mul_assoc]
    have hp2s : (((p₂ : ℤ) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) = (p₂ : ZMod m) * s := by
      rw [hs']; simp [mul_assoc]
    by_cases hik : i₂ < k
    · simp only [evenPos, hik, ↓reduceIte] at hj_eq
      have hdiff : ((((p₁ : ℤ) - (p₂ : ℤ)) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) =
          (((t₂ : ℤ) - (t₁ : ℤ) : ℤ) : ZMod m) := by
        have hsum : (p₁ : ZMod m) * s + (t₁ : ZMod m) = (p₂ : ZMod m) * s + (t₂ : ZMod m) := by
          linear_combination hj_eq
        rw [← hp1s, ← hp2s] at hsum
        push_cast at hsum ⊢
        linear_combination hsum
      have ht_eq0 : (t₂ : ℤ) - (t₁ : ℤ) = 0 :=
        zmod_eq_zero_of_abs_lt hgm ((p₁ - p₂) * u) _ (by omega) hdiff
      have ht_eq : t₁ = t₂ := by omega
      have hmul_eq : (p₁ : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
          (p₂ : ZMod m) * ((u : ZMod m) * (g : ZMod m)) := by
        rw [← hs']
        have ht' : (t₁ : ZMod m) = (t₂ : ZMod m) := by rw [ht_eq]
        linear_combination hj_eq - ht'
      exact ⟨eq_of_nat_mul_u_g_eq_zero hg hrg hcop hp1_lt hp2_lt hmul_eq, ht_eq⟩
    · simp only [evenPos, hik, ↓reduceIte] at hj_eq
      have hsub : ((p₁ : ZMod m) * s - (t₁ : ZMod m)) = ((p₂ : ZMod m) * s - (t₂ : ZMod m)) := by
        by_cases hb2 : b₂ = true
        · simp only [hb2, ↓reduceIte] at hj_eq; linear_combination hj_eq
        · have hb2' : b₂ = false := Bool.eq_false_iff.mpr hb2
          simp only [hb2', Bool.false_eq_true, ↓reduceIte] at hj_eq; linear_combination hj_eq
      have hdiff : ((((p₁ : ℤ) - (p₂ : ℤ)) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) =
          (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ZMod m) := by
        have hsum := hsub
        rw [← hp1s, ← hp2s] at hsum
        push_cast at hsum ⊢
        linear_combination hsum
      have ht_eq0 : (t₁ : ℤ) - (t₂ : ℤ) = 0 :=
        zmod_eq_zero_of_abs_lt hgm ((p₁ - p₂) * u) _ (by omega) hdiff
      have ht_eq : t₁ = t₂ := by omega
      have hmul_eq : (p₁ : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
          (p₂ : ZMod m) * ((u : ZMod m) * (g : ZMod m)) := by
        rw [← hs']
        have ht' : (t₁ : ZMod m) = (t₂ : ZMod m) := by rw [ht_eq]
        linear_combination hsub + ht'
      exact ⟨eq_of_nat_mul_u_g_eq_zero hg hrg hcop hp1_lt hp2_lt hmul_eq, ht_eq⟩
  have hmod2 : idx₁.val % 2 = idx₂.val % 2 := by
    rcases Nat.mod_two_eq_zero_or_one idx₁.val with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one idx₂.val with h' | h' <;> simp_all [b₁, b₂]
  have hdiv2 : idx2_1 = idx2_2 := by
    rw [← Nat.div_add_mod idx2_1 (2 * k), ← Nat.div_add_mod idx2_2 (2 * k)]
    change (2 * k) * p₁ + i₁ = (2 * k) * p₂ + i₂
    rw [hpt.1, hi_eq]
  have hdiv1 : idx1_1 = idx1_2 := by
    rw [← Nat.div_add_mod idx1_1 g, ← Nat.div_add_mod idx1_2 g]
    change g * idx2_1 + t₁ = g * idx2_2 + t₂
    rw [hdiv2, hpt.2]
  apply Fin.ext
  rw [← Nat.div_add_mod idx₁.val 2, ← Nat.div_add_mod idx₂.val 2]
  change 2 * idx1_1 + idx₁.val % 2 = 2 * idx1_2 + idx₂.val % 2
  rw [hdiv1, hmod2]
private theorem endF {k m g : ℕ} [NeZero k] [NeZero m] (q : ZMod m)
    {p i t : ℕ} (hik : i < k) (hi1 : i + 1 < 2 * k) (ht : t + 1 = g) :
    (evenEntry k m g (q - (k : ZMod m)) p (i + 1) 0 false hi1).1 =
      brickStep (2 * k) m q (evenEntry k m g (q - (k : ZMod m)) p i t true (by omega)).1
        (evenEntry k m g (q - (k : ZMod m)) p i t true (by omega)).2 := by
  have hntg : ¬ t + 1 < g := by omega
  have hgt : (t : ZMod m) + 1 = (g : ZMod m) := by
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, ht]
  by_cases hi1k : i + 1 < k
  · simp only [evenEntry, evenPos, evenColor, hik, hi1k, hntg, ↓reduceIte, brickStep, hi1,
      ↓reduceDIte, Prod.mk.injEq, true_and, and_true]
    push_cast; linear_combination -hgt
  · have hik_eq : i + 1 = k := by omega
    simp only [evenEntry, evenPos, evenColor, hik, hi1k, hntg, ↓reduceIte, brickStep, hi1,
      ↓reduceDIte, Bool.false_eq_true, Prod.mk.injEq, true_and, and_true]
    have hi_cast : (i : ZMod m) + 1 = (k : ZMod m) := by
      rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, hik_eq]
    have hik_sub : i + 1 - k = 0 := by omega
    rw [hik_sub, Nat.cast_zero, zero_mul, sub_zero]
    linear_combination -hgt - ((g : ZMod m) - 1) * hi_cast
private theorem endB {k m g : ℕ} [NeZero k] [NeZero m] (q : ZMod m)
    {p i t : ℕ} (hik : ¬ i < k) (hi : i < 2 * k) (hi1 : i + 1 < 2 * k) (ht : t + 1 = g) :
    (evenEntry k m g (q - (k : ZMod m)) p (i + 1) 0 false hi1).1 =
      brickStep (2 * k) m q (evenEntry k m g (q - (k : ZMod m)) p i t true hi).1
        (evenEntry k m g (q - (k : ZMod m)) p i t true hi).2 := by
  have hntg : ¬ t + 1 < g := by omega
  have hgt : (t : ZMod m) + 1 = (g : ZMod m) := by
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, ht]
  have hi1_nlt : ¬ i + 1 < k := by omega
  simp only [evenEntry, evenPos, evenColor, hik, hi1_nlt, hntg, ↓reduceIte, brickStep, hi1,
    ↓reduceDIte, Bool.false_eq_true, Prod.mk.injEq, true_and, and_true]
  have hsub : ((i + 1 - k : ℕ) : ZMod m) = ((i - k : ℕ) : ZMod m) + 1 := by
    have : i + 1 - k = (i - k) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  rw [hsub]
  linear_combination hgt
private theorem wrapStep {k m g r : ℕ} [NeZero k] [NeZero m] (q : ZMod m)
    (hrs : (r : ZMod m) * (q - (k : ZMod m)) = 0)
    {p i t : ℕ} (hi : i = 2 * k - 1) (ht : t + 1 = g) (hp : p < r) :
    let p' := if p + 1 < r then p + 1 else 0
    (evenEntry k m g (q - (k : ZMod m)) p' 0 0 false (by have := Nat.pos_of_ne_zero (NeZero.ne k); omega)).1 =
      brickStep (2 * k) m q
        (evenEntry k m g (q - (k : ZMod m)) p i t true (by have := Nat.pos_of_ne_zero (NeZero.ne k); omega)).1
        (evenEntry k m g (q - (k : ZMod m)) p i t true (by have := Nat.pos_of_ne_zero (NeZero.ne k); omega)).2 := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hi_nlt : ¬ i < k := by omega
  have hntg : ¬ t + 1 < g := by omega
  have hni1 : ¬ i + 1 < 2 * k := by omega
  have hgt : (t : ZMod m) + 1 = (g : ZMod m) := by
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, ht]
  have hsub : ((i - k : ℕ) : ZMod m) + 1 = (k : ZMod m) := by
    have : (i - k) + 1 = k := by omega
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, this]
  dsimp only
  split_ifs with hpr
  · simp only [evenEntry, evenPos, evenColor, hk_pos, hi_nlt, hntg, hni1, ↓reduceIte,
      ↓reduceDIte, brickStep, Prod.mk.injEq, true_and, and_true]
    push_cast; linear_combination hgt + (g : ZMod m) * hsub
  · have hp_eq : p + 1 = r := by omega
    have hp1s : ((p : ZMod m) + 1) * (q - (k : ZMod m)) = 0 := by
      have : ((p + 1 : ℕ) : ZMod m) = (r : ZMod m) := by rw [hp_eq]
      rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, this, hrs]
    simp only [evenEntry, evenPos, evenColor, hk_pos, hi_nlt, hntg, hni1, ↓reduceIte,
      ↓reduceDIte, brickStep, Prod.mk.injEq, true_and, and_true]
    push_cast; linear_combination -hp1s + hgt + (g : ZMod m) * hsub
def brickCycleEven (k m : ℕ) [NeZero k] [NeZero m] (q : ZMod m) :
    BrickCycle (2 * k) m q :=
  let s : ZMod m := q - (k : ZMod m)
  let g : ℕ := if s.val = 0 then m else Nat.gcd m s.val
  let r : ℕ := m / g
  let u : ℕ := s.val / g
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hg_pos : 0 < g := by
    dsimp [g]; split_ifs with hs0
    · exact hm_pos
    · exact Nat.gcd_pos_of_pos_left s.val hm_pos
  have hgm : g ∣ m := by
    dsimp [g]; split_ifs
    · exact dvd_refl m
    · exact Nat.gcd_dvd_left m s.val
  have hgs : g ∣ s.val := by
    dsimp [g]; split_ifs with hs0
    · simp [hs0]
    · exact Nat.gcd_dvd_right m s.val
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm_pos hgm) hg_pos
  have hrg : r * g = m := Nat.div_mul_cancel hgm
  have hug : u * g = s.val := Nat.div_mul_cancel hgs
  have hcop : Nat.Coprime r u := by
    dsimp [r, u, g]
    split_ifs with hs0
    · simp [Nat.div_self hm_pos, hs0]
    · have hg0 : 0 < Nat.gcd m s.val := Nat.gcd_pos_of_pos_left s.val hm_pos
      exact Nat.coprime_div_gcd_div_gcd hg0
  have hs_eq : ((u * g : ℕ) : ZMod m) = s := by
    rw [hug, ZMod.natCast_zmod_val]
  let N := r * (2 * k) * (2 * g)
  have hN : N = 2 * (2 * k) * m := by
    dsimp [N]
    calc r * (2 * k) * (2 * g) = 2 * (2 * k) * (r * g) := by ring
      _ = 2 * (2 * k) * m := by rw [hrg]
  let f : Fin N → BrickVertex (2 * k) m × Fin 3 := fun idx =>
    evenEntry k m g s ((idx.val / 2 / g) / (2 * k)) ((idx.val / 2 / g) % (2 * k))
      ((idx.val / 2) % g) (decide (idx.val % 2 = 1)) (Nat.mod_lt _ (by omega))
  { entries := List.ofFn f
    nodup := by
      rw [List.map_ofFn, List.nodup_ofFn]
      exact evenEntry_decode_inj k m g r u hk_pos hg_pos hr_pos hrg hcop s hs_eq
    length_eq := by simp [hN]
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun n hn => ?_
      simp only [List.length_ofFn, List.getElem_ofFn] at hn ⊢
      set n' := (n + 1) % N
      set idx1 := n / 2
      set idx2 := idx1 / g
      set i := idx2 % (2 * k)
      set p := idx2 / (2 * k)
      set t := idx1 % g
      have ht_lt : t < g := Nat.mod_lt _ hg_pos
      have hi_lt : i < 2 * k := Nat.mod_lt _ (by omega)
      have hN_mul : N = (r * (2 * k) * g) * 2 := by dsimp [N]; ring
      have hn_mul : n < (r * (2 * k) * g) * 2 := hN_mul ▸ hn
      have h1_lt : idx1 < r * (2 * k) * g := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hn_mul
      have h2_lt : idx2 < r * (2 * k) := by
        rw [Nat.div_lt_iff_lt_mul hg_pos]; exact h1_lt
      have hp_lt : p < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm (2 * k) r])
      have hdiv_g : idx1 = idx2 * g + t := by
        have := Nat.div_add_mod idx1 g; rw [mul_comm] at this; exact this.symm
      have hdiv_k : idx2 = p * (2 * k) + i := by
        have := Nat.div_add_mod idx2 (2 * k); rw [mul_comm] at this; exact this.symm
      have hn_eq : n = ((p * (2 * k) + i) * g + t) * 2 + n % 2 := by
        rw [← hdiv_k, ← hdiv_g]; have := Nat.div_add_mod n 2; omega
      change (f ⟨n', Nat.mod_lt _ (by positivity)⟩).1 =
        brickStep (2 * k) m q (f ⟨n, hn⟩).1 (f ⟨n, hn⟩).2
      dsimp only [f]
      change (evenEntry k m g s (n' / 2 / g / (2 * k)) (n' / 2 / g % (2 * k)) (n' / 2 % g)
          (decide (n' % 2 = 1)) _).1 =
        brickStep (2 * k) m q (evenEntry k m g s p i t (decide (n % 2 = 1)) hi_lt).1
          (evenEntry k m g s p i t (decide (n % 2 = 1)) hi_lt).2
      rcases Nat.mod_two_eq_zero_or_one n with hb0 | hb1
      · have hn'_eq : n' = ((p * (2 * k) + i) * g + t) * 2 + 1 := by
          have hlt : n + 1 < N := by omega
          rw [show n' = n + 1 from Nat.mod_eq_of_lt hlt]; omega
        obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) p t i 1 n' hg_pos (by omega)
          ht_lt hi_lt (by omega) hn'_eq
        simp only [hb0, hm, decide_true, ht', hi', hp']
        by_cases hik : i < k
        · simp [evenEntry, evenPos, evenColor, hik, brickStep]
        · simp [evenEntry, evenPos, evenColor, hik, brickStep]
      · by_cases htg : t + 1 < g
        · have hn'_eq : n' = ((p * (2 * k) + i) * g + (t + 1)) * 2 + 0 := by
            have hlt_idx : (p * (2 * k) + i) * g + (t + 1) < r * (2 * k) * g := by
              rw [← hdiv_k]
              calc idx2 * g + (t + 1) < idx2 * g + g := by omega
                _ = (idx2 + 1) * g := by ring
                _ ≤ (r * (2 * k)) * g := Nat.mul_le_mul_right g h2_lt
            have hlt : n + 1 < N := by rw [hn_eq, hb1, hN_mul]; omega
            rw [show n' = n + 1 from Nat.mod_eq_of_lt hlt]; omega
          obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) p (t + 1) i 0 n' hg_pos
            (by omega) htg hi_lt (by omega) hn'_eq
          simp only [hb1, decide_true, hm, ht', hi', hp']
          by_cases hik : i < k
          · simp only [evenEntry, evenPos, evenColor, hik, ↓reduceIte, htg, brickStep, decide_false, Bool.false_eq_true, Nat.zero_ne_one]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            push_cast; ring
          · simp only [evenEntry, evenPos, evenColor, hik, ↓reduceIte, htg, brickStep, decide_false, Bool.false_eq_true, Nat.zero_ne_one]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            push_cast; ring
        · have ht_eq : t + 1 = g := by omega
          by_cases hik1 : i + 1 < 2 * k
          · have hn_step : n + 1 = ((p * (2 * k) + (i + 1)) * g + 0) * 2 + 0 := by
              calc n + 1 = ((p * (2 * k) + i) * g + t) * 2 + 1 + 1 := by rw [hn_eq, hb1]
                _ = ((p * (2 * k) + i) * g + (t + 1)) * 2 := by ring
                _ = ((p * (2 * k) + i) * g + g) * 2 := by rw [ht_eq]
                _ = ((p * (2 * k) + (i + 1)) * g + 0) * 2 + 0 := by ring
            have hn'_eq : n' = ((p * (2 * k) + (i + 1)) * g + 0) * 2 + 0 := by
              have hlt : n + 1 < N := by
                have hpi : p * (2 * k) + (i + 1) < r * (2 * k) := by
                  calc p * (2 * k) + (i + 1) < p * (2 * k) + 2 * k := by omega
                    _ = (p + 1) * (2 * k) := by ring
                    _ ≤ r * (2 * k) := Nat.mul_le_mul_right (2 * k) hp_lt
                have hg1 : (p * (2 * k) + (i + 1)) * g < r * (2 * k) * g :=
                  Nat.mul_lt_mul_of_pos_right hpi hg_pos
                rw [hn_step, hN_mul]; omega
              rw [show n' = n + 1 from Nat.mod_eq_of_lt hlt]
              exact hn_step
            obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) p 0 (i + 1) 0 n' hg_pos
              (by omega) hg_pos hik1 (by omega) hn'_eq
            simp only [hb1, decide_true, hm, ht', hi', hp']
            by_cases hik : i < k
            · exact endF q hik hik1 ht_eq
            · exact endB q hik hi_lt hik1 ht_eq
          · have hi_eq : i = 2 * k - 1 := by omega
            have hrs : ((r : ZMod m) * s) = 0 := by
              rw [← hs_eq]
              calc (r : ZMod m) * ((u * g : ℕ) : ZMod m)
                  = ((r * g : ℕ) : ZMod m) * (u : ZMod m) := by push_cast; ring
                _ = 0 := by rw [hrg, ZMod.natCast_self, zero_mul]
            by_cases hpr : p + 1 < r
            · have hn_step : n + 1 = (((p + 1) * (2 * k) + 0) * g + 0) * 2 + 0 := by
                have h2 : p * (2 * k) + (2 * k - 1) + 1 = (p + 1) * (2 * k) := by
                  calc p * (2 * k) + (2 * k - 1) + 1 = p * (2 * k) + 2 * k := by omega
                    _ = (p + 1) * (2 * k) := by ring
                calc n + 1 = ((p * (2 * k) + (2 * k - 1)) * g + (g - 1)) * 2 + 1 + 1 := by
                      rw [hn_eq, hb1, hi_eq, show t = g - 1 by omega]
                  _ = ((p * (2 * k) + (2 * k - 1)) * g + ((g - 1) + 1)) * 2 := by ring
                  _ = ((p * (2 * k) + (2 * k - 1)) * g + g) * 2 := by
                      rw [show (g - 1) + 1 = g by omega]
                  _ = ((p * (2 * k) + (2 * k - 1) + 1) * g) * 2 := by ring
                  _ = (((p + 1) * (2 * k) + 0) * g + 0) * 2 + 0 := by rw [h2]; ring
              have hn'_eq : n' = (((p + 1) * (2 * k) + 0) * g + 0) * 2 + 0 := by
                have hlt : n + 1 < N := by
                  have hmul : (p + 1) * (2 * k) < r * (2 * k) :=
                    Nat.mul_lt_mul_of_pos_right hpr (by omega)
                  have hg1 : (p + 1) * (2 * k) * g < r * (2 * k) * g :=
                    Nat.mul_lt_mul_of_pos_right hmul hg_pos
                  rw [hn_step, hN_mul]
                  simp only [add_zero]
                  exact Nat.mul_lt_mul_of_pos_right hg1 (by omega)
                rw [show n' = n + 1 from Nat.mod_eq_of_lt hlt]
                exact hn_step
              obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) (p + 1) 0 0 0 n' hg_pos
                (by omega) hg_pos (by omega) (by omega) hn'_eq
              simp only [hb1, decide_true, hm, ht', hi', hp']
              simpa [hpr] using wrapStep q hrs hi_eq ht_eq hp_lt
            · have hp_eq : p = r - 1 := by omega
              have hn_eq_N : n + 1 = N := by
                have h2 : p * (2 * k) + (2 * k - 1) + 1 = p * (2 * k) + 2 * k := by omega
                have h3 : p * (2 * k) + 2 * k = r * (2 * k) := by
                  rw [hp_eq]
                  have h4 : (r - 1) * (2 * k) + 2 * k = ((r - 1) + 1) * (2 * k) := by ring
                  rwa [Nat.sub_add_cancel hr_pos] at h4
                calc n + 1 = ((p * (2 * k) + (2 * k - 1)) * g + (g - 1)) * 2 + 1 + 1 := by
                      rw [hn_eq, hb1, hi_eq, show t = g - 1 by omega]
                  _ = ((p * (2 * k) + (2 * k - 1)) * g + ((g - 1) + 1)) * 2 := by ring
                  _ = ((p * (2 * k) + (2 * k - 1)) * g + g) * 2 := by
                      rw [show (g - 1) + 1 = g by omega]
                  _ = ((p * (2 * k) + (2 * k - 1) + 1) * g) * 2 := by ring
                  _ = ((p * (2 * k) + 2 * k) * g) * 2 := by rw [h2]
                  _ = ((r * (2 * k)) * g) * 2 := by rw [h3]
                  _ = N := hN_mul.symm
              have hn'_eq : n' = ((0 * (2 * k) + 0) * g + 0) * 2 + 0 := by simp [n', hn_eq_N]
              obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) 0 0 0 0 n' hg_pos
                (by omega) hg_pos (by omega) (by omega) hn'_eq
              simp only [hb1, decide_true, hm, ht', hi', hp']
              simpa [hpr] using wrapStep q hrs hi_eq ht_eq hp_lt
    hasWrap := by
      set n0 := 2 * k * (2 * g) - 1
      have hpos0 : 0 < 2 * k * (2 * g) := by positivity
      have hn0_lt : n0 < N := by
        have hle : 2 * k * (2 * g) ≤ r * (2 * k) * (2 * g) := by
          rw [mul_assoc r (2 * k) (2 * g)]
          exact Nat.le_mul_of_pos_left _ hr_pos
        dsimp [n0, N]; omega
      have hn0_eq : n0 = ((0 * (2 * k) + (2 * k - 1)) * g + (g - 1)) * 2 + 1 := by
        have hmul : 2 * k * (2 * g) = ((2 * k - 1) * g + (g - 1)) * 2 + 2 := by
          have : 2 * k = (2 * k - 1) + 1 := by omega
          have : g = (g - 1) + 1 := by omega
          nlinarith
        dsimp [n0]
        rw [hmul, show ((2 * k - 1) * g + (g - 1)) * 2 + 2 =
          (((0 * (2 * k) + (2 * k - 1)) * g + (g - 1)) * 2 + 1) + 1 by ring, Nat.add_sub_cancel]
      obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) 0 (g - 1) (2 * k - 1) 1 n0 hg_pos
        (by omega) (by omega) (by omega) (by omega) hn0_eq
      refine ⟨f ⟨n0, hn0_lt⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      have hnot_lt_k : ¬ (2 * k - 1) < k := by omega
      have hnot_lt_g : ¬ (g - 1) + 1 < g := by omega
      dsimp only [f, evenEntry, evenColor, isWrap]
      simp [hm, ht', hi', hnot_lt_k, hnot_lt_g]
    hasColor1 := by
      intro _
      set n1 := k * (2 * g)
      have hn1_lt : n1 < N := by
        have hle1 : k * (2 * g) < 2 * k * (2 * g) := by
          have : 0 < 2 * g := by positivity
          nlinarith [hk_pos]
        have hle2 : 2 * k * (2 * g) ≤ r * (2 * k) * (2 * g) := by
          rw [mul_assoc r (2 * k) (2 * g)]
          exact Nat.le_mul_of_pos_left _ hr_pos
        dsimp [n1, N]; omega
      have hn1_eq : n1 = ((0 * (2 * k) + k) * g + 0) * 2 + 0 := by dsimp [n1]; ring
      obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) 0 0 k 0 n1 hg_pos (by omega)
        hg_pos (by omega) (by omega) hn1_eq
      refine ⟨f ⟨n1, hn1_lt⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      have hnot_lt_k : ¬ k < k := Nat.lt_irrefl k
      have hdec : decide (n1 % 2 = 1) = false := by simp [hm]
      dsimp only [f, evenEntry, evenColor]
      simp only [hi', hdec, hnot_lt_k, ↓reduceIte, Bool.false_eq_true] }
end CaseEven
section CaseStepTwo
noncomputable def arcLen {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S) : ℕ :=
  by
    classical
    exact Nat.find (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simpa using hx⟩ :
      ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S)
theorem arcLen_pos {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S) :
    0 < arcLen S hx := by
  classical
  exact (Nat.find_spec (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simpa using hx⟩ :
    ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S)).1
theorem add_arcLen_mem {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S) :
    x + (arcLen S hx : ZMod m) ∈ S := by
  classical
  exact (Nat.find_spec (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simpa using hx⟩ :
    ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S)).2
theorem not_mem_of_lt_arcLen {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S)
    {t : ℕ} (ht0 : 0 < t) (ht : t < arcLen S hx) : x + (t : ZMod m) ∉ S := by
  classical
  intro hmem
  exact absurd ht (not_lt.mpr (Nat.find_min' (⟨m, Nat.pos_of_ne_zero (NeZero.ne m),
    by simpa using hx⟩ : ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S) ⟨ht0, hmem⟩))
theorem existsUnique_arc {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (hS : S.Nonempty) (y : ZMod m) :
    ∃! p : (Σ x : {x // x ∈ S}, Fin (arcLen S x.2)), (p.1.1 : ZMod m) + (p.2.1 : ZMod m) = y := by
  classical
  obtain ⟨x0, hx0⟩ := hS
  have hex : ∃ t : ℕ, y - (t : ZMod m) ∈ S :=
    ⟨(y - x0).val, by rw [ZMod.natCast_zmod_val]; simpa [sub_sub_cancel] using hx0⟩
  let t := Nat.find hex
  have ht_mem : y - (t : ZMod m) ∈ S := Nat.find_spec hex
  let x := y - (t : ZMod m)
  have ht_lt : t < arcLen S ht_mem := by
    by_contra hge
    have hle : arcLen S ht_mem ≤ t := not_lt.mp hge
    have hpos : 0 < arcLen S ht_mem := arcLen_pos S ht_mem
    have hlt : t - arcLen S ht_mem < t := Nat.sub_lt_of_pos_le hpos hle
    have hmem : y - ((t - arcLen S ht_mem : ℕ) : ZMod m) ∈ S := by
      have hc : ((t - arcLen S ht_mem : ℕ) : ZMod m) = (t : ZMod m) - (arcLen S ht_mem : ZMod m) := by
        rw [Nat.cast_sub hle]
      rw [hc]
      convert add_arcLen_mem S ht_mem using 1
      ring
    exact Nat.find_min hex hlt hmem
  refine ⟨⟨⟨x, ht_mem⟩, ⟨t, ht_lt⟩⟩, by dsimp [x]; ring, ?_⟩
  rintro ⟨⟨x₁, hx₁⟩, ⟨t₁, ht₁⟩⟩ hEq
  have hcheck : ∀ (a b : ZMod m) (ha : a ∈ S) (hb : b ∈ S) (u v : ℕ)
      (hu : u < arcLen S ha) (hv : v < arcLen S hb),
      u ≤ v → a + (u : ZMod m) = b + (v : ZMod m) → a = b ∧ u = v := by
    intro a b ha hb u v _ hv huv hsum
    by_cases heqv : u = v
    · subst heqv
      exact ⟨add_right_cancel hsum, rfl⟩
    · have hpos : 0 < v - u := by omega
      have hlt : v - u < arcLen S hb := by omega
      have ha_eq : b + ((v - u : ℕ) : ZMod m) = a := by
        rw [Nat.cast_sub huv]
        linear_combination -hsum
      exact absurd (ha_eq ▸ ha) (not_mem_of_lt_arcLen S hb hpos hlt)
  have hsum : x₁ + (t₁ : ZMod m) = x + (t : ZMod m) := by
    dsimp [x]; linear_combination hEq
  rcases le_total t₁ t with h12 | h21
  · obtain ⟨hx, ht⟩ := hcheck x₁ x hx₁ ht_mem t₁ t ht₁ ht_lt h12 hsum
    subst hx ht; rfl
  · obtain ⟨hx, ht⟩ := hcheck x x₁ ht_mem hx₁ t t₁ ht_lt ht₁ h21 hsum.symm
    subst hx ht; rfl
noncomputable def arcEquiv {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (hS : S.Nonempty) :
    (Σ x : {x // x ∈ S}, Fin (arcLen S x.2)) ≃ ZMod m :=
  Equiv.ofBijective (fun p => p.1.1 + (p.2.1 : ZMod m))
    ((Function.bijective_iff_existsUnique _).mpr (existsUnique_arc S hS))
theorem sum_arcLen {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (hS : S.Nonempty) :
    ∑ x : {x // x ∈ S}, arcLen S x.2 = m := by
  have h := Fintype.card_congr (arcEquiv S hS)
  simpa [Fintype.card_sigma, ZMod.card] using h
def embedVertex {d₀ m : ℕ} (v : BrickVertex d₀ m) : BrickVertex (d₀ + 2) m :=
  (⟨v.1.val, by omega⟩, v.2.1, v.2.2)
def fwdWrap (d₀ m : ℕ) [NeZero d₀] [NeZero m] (x : ZMod m) : BrickVertex d₀ m × Fin 3 :=
  ((⟨d₀ - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d₀)) zero_lt_one⟩, x, true), 2)
def revWrap (d₀ m : ℕ) [NeZero d₀] [NeZero m] (q x : ZMod m) : BrickVertex d₀ m × Fin 3 :=
  ((⟨0, Nat.pos_of_ne_zero (NeZero.ne d₀)⟩, x + (q - 1), false), 2)
theorem isWrap_iff_fwd_or_rev {d₀ m : ℕ} [NeZero d₀] [NeZero m] (q : ZMod m)
    (e : BrickVertex d₀ m × Fin 3) :
    isWrap d₀ e ↔ ∃ x, e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x := by
  rcases e with ⟨⟨k, j, b⟩, c⟩
  constructor
  · rintro ⟨hc, ⟨hk, hb⟩ | ⟨hk, hb⟩⟩
    · refine ⟨j, Or.inl ?_⟩
      subst hc hb
      refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
      simpa [fwdWrap] using hk
    · refine ⟨j - (q - 1), Or.inr ?_⟩
      subst hc hb
      refine Prod.ext (Prod.ext (Fin.ext ?_) (by simp [revWrap])) rfl
      simpa [revWrap] using hk
  · rintro ⟨x, h | h⟩ <;> rw [h]
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
theorem embed_brickStep_of_not_isWrap {d₀ m : ℕ} [NeZero d₀] [NeZero m] (q : ZMod m)
    {v : BrickVertex d₀ m} {c : Fin 3} (hnw : ¬ isWrap d₀ (v, c)) :
    embedVertex (brickStep d₀ m (q - 1) v c) = brickStep (d₀ + 2) m q (embedVertex v) c := by
  rcases v with ⟨k, j, b⟩
  fin_cases c
  · cases b <;> rfl
  · cases b <;> rfl
  · dsimp only [isWrap] at hnw
    have hk_lt := k.isLt
    cases b
    · have hk : 0 < k.val := by
        by_contra h0
        exact hnw ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩
      simp [brickStep, embedVertex, hk]
    · have hk : k.val + 1 < d₀ := by
        by_contra h0
        exact hnw ⟨rfl, Or.inl ⟨by omega, rfl⟩⟩
      have hk' : k.val + 1 < d₀ + 2 := by omega
      simp [brickStep, embedVertex, hk, hk']
def fRingSeg (d₀ m : ℕ) (x : ZMod m) (L : ℕ) : List (BrickVertex (d₀ + 2) m × Fin 3) :=
  List.ofFn fun idx : Fin (2 * L) =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    let c : Fin 3 := if b then (if t + 1 < L then 1 else 2) else 0
    ((⟨d₀, by omega⟩, x + (t : ZMod m), b), c)
def bRingSeg (d₀ m : ℕ) (x : ZMod m) (L : ℕ) : List (BrickVertex (d₀ + 2) m × Fin 3) :=
  List.ofFn fun idx : Fin (2 * L) =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    let jBase := x + ((L - 1 - t : ℕ) : ZMod m)
    let j := if b then jBase - 1 else jBase
    let c : Fin 3 := if b then (if t + 1 < L then 0 else 2) else 1
    ((⟨d₀ + 1, by omega⟩, j, b), c)
def fwdSeg (d₀ m : ℕ) (x : ZMod m) (L : ℕ) : List (BrickVertex (d₀ + 2) m × Fin 3) :=
  [((⟨d₀ - 1, by omega⟩, x, true), 2)] ++ fRingSeg d₀ m x L ++ bRingSeg d₀ m x L
theorem fwdSeg_length (d₀ m : ℕ) (x : ZMod m) (L : ℕ) :
    (fwdSeg d₀ m x L).length = 1 + 4 * L := by
  simp [fwdSeg, fRingSeg, bRingSeg]; ring
theorem fwdSeg_ne_nil (d₀ m : ℕ) (x : ZMod m) (L : ℕ) : fwdSeg d₀ m x L ≠ [] := by
  simp [fwdSeg]
theorem fwdSeg_head (d₀ m : ℕ) (x : ZMod m) (L : ℕ) :
    ((fwdSeg d₀ m x L).head (fwdSeg_ne_nil d₀ m x L)).1 = (⟨d₀ - 1, by omega⟩, x, true) := by
  simp [fwdSeg]
theorem isBrickSeg_fRingSeg {d₀ m : ℕ} [NeZero m] (q x : ZMod m) {L : ℕ} :
    IsBrickSeg (d := d₀ + 2) q (fRingSeg d₀ m x L) := by
  refine isBrickSeg_of_forall_getElem fun i hi => ?_
  simp only [fRingSeg, List.length_ofFn] at hi
  simp only [fRingSeg, List.getElem_ofFn]
  set t := i / 2
  rcases Nat.mod_two_eq_zero_or_one i with hb0 | hb1
  · have hdiv : (i + 1) / 2 = t := by omega
    have hmod : (i + 1) % 2 = 1 := by omega
    simp [hb0, hdiv, hmod, brickStep]
  · have hdiv : (i + 1) / 2 = t + 1 := by omega
    have hmod : (i + 1) % 2 = 0 := by omega
    have htL : t + 1 < L := by omega
    simp [hb1, hdiv, hmod, htL, brickStep, Nat.cast_add, add_assoc]
theorem isBrickSeg_bRingSeg {d₀ m : ℕ} [NeZero m] (q x : ZMod m) {L : ℕ} :
    IsBrickSeg (d := d₀ + 2) q (bRingSeg d₀ m x L) := by
  refine isBrickSeg_of_forall_getElem fun i hi => ?_
  simp only [bRingSeg, List.length_ofFn] at hi
  simp only [bRingSeg, List.getElem_ofFn]
  set t := i / 2
  rcases Nat.mod_two_eq_zero_or_one i with hb0 | hb1
  · have hdiv : (i + 1) / 2 = t := by omega
    have hmod : (i + 1) % 2 = 1 := by omega
    simp [hb0, hdiv, hmod, brickStep]
  · have hdiv : (i + 1) / 2 = t + 1 := by omega
    have hmod : (i + 1) % 2 = 0 := by omega
    have htL : t + 1 < L := by omega
    have hsub : (L - 1 - (t + 1) : ℕ) + 1 = L - 1 - t := by omega
    have hdec0 : decide (0 = 1) = false := rfl
    simp only [hb1, hdiv, hmod, htL, ↓reduceIte, decide_true, hdec0, Bool.false_eq_true,
      brickStep, Bool.not_true]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hcast : ((L - 1 - (t + 1) : ℕ) : ZMod m) = ((L - 1 - t : ℕ) : ZMod m) - 1 := by
      rw [← hsub, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast]; ring
theorem isBrickSeg_fwdSeg {d₀ m : ℕ} [NeZero d₀] [NeZero m] (q x : ZMod m) {L : ℕ}
    (hL : 0 < L) : IsBrickSeg (d := d₀ + 2) q (fwdSeg d₀ m x L) := by
  have hd₀ : 0 < d₀ := Nat.pos_of_ne_zero (NeZero.ne d₀)
  have hf_ne : fRingSeg d₀ m x L ≠ [] := by simp [fRingSeg, List.ofFn_eq_nil_iff]; omega
  have hb_ne : bRingSeg d₀ m x L ≠ [] := by simp [bRingSeg, List.ofFn_eq_nil_iff]; omega
  have h12 : IsBrickSeg (d := d₀ + 2) q
      ([((⟨d₀ - 1, by omega⟩, x, true), 2)] ++ fRingSeg d₀ m x L) := by
    refine (List.isChain_singleton _).append (isBrickSeg_fRingSeg q x) ?_
    intro u hu v hv
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hu
    rw [List.head?_eq_some_head hf_ne, Option.mem_some_iff] at hv
    have hhd : (fRingSeg d₀ m x L).head hf_ne = ((⟨d₀, by omega⟩, x, false), 0) := by
      simp [fRingSeg, List.head_ofFn]
    rw [← hu, ← hv, hhd]
    have hdk : (d₀ - 1) + 1 < d₀ + 2 := by omega
    simp [brickStep, Nat.sub_add_cancel hd₀]
  refine h12.append (isBrickSeg_bRingSeg q x) ?_
  intro u hu v hv
  have hne12 : ([(((⟨d₀ - 1, by omega⟩ : Fin (d₀ + 2)), x, true), 2)] ++ fRingSeg d₀ m x L) ≠ [] := by simp
  rw [List.getLast?_eq_some_getLast hne12, Option.mem_some_iff] at hu
  rw [List.head?_eq_some_head hb_ne, Option.mem_some_iff] at hv
  have hgl : ([(((⟨d₀ - 1, by omega⟩ : Fin (d₀ + 2)), x, true), 2)] ++ fRingSeg d₀ m x L).getLast hne12 =
      (fRingSeg d₀ m x L).getLast hf_ne := List.getLast_append_of_ne_nil _ hf_ne
  have hfl : (fRingSeg d₀ m x L).getLast hf_ne =
      ((⟨d₀, by omega⟩, x + ((L - 1 : ℕ) : ZMod m), true), 2) := by
    rw [List.getLast_eq_getElem]
    simp only [fRingSeg, List.length_ofFn, List.getElem_ofFn]
    have h1 : (2 * L - 1) / 2 = L - 1 := by omega
    have h2 : (2 * L - 1) % 2 = 1 := by omega
    have h3 : ¬ (L - 1) + 1 < L := by omega
    simp [h1, h2, h3]
  have hbh : (bRingSeg d₀ m x L).head hb_ne =
      ((⟨d₀ + 1, by omega⟩, x + ((L - 1 : ℕ) : ZMod m), false), 1) := by
    simp [bRingSeg, List.head_ofFn]
  rw [← hu, ← hv, hgl, hfl, hbh]
  simp [brickStep]
theorem fwdSeg_getLast_step {d₀ m : ℕ} [NeZero m] (q x : ZMod m) {L : ℕ} (hL : 0 < L) :
    (⟨0, by omega⟩, x + (q - 1), false) =
      brickStep (d₀ + 2) m q
        ((fwdSeg d₀ m x L).getLast (fwdSeg_ne_nil d₀ m x L)).1
        ((fwdSeg d₀ m x L).getLast (fwdSeg_ne_nil d₀ m x L)).2 := by
  have hb_ne : bRingSeg d₀ m x L ≠ [] := by simp [bRingSeg, List.ofFn_eq_nil_iff]; omega
  have hgl : (fwdSeg d₀ m x L).getLast (fwdSeg_ne_nil d₀ m x L) =
      (bRingSeg d₀ m x L).getLast hb_ne := by
    change (([(((⟨d₀ - 1, by omega⟩ : Fin (d₀ + 2)), x, true), 2)] ++ fRingSeg d₀ m x L) ++
      bRingSeg d₀ m x L).getLast (fwdSeg_ne_nil d₀ m x L) = _
    exact List.getLast_append_of_ne_nil _ hb_ne
  have hbl : (bRingSeg d₀ m x L).getLast hb_ne = ((⟨d₀ + 1, by omega⟩, x - 1, true), 2) := by
    rw [List.getLast_eq_getElem]
    simp only [bRingSeg, List.length_ofFn, List.getElem_ofFn]
    have h1 : (2 * L - 1) / 2 = L - 1 := by omega
    have h2 : (2 * L - 1) % 2 = 1 := by omega
    have h3 : ¬ (L - 1) + 1 < L := by omega
    simp [h1, h2, h3]
  rw [hgl, hbl]
  simp only [brickStep, show ¬ (d₀ + 1) + 1 < d₀ + 2 by omega, ↓reduceDIte]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ring
theorem mem_fwdSeg_d0 {d₀ m : ℕ} [NeZero m] (x : ZMod m) {L : ℕ} (t : Fin L) (b : Bool) :
    (⟨d₀, by omega⟩, x + (t.val : ZMod m), b) ∈ (fwdSeg d₀ m x L).map Prod.fst := by
  rw [List.mem_map]
  refine ⟨((⟨d₀, by omega⟩, x + (t.val : ZMod m), b),
    if b then (if t.val + 1 < L then 1 else 2) else 0), ?_, rfl⟩
  simp only [fwdSeg, List.mem_append, fRingSeg, List.mem_ofFn]
  left; right
  let idx := 2 * t.val + if b then 1 else 0
  have hidx : idx < 2 * L := by
    dsimp [idx]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨⟨idx, hidx⟩, ?_⟩
  cases b
  · have hdiv : idx / 2 = t.val := by dsimp [idx]; omega
    have hmod : idx % 2 = 0 := by dsimp [idx]; omega
    simp [hdiv, hmod]
  · have hdiv : idx / 2 = t.val := by dsimp [idx]; omega
    have hmod : idx % 2 = 1 := by dsimp [idx]; omega
    simp [hdiv, hmod]
theorem mem_fwdSeg_d0_succ_false {d₀ m : ℕ} [NeZero m] (x : ZMod m) {L : ℕ} (t : Fin L) :
    (⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m), false) ∈ (fwdSeg d₀ m x L).map Prod.fst := by
  rw [List.mem_map]
  refine ⟨((⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m), false), 1), ?_, rfl⟩
  simp only [fwdSeg, List.mem_append, bRingSeg, List.mem_ofFn]
  right
  let s := L - 1 - t.val
  let idx := 2 * s
  have hs_lt : s < L := by omega
  have hidx : idx < 2 * L := by omega
  refine ⟨⟨idx, hidx⟩, ?_⟩
  have hdiv : idx / 2 = s := by dsimp [idx]; omega
  have hmod : idx % 2 = 0 := by dsimp [idx]; omega
  have hss : L - 1 - s = t.val := by omega
  simp [hdiv, hmod, hss]
theorem mem_fwdSeg_d0_succ_true {d₀ m : ℕ} [NeZero m] (x : ZMod m) {L : ℕ} (t : Fin L) :
    (⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m) - 1, true) ∈ (fwdSeg d₀ m x L).map Prod.fst := by
  rw [List.mem_map]
  let s := L - 1 - t.val
  refine ⟨((⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m) - 1, true),
    if s + 1 < L then 0 else 2), ?_, rfl⟩
  simp only [fwdSeg, List.mem_append, bRingSeg, List.mem_ofFn]
  right
  let idx := 2 * s + 1
  have hs_lt : s < L := by omega
  have hidx : idx < 2 * L := by omega
  refine ⟨⟨idx, hidx⟩, ?_⟩
  have hdiv : idx / 2 = s := by dsimp [idx]; omega
  have hmod : idx % 2 = 1 := by dsimp [idx]; omega
  have hss : L - 1 - s = t.val := by omega
  simp [hdiv, hmod, hss]
theorem mem_fwdSeg_color1 {d₀ m : ℕ} (x : ZMod m) {L : ℕ} (hL : 0 < L) :
    ∃ e ∈ fwdSeg d₀ m x L, e.2 = 1 := by
  refine ⟨((⟨d₀ + 1, by omega⟩, x + ((L - 1 : ℕ) : ZMod m), false), 1), ?_, rfl⟩
  simp only [fwdSeg, List.mem_append, bRingSeg, List.mem_ofFn]
  right
  refine ⟨⟨0, by omega⟩, ?_⟩
  simp
theorem mem_fwdSeg_wrap {d₀ m : ℕ} [NeZero m] (x : ZMod m) {L : ℕ} (hL : 0 < L) :
    ∃ e ∈ fwdSeg d₀ m x L, isWrap (d₀ + 2) e := by
  refine ⟨((⟨d₀ + 1, by omega⟩, x - 1, true), 2), ?_, rfl, Or.inl ⟨by simp, rfl⟩⟩
  simp only [fwdSeg, List.mem_append, bRingSeg, List.mem_ofFn]
  right
  refine ⟨⟨2 * L - 1, by omega⟩, ?_⟩
  have h1 : (2 * L - 1) / 2 = L - 1 := by omega
  have h2 : (2 * L - 1) % 2 = 1 := by omega
  have h3 : ¬ (L - 1) + 1 < L := by omega
  simp [h1, h2, h3]
noncomputable def brickCycleStepTwo (d₀ m : ℕ) [NeZero d₀] [NeZero m]
    (hm : 2 ≤ m) (q : ZMod m) (C : BrickCycle d₀ m (q - 1)) :
    BrickCycle (d₀ + 2) m q := by
  classical
  have hd₀ : 0 < d₀ := Nat.pos_of_ne_zero (NeZero.ne d₀)
  let S : Finset (ZMod m) := Finset.univ.filter fun x =>
    fwdWrap d₀ m x ∈ C.entries ∨ revWrap d₀ m q x ∈ C.entries
  have hS : S.Nonempty := by
    obtain ⟨e, he, hw⟩ := C.hasWrap
    obtain ⟨x, rfl | rfl⟩ := (isWrap_iff_fwd_or_rev q e).mp hw
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl he⟩⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he⟩⟩
  have no_double : ∀ x : ZMod m, ¬ (fwdWrap d₀ m x ∈ C.entries ∧ revWrap d₀ m q x ∈ C.entries) := by
    intro x ⟨hf, hr⟩
    rw [List.mem_iff_getElem] at hf hr
    obtain ⟨i₁, hi₁, hfi⟩ := hf
    obtain ⟨i₂, hi₂, hri⟩ := hr
    have hL4 : 4 ≤ C.entries.length := by
      rw [C.length_eq]; nlinarith [hd₀, hm]
    have hnext₁ : (C.entries[(i₁ + 1) % C.entries.length]'(Nat.mod_lt _ (by omega))).1 =
        brickStep d₀ m (q - 1) (fwdWrap d₀ m x).1 2 := by
      have hc := C.chain _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨i₁, hi₁, rfl⟩)
      simp only [hfi] at hc
      exact hc
    have hrev_step : brickStep d₀ m (q - 1) (fwdWrap d₀ m x).1 2 = (revWrap d₀ m q x).1 := by
      simp only [fwdWrap, revWrap, brickStep]
      have hnl : ¬ (d₀ - 1) + 1 < d₀ := by omega
      simp [hnl]
    have hstep₁ : (C.entries[(i₁ + 1) % C.entries.length]'(Nat.mod_lt _ (by omega))).1 =
        (C.entries[i₂]'hi₂).1 := by
      rw [hnext₁, hrev_step, hri]
    have hnd := (List.nodup_iff_injective_getElem.mp C.nodup)
    have hnd_idx : ∀ a b (ha : a < C.entries.length) (hb : b < C.entries.length),
        (C.entries[a]'ha).1 = (C.entries[b]'hb).1 → a = b := by
      intro a b ha hb hab
      have hlen_map : (C.entries.map Prod.fst).length = C.entries.length := List.length_map _
      have := hnd (a₁ := ⟨a, hlen_map ▸ ha⟩) (a₂ := ⟨b, hlen_map ▸ hb⟩)
        (by simpa [List.getElem_map] using hab)
      exact congrArg Fin.val this
    have hij₁ : (i₁ + 1) % C.entries.length = i₂ :=
      hnd_idx _ _ (Nat.mod_lt _ (by omega)) hi₂ hstep₁
    have hnext₂ : (C.entries[(i₂ + 1) % C.entries.length]'(Nat.mod_lt _ (by omega))).1 =
        brickStep d₀ m (q - 1) (revWrap d₀ m q x).1 2 := by
      have hc := C.chain _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨i₂, hi₂, rfl⟩)
      simp only [hri] at hc
      exact hc
    have hfwd_step : brickStep d₀ m (q - 1) (revWrap d₀ m q x).1 2 = (fwdWrap d₀ m x).1 := by
      simp [fwdWrap, revWrap, brickStep]
    have hstep₂ : (C.entries[(i₂ + 1) % C.entries.length]'(Nat.mod_lt _ (by omega))).1 =
        (C.entries[i₁]'hi₁).1 := by
      rw [hnext₂, hfwd_step, hfi]
    have hij₂ : (i₂ + 1) % C.entries.length = i₁ :=
      hnd_idx _ _ (Nat.mod_lt _ (by omega)) hi₁ hstep₂
    have h2 : (i₁ + 2) % C.entries.length = i₁ := by
      calc (i₁ + 2) % C.entries.length
          = ((i₁ + 1) + 1) % C.entries.length := by ring_nf
        _ = ((i₁ + 1) % C.entries.length + 1 % C.entries.length) % C.entries.length :=
            Nat.add_mod _ _ _
        _ = (i₂ + 1) % C.entries.length := by
            rw [hij₁, Nat.mod_eq_of_lt (by omega : 1 < C.entries.length)]
        _ = i₁ := hij₂
    by_cases hlt : i₁ + 2 < C.entries.length
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have hsub : i₁ + 2 - C.entries.length < C.entries.length := by omega
      have hmod : (i₁ + 2) % C.entries.length = i₁ + 2 - C.entries.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      rw [hmod] at h2; omega
  let expand : BrickVertex d₀ m × Fin 3 → List (BrickVertex (d₀ + 2) m × Fin 3) := fun e =>
    if hf : e.1.1.val = d₀ - 1 ∧ e.1.2.2 = true ∧ e.2 = 2 then
      let x := e.1.2.1
      if hx : x ∈ S then fwdSeg d₀ m x (arcLen S hx)
      else [(embedVertex e.1, e.2)]
    else if hr : e.1.1.val = 0 ∧ e.1.2.2 = false ∧ e.2 = 2 then
      let x := e.1.2.1 - (q - 1)
      if hx : x ∈ S then revSeg q (fwdSeg d₀ m x (arcLen S hx)) (embedVertex e.1)
      else [(embedVertex e.1, e.2)]
    else [(embedVertex e.1, e.2)]
  have hexpand_fwd : ∀ {x : ZMod m} (hx : x ∈ S),
      expand (fwdWrap d₀ m x) = fwdSeg d₀ m x (arcLen S hx) := by
    intro x hx
    dsimp only [expand, fwdWrap]
    split_ifs <;> simp_all
  have hexpand_rev : ∀ {x : ZMod m} (hx : x ∈ S),
      expand (revWrap d₀ m q x) =
        revSeg q (fwdSeg d₀ m x (arcLen S hx)) (⟨0, by omega⟩, x + (q - 1), false) := by
    intro x hx
    simp [expand, revWrap, hx, embedVertex]
  have hexpand_not_wrap : ∀ {e}, ¬ isWrap d₀ e → expand e = [(embedVertex e.1, e.2)] := by
    intro e hw
    have hf : ¬ (e.1.1.val = d₀ - 1 ∧ e.1.2.2 = true ∧ e.2 = 2) := fun h =>
      hw ⟨h.2.2, Or.inl ⟨h.1, h.2.1⟩⟩
    have hr : ¬ (e.1.1.val = 0 ∧ e.1.2.2 = false ∧ e.2 = 2) := fun h =>
      hw ⟨h.2.2, Or.inr ⟨h.1, h.2.1⟩⟩
    dsimp only [expand]
    simp only [hf, hr, ↓reduceDIte]
  have hexpand_ne : ∀ e ∈ C.entries, expand e ≠ [] := by
    intro e _
    dsimp only [expand]
    split_ifs <;> simp [fwdSeg_ne_nil, revSeg_ne_nil]
  have hexpand_head : ∀ e ∈ C.entries, ∀ he : expand e ≠ [],
      ((expand e).head he).1 = embedVertex e.1 := by
    intro e _ he
    dsimp only [expand] at he ⊢
    split_ifs with hf hx hr hx'
    · rw [fwdSeg_head]; ext <;> simp [embedVertex, hf.1, hf.2.1]
    · simp
    · rw [revSeg_head _ _ (fwdSeg_ne_nil _ _ _ _)]
    · simp
    · simp
  have hexpand_seg : ∀ e ∈ C.entries, IsBrickSeg q (expand e) := by
    intro e _
    dsimp only [expand]
    split_ifs with hf hx hr hx'
    · exact isBrickSeg_fwdSeg q e.1.2.1 (arcLen_pos S hx)
    · simp [IsBrickSeg]
    · refine isBrickSeg_revSeg q _ _ (isBrickSeg_fwdSeg q _ (arcLen_pos S hx')) (fun _ => ?_)
      have hgl := fwdSeg_getLast_step (d₀ := d₀) q (e.1.2.1 - (q - 1)) (arcLen_pos S hx')
      simpa [embedVertex, hr.1, hr.2.1, Fin.ext_iff] using hgl
    · simp [IsBrickSeg]
    · simp [IsBrickSeg]
  have hchain : IsCyclicBrickChain (d₀ + 2) m q (C.entries.flatMap expand) := by
    refine isCyclicBrickChain_flatMap C.entries (fun e => embedVertex e.1) expand
      hexpand_ne hexpand_seg hexpand_head ?_
    intro p hp ha
    have hp_step := C.chain p hp
    rw [hp_step]
    rcases p with ⟨e₁, e₂⟩
    dsimp only at ha ⊢
    have he₁_mem : e₁ ∈ C.entries := by
      obtain ⟨i, hi, hi_eq⟩ := mem_zip_rotate_iff_exists_getElem.mp hp
      have : e₁ = C.entries[i] := congrArg Prod.fst hi_eq
      rw [this]
      exact List.getElem_mem hi
    by_cases hw : isWrap d₀ e₁
    · obtain ⟨x, rfl | rfl⟩ := (isWrap_iff_fwd_or_rev q e₁).mp hw
      · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl he₁_mem⟩
        have heq : expand (fwdWrap d₀ m x) = fwdSeg d₀ m x (arcLen S hx) := hexpand_fwd hx
        have hgl : ((expand (fwdWrap d₀ m x)).getLast ha) =
            ((fwdSeg d₀ m x (arcLen S hx)).getLast (fwdSeg_ne_nil d₀ m x _)) :=
          List.getLast_congr _ _ heq
        rw [hgl, ← fwdSeg_getLast_step (d₀ := d₀) q x (arcLen_pos S hx)]
        simp only [fwdWrap, brickStep, embedVertex]
        have hnl : ¬ (d₀ - 1) + 1 < d₀ := by omega
        simp [hnl]
      · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he₁_mem⟩
        have heq : expand (revWrap d₀ m q x) =
            revSeg q (fwdSeg d₀ m x (arcLen S hx)) (⟨0, by omega⟩, x + (q - 1), false) :=
          hexpand_rev hx
        have hne_r := revSeg_ne_nil q (fwdSeg_ne_nil d₀ m x (arcLen S hx))
          (⟨0, by omega⟩, x + (q - 1), false)
        have hgl_eq : (expand (revWrap d₀ m q x)).getLast ha =
            (revSeg q (fwdSeg d₀ m x (arcLen S hx))
              (⟨0, by omega⟩, x + (q - 1), false)).getLast hne_r :=
          List.getLast_congr _ _ heq
        have hstep := revSeg_getLast_step q (fwdSeg d₀ m x (arcLen S hx))
          (fwdSeg_ne_nil d₀ m x _) (⟨0, by omega⟩, x + (q - 1), false)
          (isBrickSeg_fwdSeg q x (arcLen_pos S hx))
          (fwdSeg_getLast_step (d₀ := d₀) q x (arcLen_pos S hx))
        rw [hgl_eq, ← hstep, fwdSeg_head]
        simp [revWrap, brickStep, embedVertex]
    · have hexp_e := hexpand_not_wrap hw
      have hgl : (expand e₁).getLast ha = (embedVertex e₁.1, e₁.2) := by
        have : (expand e₁).getLast ha = [(embedVertex e₁.1, e₁.2)].getLast (by simp) :=
          List.getLast_congr _ _ hexp_e
        simpa using this
      rw [hgl]
      exact embed_brickStep_of_not_isWrap q hw
  let arcLen' : ZMod m → ℕ := fun x => if hx : x ∈ S then arcLen S hx else 0
  have hex_len : ∀ e ∈ C.entries, (expand e).length =
      1 + ∑ x ∈ S, if (e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x) then 4 * arcLen' x else 0 := by
    intro e he
    by_cases hw : isWrap d₀ e
    · obtain ⟨x, rfl | rfl⟩ := (isWrap_iff_fwd_or_rev q e).mp hw
      · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl he⟩
        rw [hexpand_fwd hx, fwdSeg_length]
        have huniq : ∀ y ∈ S, (fwdWrap d₀ m x = fwdWrap d₀ m y ∨ fwdWrap d₀ m x = revWrap d₀ m q y) ↔
            y = x := by
          intro y _
          constructor
          · rintro (h | h)
            · exact (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.fst) h).symm
            · exact absurd (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.fst) h) (by simp [fwdWrap, revWrap])
          · rintro rfl; exact Or.inl rfl
        have hsum : (∑ y ∈ S, if fwdWrap d₀ m x = fwdWrap d₀ m y ∨
            fwdWrap d₀ m x = revWrap d₀ m q y then 4 * arcLen' y else 0) =
            ∑ y ∈ S, if y = x then 4 * arcLen' y else 0 :=
          Finset.sum_congr rfl fun y hy => by simp [huniq y hy]
        rw [hsum, Finset.sum_ite_eq']
        simp [hx, arcLen']
      · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he⟩
        rw [hexpand_rev hx, revSeg_length, fwdSeg_length]
        have huniq : ∀ y ∈ S, (revWrap d₀ m q x = fwdWrap d₀ m y ∨
            revWrap d₀ m q x = revWrap d₀ m q y) ↔ y = x := by
          intro y _
          constructor
          · rintro (h | h)
            · exact absurd (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.fst) h) (by simp [fwdWrap, revWrap])
            · have := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.fst) h
              simp [revWrap] at this
              exact this.symm
          · rintro rfl; exact Or.inr rfl
        have hsum : (∑ y ∈ S, if revWrap d₀ m q x = fwdWrap d₀ m y ∨
            revWrap d₀ m q x = revWrap d₀ m q y then 4 * arcLen' y else 0) =
            ∑ y ∈ S, if y = x then 4 * arcLen' y else 0 :=
          Finset.sum_congr rfl fun y hy => by simp [huniq y hy]
        rw [hsum, Finset.sum_ite_eq']
        simp [hx, arcLen']
    · rw [hexpand_not_wrap hw, List.length_singleton]
      have hzero : ∀ y ∈ S, ¬ (e = fwdWrap d₀ m y ∨ e = revWrap d₀ m q y) := by
        intro y _ h; exact hw ((isWrap_iff_fwd_or_rev q e).mpr ⟨y, h⟩)
      have hcongr : ∑ y ∈ S, (if e = fwdWrap d₀ m y ∨ e = revWrap d₀ m q y then 4 * arcLen' y else 0) =
          ∑ _y ∈ S, 0 :=
        Finset.sum_congr rfl fun y hy => by simp [hzero y hy]
      simp [hcongr]
  have hlen : (C.entries.flatMap expand).length = 2 * (d₀ + 2) * m := by
    rw [List.length_flatMap]
    have hmap_sum : (C.entries.map (fun e => (expand e).length)).sum =
        (C.entries.map fun e => 1 + ∑ x ∈ S,
          if e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x then 4 * arcLen' x else 0).sum := by
      congr 1; exact List.map_congr_left hex_len
    rw [hmap_sum]
    have hnd_e : C.entries.Nodup := C.nodup.of_map
    rw [← List.sum_toFinset _ hnd_e, Finset.sum_add_distrib]
    have hcard_e : ∑ _e ∈ C.entries.toFinset, 1 = 2 * d₀ * m := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hnd_e, C.length_eq]
    rw [hcard_e, Finset.sum_comm]
    have hS_term : (∑ x ∈ S, ∑ e ∈ C.entries.toFinset,
        if e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x then 4 * arcLen' x else 0) =
        ∑ x ∈ S, 4 * arcLen' x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hmem_one : (fwdWrap d₀ m x ∈ C.entries.toFinset ∧ revWrap d₀ m q x ∉ C.entries.toFinset) ∨
          (revWrap d₀ m q x ∈ C.entries.toFinset ∧ fwdWrap d₀ m x ∉ C.entries.toFinset) := by
        simp only [List.mem_toFinset]
        have hndb := no_double x
        rcases (Finset.mem_filter.mp hx).2 with hf | hr
        · exact Or.inl ⟨hf, fun hr => hndb ⟨hf, hr⟩⟩
        · exact Or.inr ⟨hr, fun hf => hndb ⟨hf, hr⟩⟩
      rcases hmem_one with ⟨hf, hnr⟩ | ⟨hr, hnf⟩
      · have hcongr : ∀ e ∈ C.entries.toFinset,
            (if e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x then 4 * arcLen' x else 0) =
            (if e = fwdWrap d₀ m x then 4 * arcLen' x else 0) := by
          intro e he
          by_cases he1 : e = fwdWrap d₀ m x
          · simp [he1]
          · have he2 : e ≠ revWrap d₀ m q x := fun h => hnr (h ▸ he)
            simp [he1, he2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp [hf]
      · have hcongr : ∀ e ∈ C.entries.toFinset,
            (if e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x then 4 * arcLen' x else 0) =
            (if e = revWrap d₀ m q x then 4 * arcLen' x else 0) := by
          intro e he
          by_cases he2 : e = revWrap d₀ m q x
          · simp [he2]
          · have he1 : e ≠ fwdWrap d₀ m x := fun h => hnf (h ▸ he)
            simp [he1, he2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp [hr]
    rw [hS_term, ← Finset.mul_sum]
    have hsum_eq : ∑ x ∈ S, arcLen' x = m := by
      have h1 : ∑ x : {x // x ∈ S}, arcLen' x.1 = ∑ x ∈ S, arcLen' x := Finset.sum_coe_sort S arcLen'
      have h2 : ∑ x : {x // x ∈ S}, arcLen' x.1 = ∑ x : {x // x ∈ S}, arcLen S x.2 :=
        Finset.sum_congr rfl fun x _ => by simp [arcLen', x.2]
      rw [← h1, h2, sum_arcLen S hS]
    rw [hsum_eq]
    ring
  have hcov : ∀ v : BrickVertex (d₀ + 2) m, v ∈ (C.entries.flatMap expand).map Prod.fst := by
    intro ⟨k, y, b⟩
    by_cases hk : k.val < d₀
    · have hc_cov : ∀ u : BrickVertex d₀ m, u ∈ C.entries.map Prod.fst := by
        have hc_len : (C.entries.map Prod.fst).length = Fintype.card (BrickVertex d₀ m) := by
          simp [C.length_eq, ZMod.card]; ring
        intro u
        by_contra hnu
        have hsub : (C.entries.map Prod.fst).toFinset ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun h => hnu ?_⟩
          rw [← List.mem_toFinset, h]; exact Finset.mem_univ _
        have hlt := Finset.card_lt_card hsub
        rw [List.toFinset_card_of_nodup C.nodup, Finset.card_univ] at hlt
        omega
      obtain ⟨e, he, he_eq⟩ := List.mem_map.mp (hc_cov (⟨k.val, hk⟩, y, b))
      rw [List.mem_map]
      have hne := hexpand_ne e he
      refine ⟨(expand e).head hne, List.mem_flatMap.mpr ⟨e, he, List.head_mem hne⟩, ?_⟩
      rw [hexpand_head e he hne, he_eq]
      exact Prod.ext (Fin.ext rfl) rfl
    · have hk_cases : k.val = d₀ ∨ k.val = d₀ + 1 := by omega
      have harc_mem : ∀ (x : ZMod m) (hx : x ∈ S), ∀ u ∈ (fwdSeg d₀ m x (arcLen S hx)).map Prod.fst,
          u.1.val = d₀ ∨ u.1.val = d₀ + 1 → u ∈ (C.entries.flatMap expand).map Prod.fst := by
        intro x hx u hu hu_ring
        rw [List.mem_map] at hu ⊢
        rcases (Finset.mem_filter.mp hx).2 with hf | hr
        · obtain ⟨e0, he0, rfl⟩ := hu
          refine ⟨e0, List.mem_flatMap.mpr ⟨_, hf, ?_⟩, rfl⟩
          rwa [hexpand_fwd hx]
        · obtain ⟨e0, he0, he0_eq⟩ := hu
          have hne_f := fwdSeg_ne_nil d₀ m x (arcLen S hx)
          have hu_tail : u ∈ (fwdSeg d₀ m x (arcLen S hx)).tail.map Prod.fst := by
            have hcons : fwdSeg d₀ m x (arcLen S hx) =
                (fwdSeg d₀ m x (arcLen S hx)).head hne_f ::
                  (fwdSeg d₀ m x (arcLen S hx)).tail := (List.cons_head_tail hne_f).symm
            have he0_cases : e0 = (fwdSeg d₀ m x (arcLen S hx)).head hne_f ∨
                e0 ∈ (fwdSeg d₀ m x (arcLen S hx)).tail := by
              rw [hcons, List.mem_cons] at he0; exact he0
            rcases he0_cases with rfl | ht
            · have hhd_eq : (fwdSeg d₀ m x (arcLen S hx)).head hne_f =
                  ((⟨d₀ - 1, by omega⟩, x, true), 2) := by simp [fwdSeg]
              rw [hhd_eq] at he0_eq
              rw [← he0_eq] at hu_ring
              dsimp only at hu_ring
              omega
            · exact List.mem_map.mpr ⟨e0, ht, he0_eq⟩
          have hperm := map_fst_revSeg_perm q (fwdSeg d₀ m x (arcLen S hx)) hne_f
            (⟨0, by omega⟩, x + (q - 1), false)
          have hu_rev : u ∈ (revSeg q (fwdSeg d₀ m x (arcLen S hx))
              (⟨0, by omega⟩, x + (q - 1), false)).map Prod.fst :=
            hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu_tail)
          obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hu_rev
          refine ⟨e1, List.mem_flatMap.mpr ⟨_, hr, ?_⟩, rfl⟩
          rwa [hexpand_rev hx]
      rcases hk_cases with hkd0 | hkd1
      · obtain ⟨⟨⟨x, hx⟩, t⟩, ht_eq, -⟩ := existsUnique_arc S hS y
        have hu_mem := mem_fwdSeg_d0 (d₀ := d₀) x t b
        have hu_target := harc_mem x hx _ hu_mem (Or.inl rfl)
        have hveq : (⟨d₀, by omega⟩, x + (t.val : ZMod m), b) = (k, y, b) :=
          Prod.ext (Fin.ext hkd0.symm) (Prod.ext ht_eq rfl)
        rwa [← hveq]
      · cases b
        · obtain ⟨⟨⟨x, hx⟩, t⟩, ht_eq, -⟩ := existsUnique_arc S hS y
          have hu_mem := mem_fwdSeg_d0_succ_false (d₀ := d₀) x t
          have hu_target := harc_mem x hx _ hu_mem (Or.inr rfl)
          have hveq : (⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m), false) = (k, y, false) :=
            Prod.ext (Fin.ext hkd1.symm) (Prod.ext ht_eq rfl)
          rwa [← hveq]
        · obtain ⟨⟨⟨x, hx⟩, t⟩, ht_eq, -⟩ := existsUnique_arc S hS (y + 1)
          have hu_mem := mem_fwdSeg_d0_succ_true (d₀ := d₀) x t
          have hu_target := harc_mem x hx _ hu_mem (Or.inr rfl)
          have hveq : (⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m) - 1, true) = (k, y, true) := by
            refine Prod.ext (Fin.ext hkd1.symm) (Prod.ext ?_ rfl)
            dsimp only at ht_eq
            linear_combination ht_eq
          rwa [← hveq]
  have hnodup : ((C.entries.flatMap expand).map Prod.fst).Nodup := by
    refine nodup_of_forall_mem_of_length_eq hcov ?_
    simp [hlen, ZMod.card]; ring
  have hwrap : ∃ e ∈ C.entries.flatMap expand, isWrap (d₀ + 2) e := by
    obtain ⟨x, hx⟩ := hS
    rcases (Finset.mem_filter.mp hx).2 with hf | hr
    · obtain ⟨e, he, hw⟩ := mem_fwdSeg_wrap (d₀ := d₀) x (arcLen_pos S hx)
      refine ⟨e, List.mem_flatMap.mpr ⟨_, hf, ?_⟩, hw⟩
      rwa [hexpand_fwd hx]
    · let seg := fwdSeg d₀ m x (arcLen S hx)
      have hne_f : seg ≠ [] := fwdSeg_ne_nil d₀ m x _
      have hgl_c : ((seg).getLast hne_f).2 = 2 := by
        have hb_ne : bRingSeg d₀ m x (arcLen S hx) ≠ [] := by
          simp [bRingSeg, List.ofFn_eq_nil_iff]; have := arcLen_pos S hx; omega
        have h1 : seg.getLast hne_f = (bRingSeg d₀ m x (arcLen S hx)).getLast hb_ne := by
          change (([(((⟨d₀ - 1, by omega⟩ : Fin (d₀ + 2)), x, true), 2)] ++ fRingSeg d₀ m x (arcLen S hx)) ++
            bRingSeg d₀ m x (arcLen S hx)).getLast hne_f = _
          exact List.getLast_append_of_ne_nil _ hb_ne
        rw [h1, List.getLast_eq_getElem]
        simp only [bRingSeg, List.length_ofFn, List.getElem_ofFn]
        have hpos := arcLen_pos S hx
        have hdiv : (2 * arcLen S hx - 1) / 2 = arcLen S hx - 1 := by omega
        have hmod : (2 * arcLen S hx - 1) % 2 = 1 := by omega
        have hnot : ¬ (arcLen S hx - 1) + 1 < arcLen S hx := by omega
        simp [hdiv, hmod, hnot]
      let rseg := revSeg q seg (⟨0, by omega⟩, x + (q - 1), false)
      have hne_r : rseg ≠ [] := revSeg_ne_nil q hne_f _
      have hrhead_mem : rseg.head hne_r ∈ expand (revWrap d₀ m q x) := by
        rw [hexpand_rev hx]; exact List.head_mem hne_r
      have hrhead_fst : (rseg.head hne_r).1 = (⟨0, by omega⟩, x + (q - 1), false) :=
        revSeg_head q seg hne_f _
      have hrhead_snd : (rseg.head hne_r).2 = 2 := by
        have hrev_head_snd : ∀ (s : List (BrickVertex (d₀ + 2) m × Fin 3)) (hs : s ≠ []) v,
            ((revSeg q s v).head (revSeg_ne_nil q hs v)).2 = (s.getLast hs).2 := by
          intro s
          induction s with
          | nil => intro hs; exact absurd rfl hs
          | cons a as ih =>
            intro _ v
            cases as with
            | nil => simp [revSeg]
            | cons a' as' =>
              simp only [revSeg]
              rw [List.head_append_of_ne_nil (revSeg_ne_nil q (by simp) v)]
              exact ih (by simp) v
        rw [hrev_head_snd seg hne_f _, hgl_c]
      refine ⟨rseg.head hne_r, List.mem_flatMap.mpr ⟨_, hr, hrhead_mem⟩, hrhead_snd, Or.inr ?_⟩
      simp [hrhead_fst]
  have hc1 : 2 ≤ d₀ + 2 → ∃ e ∈ C.entries.flatMap expand, e.2 = 1 := by
    intro _
    obtain ⟨x, hx⟩ := hS
    obtain ⟨e, he, hc⟩ := mem_fwdSeg_color1 (d₀ := d₀) x (arcLen_pos S hx)
    rcases (Finset.mem_filter.mp hx).2 with hf | hr
    · refine ⟨e, List.mem_flatMap.mpr ⟨_, hf, ?_⟩, hc⟩
      rwa [hexpand_fwd hx]
    · obtain ⟨e', he', hc'⟩ := (exists_mem_color_revSeg_iff q (fwdSeg d₀ m x (arcLen S hx))
        (⟨0, by omega⟩, x + (q - 1), false) 1).mpr ⟨e, he, hc⟩
      refine ⟨e', List.mem_flatMap.mpr ⟨_, hr, ?_⟩, hc'⟩
      rwa [hexpand_rev hx]
  exact
    { entries := C.entries.flatMap expand
      nodup := hnodup
      length_eq := hlen
      chain := hchain
      hasWrap := hwrap
      hasColor1 := hc1 }
end CaseStepTwo
section CaseOne
def brickCycleOneZero (m : ℕ) [NeZero m] (hm : 2 ≤ m) : BrickCycle 1 m 0 :=
  let f : Fin (2 * m) → BrickVertex 1 m × Fin 3 := fun idx =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    if b then ((0, -(t : ZMod m) - 1, true), if t + 1 < m then 0 else 2)
    else ((0, -(t : ZMod m), false), 1)
  { entries := List.ofFn f
    nodup := by
      rw [List.map_ofFn, List.nodup_ofFn]
      intro idx₁ idx₂ heq
      have hb : decide (idx₁.val % 2 = 1) = decide (idx₂.val % 2 = 1) := by
        have h := congrArg (Prod.snd ∘ Prod.snd) heq
        dsimp only [f] at h
        rcases Nat.mod_two_eq_zero_or_one idx₁.val with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.val with h2 | h2 <;> simp_all
      have ht_mod : idx₁.val / 2 = idx₂.val / 2 := by
        have hj := congrArg (Prod.fst ∘ Prod.snd) heq
        have hcast : ((idx₁.val / 2 : ℕ) : ZMod m) = ((idx₂.val / 2 : ℕ) : ZMod m) := by
          dsimp only [f] at hj
          rcases Nat.mod_two_eq_zero_or_one idx₁.val with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one idx₂.val with h2 | h2 <;>
            simp_all
        have h1 : idx₁.val / 2 < m := by omega
        have h2 : idx₂.val / 2 < m := by omega
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      have hmod2 : idx₁.val % 2 = idx₂.val % 2 := by
        rcases Nat.mod_two_eq_zero_or_one idx₁.val with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.val with h' | h' <;> simp_all
      apply Fin.ext; omega
    length_eq := by simp
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun n hn => ?_
      simp only [List.length_ofFn, List.getElem_ofFn] at hn ⊢
      rcases Nat.mod_two_eq_zero_or_one n with hb0 | hb1
      · have hlt : n + 1 < 2 * m := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hmod : (n + 1) % 2 = 1 := by omega
        simp [Nat.mod_eq_of_lt hlt, hb0, hdiv, hmod, f, brickStep]
      · by_cases htm : n / 2 + 1 < m
        · have hlt : n + 1 < 2 * m := by omega
          have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          have hmod : (n + 1) % 2 = 0 := by omega
          simp [Nat.mod_eq_of_lt hlt, hb1, hdiv, hmod, htm, f, brickStep]
          ring
        · have ht_eq : n / 2 = m - 1 := by omega
          have hn_eq : n + 1 = 2 * m := by omega
          have hm0 : (n + 1) % (2 * m) = 0 := by simp [hn_eq]
          have hnot : ¬ m - 1 + 1 < m := by omega
          simp [hm0, hb1, ht_eq, hnot, f, brickStep]
          have hc : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
            rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
              ZMod.natCast_self]
          linear_combination hc
    hasWrap := by
      refine ⟨f ⟨2 * m - 1, by omega⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      have h1 : (2 * m - 1) / 2 = m - 1 := by omega
      have h2 : (2 * m - 1) % 2 = 1 := by omega
      have h3 : ¬ (m - 1) + 1 < m := by omega
      simp [f, h1, h2, h3, isWrap]
    hasColor1 := by omega }
def brickCycleOneOne (m : ℕ) [NeZero m] (hm : 2 ≤ m) : BrickCycle 1 m 1 :=
  let f : Fin (2 * m) → BrickVertex 1 m × Fin 3 := fun idx =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    ((0, 1 + (t : ZMod m), b), if b then (if t + 1 < m then 1 else 2) else 0)
  { entries := List.ofFn f
    nodup := by
      rw [List.map_ofFn, List.nodup_ofFn]
      intro idx₁ idx₂ heq
      have hb : decide (idx₁.val % 2 = 1) = decide (idx₂.val % 2 = 1) :=
        congrArg (Prod.snd ∘ Prod.snd) heq
      have ht : idx₁.val / 2 = idx₂.val / 2 := by
        have hj : (1 : ZMod m) + ((idx₁.val / 2 : ℕ) : ZMod m) =
            1 + ((idx₂.val / 2 : ℕ) : ZMod m) := congrArg (Prod.fst ∘ Prod.snd) heq
        have hcast : ((idx₁.val / 2 : ℕ) : ZMod m) = ((idx₂.val / 2 : ℕ) : ZMod m) := by
          linear_combination hj
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      have hmod2 : idx₁.val % 2 = idx₂.val % 2 := by
        rcases Nat.mod_two_eq_zero_or_one idx₁.val with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.val with h' | h' <;> simp_all
      apply Fin.ext; omega
    length_eq := by simp
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun n hn => ?_
      simp only [List.length_ofFn, List.getElem_ofFn] at hn ⊢
      rcases Nat.mod_two_eq_zero_or_one n with hb0 | hb1
      · have hlt : n + 1 < 2 * m := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hmod : (n + 1) % 2 = 1 := by omega
        simp [Nat.mod_eq_of_lt hlt, hb0, hdiv, hmod, f, brickStep]
      · by_cases htm : n / 2 + 1 < m
        · have hlt : n + 1 < 2 * m := by omega
          have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          have hmod : (n + 1) % 2 = 0 := by omega
          simp [Nat.mod_eq_of_lt hlt, hb1, hdiv, hmod, htm, f, brickStep]
          ring
        · have ht_eq : n / 2 = m - 1 := by omega
          have hn_eq : n + 1 = 2 * m := by omega
          have hm0 : (n + 1) % (2 * m) = 0 := by simp [hn_eq]
          simp [hm0, hb1, ht_eq, f, brickStep]
          have hnot : ¬ m - 1 + 1 < m := by omega
          simp only [hnot, ↓reduceIte]
          have hc : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
            rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
              ZMod.natCast_self]
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          linear_combination -hc
    hasWrap := by
      refine ⟨f ⟨2 * m - 1, by omega⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      have h1 : (2 * m - 1) / 2 = m - 1 := by omega
      have h2 : (2 * m - 1) % 2 = 1 := by omega
      have h3 : ¬ (m - 1) + 1 < m := by omega
      simp [f, h1, h2, h3, isWrap]
    hasColor1 := by omega }
def brickCycleOneCoprime (m : ℕ) [NeZero m] (hm : 2 ≤ m) (q : ZMod m)
    (hcop : Nat.Coprime m q.val) : BrickCycle 1 m q :=
  let f : Fin (2 * m) → BrickVertex 1 m × Fin 3 := fun idx =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    ((0, (t : ZMod m) * q, b), if b then 2 else 0)
  { entries := List.ofFn f
    nodup := by
      rw [List.map_ofFn, List.nodup_ofFn]
      intro idx₁ idx₂ heq
      have hb : decide (idx₁.val % 2 = 1) = decide (idx₂.val % 2 = 1) :=
        congrArg (Prod.snd ∘ Prod.snd) heq
      have ht : idx₁.val / 2 = idx₂.val / 2 := by
        have hj : ((idx₁.val / 2 : ℕ) : ZMod m) * q = ((idx₂.val / 2 : ℕ) : ZMod m) * q :=
          congrArg (Prod.fst ∘ Prod.snd) heq
        let u := ZMod.unitOfCoprime q.val hcop.symm
        have hu : (u : ZMod m) = q := by
          rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        have hmul : ((idx₁.val / 2 : ℕ) : ZMod m) * (u : ZMod m) =
            ((idx₂.val / 2 : ℕ) : ZMod m) * (u : ZMod m) := by rwa [hu]
        have hcast : ((idx₁.val / 2 : ℕ) : ZMod m) = ((idx₂.val / 2 : ℕ) : ZMod m) := by
          have := congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hmul
          simpa [mul_assoc] using this
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      have hmod2 : idx₁.val % 2 = idx₂.val % 2 := by
        rcases Nat.mod_two_eq_zero_or_one idx₁.val with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.val with h' | h' <;> simp_all
      apply Fin.ext; omega
    length_eq := by simp
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun n hn => ?_
      simp only [List.length_ofFn, List.getElem_ofFn] at hn ⊢
      rcases Nat.mod_two_eq_zero_or_one n with hb0 | hb1
      · have hlt : n + 1 < 2 * m := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hmod : (n + 1) % 2 = 1 := by omega
        simp [Nat.mod_eq_of_lt hlt, hb0, hdiv, hmod, f, brickStep]
      · by_cases htm : n / 2 + 1 < m
        · have hlt : n + 1 < 2 * m := by omega
          have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          have hmod : (n + 1) % 2 = 0 := by omega
          simp [Nat.mod_eq_of_lt hlt, hb1, hdiv, hmod, f, brickStep]
          ring
        · have ht_eq : n / 2 = m - 1 := by omega
          have hn_eq : n + 1 = 2 * m := by omega
          have hm0 : (n + 1) % (2 * m) = 0 := by simp [hn_eq]
          simp [hm0, hb1, ht_eq, f, brickStep]
          have hc : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
            rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
              ZMod.natCast_self]
          linear_combination -q * hc
    hasWrap := by
      refine ⟨f ⟨1, by omega⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      simp [f, isWrap]
    hasColor1 := by omega }
def swap12 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1
def brickCycleOneLift (m g : ℕ) [NeZero m] [NeZero g] (hg2 : 2 ≤ g) (hgm : g ∣ m)
    (q : ZMod m) (hgs : g ∣ q.val) (hcop : Nat.Coprime (m / g) (q.val / g))
    (hm'_pos : NeZero (m / g))
    (C : BrickCycle g (m / g) ((ZMod.unitOfCoprime (q.val / g) hcop.symm)⁻¹ : (ZMod (m / g))ˣ)) :
    BrickCycle 1 m q :=
  let m' := m / g
  let u := q.val / g
  let v : ZMod m' := ((ZMod.unitOfCoprime u hcop.symm)⁻¹ : (ZMod m')ˣ)
  let φ : BrickVertex g m' → BrickVertex 1 m := fun (k, j, b) =>
    (0, (k.val : ZMod m) + (j.val : ZMod m) * q, b)
  have hgm_eq : g * m' = m := Nat.mul_div_cancel' hgm
  have hu_eq : u * g = q.val := Nat.div_mul_cancel hgs
  have hq_eq : (u : ZMod m) * (g : ZMod m) = q := by
    rw [← Nat.cast_mul, hu_eq, ZMod.natCast_zmod_val]
  have hm'q : (m' : ZMod m) * q = 0 := by
    have h0 : (m' : ZMod m) * (g : ZMod m) = 0 := by
      rw [← Nat.cast_mul, mul_comm, hgm_eq, ZMod.natCast_self]
    calc (m' : ZMod m) * q = (m' : ZMod m) * ((u : ZMod m) * (g : ZMod m)) := by rw [hq_eq]
      _ = (u : ZMod m) * ((m' : ZMod m) * (g : ZMod m)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hv_q : (v.val : ZMod m) * q = (g : ZMod m) := by
    have hvu : ((v.val * u : ℕ) : ZMod m') = 1 := by
      have h1 := congrArg (Units.val : (ZMod m')ˣ → ZMod m')
        (inv_mul_cancel (ZMod.unitOfCoprime u hcop.symm))
      rw [Units.val_mul, Units.val_one, ZMod.coe_unitOfCoprime] at h1
      simp [v, Nat.cast_mul, h1]
    have hsubZ : (((v.val : ℤ) * (u : ℤ) - 1 : ℤ) : ZMod m') = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, sub_eq_zero]
      simpa [Nat.cast_mul] using hvu
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsubZ
    obtain ⟨c, hc⟩ := hsubZ
    have hmul : (v.val : ZMod m) * q = (((v.val : ℤ) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) := by
      rw [← hq_eq]; push_cast; ring
    rw [hmul, show (v.val : ℤ) * (u : ℤ) = 1 + (m' : ℤ) * c by linarith]
    push_cast
    have hm_zero : ((m' : ZMod m) * (g : ZMod m)) = 0 := by
      rw [← Nat.cast_mul, mul_comm, hgm_eq, ZMod.natCast_self]
    calc (1 + (m' : ZMod m) * (c : ZMod m)) * (g : ZMod m)
        = (g : ZMod m) + (c : ZMod m) * ((m' : ZMod m) * (g : ZMod m)) := by ring
      _ = (g : ZMod m) := by rw [hm_zero, mul_zero, add_zero]
  have hφ_inj : Function.Injective φ := by
    intro ⟨k₁, j₁, b₁⟩ ⟨k₂, j₂, b₂⟩ heq
    have hb : b₁ = b₂ := congrArg (Prod.snd ∘ Prod.snd) heq
    have hj_eq : (k₁.val : ZMod m) + (j₁.val : ZMod m) * q =
        (k₂.val : ZMod m) + (j₂.val : ZMod m) * q := congrArg (Prod.fst ∘ Prod.snd) heq
    have hj1 : ((j₁.val : ℤ) : ZMod m) * (u : ℤ) * (g : ℤ) = (j₁.val : ZMod m) * q := by
      rw [← hq_eq]; simp [mul_assoc]
    have hj2 : ((j₂.val : ℤ) : ZMod m) * (u : ℤ) * (g : ℤ) = (j₂.val : ZMod m) * q := by
      rw [← hq_eq]; simp [mul_assoc]
    have hdiff : ((((j₂.val : ℤ) - (j₁.val : ℤ)) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) =
        (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ZMod m) := by
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      rw [← hj1, ← hj2] at hj_eq
      push_cast at hj_eq ⊢
      linear_combination -hj_eq
    have hk_sub : (k₁.val : ℤ) - (k₂.val : ℤ) = 0 :=
      zmod_eq_zero_of_abs_lt hgm ((j₂.val - j₁.val) * u) _ (by omega) hdiff
    have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    have hmul_j : (j₁.val : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
        (j₂.val : ZMod m) * ((u : ZMod m) * (g : ZMod m)) := by
      rw [hq_eq]
      rw [hk_eq] at hj_eq
      linear_combination hj_eq
    have hj_val : j₁.val = j₂.val :=
      eq_of_nat_mul_u_g_eq_zero (by omega) (by rw [mul_comm, hgm_eq]) hcop
        (ZMod.val_lt j₁) (ZMod.val_lt j₂) hmul_j
    have hj_eq' : j₁ = j₂ := ZMod.val_injective m' hj_val
    subst hk_eq hj_eq' hb; rfl
  have hstep : ∀ (x : BrickVertex g m') (c : Fin 3),
      φ (brickStep g m' v x c) = brickStep 1 m q (φ x) (swap12 c) := by
    intro ⟨k, j, b⟩ c
    have hzadd : ∀ (x y : ZMod m'), (((x + y).val : ℕ) : ZMod m) * q =
        (x.val : ZMod m) * q + (y.val : ZMod m) * q := by
      intro x y
      have hm'_pos_nat : 0 < m' := Nat.pos_of_ne_zero (NeZero.ne m')
      have hv_eq : (x + y).val = (x.val + y.val) % m' := ZMod.val_add x y
      have hmod := Nat.div_add_mod (x.val + y.val) m'
      have hnat : ((x + y).val : ZMod m) + (((x.val + y.val) / m' : ℕ) : ZMod m) * (m' : ZMod m) =
          (x.val : ZMod m) + (y.val : ZMod m) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, hv_eq, add_comm, mul_comm, hmod, Nat.cast_add]
      calc (((x + y).val : ℕ) : ZMod m) * q
          = ((x.val : ZMod m) + (y.val : ZMod m) -
              (((x.val + y.val) / m' : ℕ) : ZMod m) * (m' : ZMod m)) * q := by
            rw [show ((x + y).val : ZMod m) = (x.val : ZMod m) + (y.val : ZMod m) -
              (((x.val + y.val) / m' : ℕ) : ZMod m) * (m' : ZMod m) by linear_combination hnat]
        _ = (x.val : ZMod m) * q + (y.val : ZMod m) * q -
              (((x.val + y.val) / m' : ℕ) : ZMod m) * ((m' : ZMod m) * q) := by ring
        _ = (x.val : ZMod m) * q + (y.val : ZMod m) * q := by rw [hm'q, mul_zero, sub_zero]
    have h1_mul_q : ((1 : ZMod m').val : ZMod m) * q = q := by
      have hm'_pos_nat : 0 < m' := Nat.pos_of_ne_zero (NeZero.ne m')
      by_cases hm'1 : m' = 1
      · have h0 : (m' : ZMod m) * q = 0 := hm'q
        have h1' : (1 : ZMod m') = 0 := by
          have : Subsingleton (ZMod m') := by rw [hm'1]; infer_instance
          exact Subsingleton.elim 1 0
        rw [h1', ZMod.val_zero, Nat.cast_zero, zero_mul]
        simpa [hm'1] using h0.symm
      · have hgt : 1 < m' := by omega
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt, Nat.cast_one, one_mul]
    have hj_add : (((j + 1 : ZMod m').val : ZMod m) * q) = (j.val : ZMod m) * q + q := by
      rw [hzadd j 1, h1_mul_q]
    have hj_sub : (((j - 1 : ZMod m').val : ZMod m) * q) = (j.val : ZMod m) * q - q := by
      have h := hzadd (j - 1) 1
      rw [show j - 1 + 1 = j by ring, h1_mul_q] at h
      linear_combination -h
    have hj_v : (((j + v : ZMod m').val : ZMod m) * q) = (j.val : ZMod m) * q + (g : ZMod m) := by
      rw [hzadd j v, hv_q]
    have hj_sub_v : (((j - v : ZMod m').val : ZMod m) * q) = (j.val : ZMod m) * q - (g : ZMod m) := by
      have h := hzadd (j - v) v
      rw [show j - v + v = j by ring, hv_q] at h
      linear_combination -h
    have hsw0 : swap12 0 = 0 := rfl
    have hsw1 : swap12 1 = 2 := rfl
    have hsw2 : swap12 2 = 1 := rfl
    fin_cases c
    · cases b <;> simp [φ, hsw0, brickStep]
    · cases b
      · change φ (brickStep g m' v (k, j, false) 1) = brickStep 1 m q (φ (k, j, false)) 2
        simp only [φ, brickStep, hj_sub, Fin.val_zero, lt_irrefl, ↓reduceDIte]
        refine Prod.ext rfl (Prod.ext ?_ rfl); ring
      · change φ (brickStep g m' v (k, j, true) 1) = brickStep 1 m q (φ (k, j, true)) 2
        simp only [φ, brickStep, hj_add, Fin.val_zero, Nat.zero_add, lt_irrefl, ↓reduceDIte]
        refine Prod.ext rfl (Prod.ext ?_ rfl); ring
    · cases b
      · change φ (brickStep g m' v (k, j, false) 2) = brickStep 1 m q (φ (k, j, false)) 1
        by_cases hk : 0 < k.val
        · simp only [φ, brickStep, hk, ↓reduceDIte]
          have hsub : ((k.val - 1 : ℕ) : ZMod m) = (k.val : ZMod m) - 1 := by
            rw [← Nat.cast_one (R := ZMod m), eq_sub_iff_add_eq, ← Nat.cast_add,
              Nat.sub_add_cancel hk]
          rw [hsub]; ring_nf
        · have hk0 : k.val = 0 := by omega
          simp only [φ, brickStep, hk, ↓reduceDIte, hj_sub_v]
          have hsub : ((g - 1 : ℕ) : ZMod m) = (g : ZMod m) - 1 := by
            rw [← Nat.cast_one (R := ZMod m), eq_sub_iff_add_eq, ← Nat.cast_add,
              Nat.sub_add_cancel (by omega)]
          rw [hk0, Nat.cast_zero, zero_add, hsub]
          ring_nf
      · change φ (brickStep g m' v (k, j, true) 2) = brickStep 1 m q (φ (k, j, true)) 1
        by_cases hk : k.val + 1 < g
        · simp only [φ, brickStep, hk, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
          ring_nf
        · have hkg : k.val + 1 = g := by omega
          simp only [φ, brickStep, hk, ↓reduceDIte, hj_v, Nat.cast_zero, zero_add]
          have hk1 : (k.val : ZMod m) + 1 = (g : ZMod m) := by
            rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, hkg]
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          linear_combination -hk1
  { entries := C.entries.map fun e => (φ e.1, swap12 e.2)
    nodup := by
      have hmap : (C.entries.map fun e => (φ e.1, swap12 e.2)).map Prod.fst =
          (C.entries.map Prod.fst).map φ := by simp [List.map_map]
      rw [hmap]
      exact C.nodup.map hφ_inj
    length_eq := by
      simp only [List.length_map, C.length_eq]
      calc 2 * g * m' = 2 * (g * m') := by ring
        _ = 2 * 1 * m := by rw [hgm_eq, mul_one]
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun i hi => ?_
      simp only [List.length_map] at hi ⊢
      have hlen_pos : 0 < C.entries.length := by omega
      have hmod_lt : (i + 1) % C.entries.length < C.entries.length := Nat.mod_lt _ hlen_pos
      simp only [List.getElem_map]
      rw [← hstep]
      exact congrArg φ (C.chain _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨i, hi, rfl⟩))
    hasWrap := by
      obtain ⟨e, he, hc1⟩ := C.hasColor1 hg2
      refine ⟨(φ e.1, swap12 e.2), List.mem_map.mpr ⟨e, he, rfl⟩, ?_, ?_⟩
      · simp [hc1, swap12]
      · cases hb : e.1.2.2
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
    hasColor1 := by omega }
end CaseOne
private def BrickCycle.castD {d d' m : ℕ} [NeZero d] [NeZero d'] [NeZero m] {q : ZMod m}
    (h : d = d') (C : BrickCycle d m q) : BrickCycle d' m q := by
  subst h; exact C
private theorem brickAux :
    ∀ (m : ℕ) [NeZero m] (d : ℕ) [NeZero d] (q : ZMod m), Nonempty (BrickCycle d m q) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ihm =>
    intro hm_nz d hd_nz q
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) with rfl | hm1
    · exact ⟨brickCycleMOne d q⟩
    · have hm2 : 2 ≤ m := hm1
      clear hm1
      revert hd_nz q
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro hd_nz q
        by_cases hev : d % 2 = 0
        · have hk_ne : NeZero (d / 2) := ⟨by have := NeZero.ne d; omega⟩
          have hd_eq : 2 * (d / 2) = d := by omega
          exact ⟨(@brickCycleEven (d / 2) m hk_ne _ q).castD hd_eq⟩
        · by_cases hd1 : d = 1
          · subst hd1
            by_cases hq0 : q = 0
            · subst hq0; exact ⟨brickCycleOneZero m hm2⟩
            · by_cases hq1 : q = 1
              · subst hq1; exact ⟨brickCycleOneOne m hm2⟩
              · by_cases hcop : Nat.Coprime m q.val
                · exact ⟨brickCycleOneCoprime m hm2 q hcop⟩
                · set g := Nat.gcd m q.val
                  have hm_pos : 0 < m := by omega
                  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q.val hm_pos
                  have hg1 : g ≠ 1 := fun h => hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
                  have hg2 : 2 ≤ g := by omega
                  have hgm : g ∣ m := Nat.gcd_dvd_left m q.val
                  have hgs : g ∣ q.val := Nat.gcd_dvd_right m q.val
                  have hq_pos : 0 < q.val := by
                    by_contra h0
                    have hqv : q.val = 0 := by omega
                    have : q = 0 := by rw [← ZMod.natCast_zmod_val q, hqv, Nat.cast_zero]
                    exact hq0 this
                  have hq_lt : q.val < m := ZMod.val_lt q
                  have hg_le_q : g ≤ q.val := Nat.le_of_dvd hq_pos hgs
                  have hgm_lt : m / g < m := Nat.div_lt_self hm_pos hg2
                  have hm'_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm_pos hgm) hg_pos
                  have hcop' : Nat.Coprime (m / g) (q.val / g) :=
                    Nat.coprime_div_gcd_div_gcd hg_pos
                  have hg_nz : NeZero g := ⟨by omega⟩
                  have hm'_nz : NeZero (m / g) := ⟨by omega⟩
                  let v : ZMod (m / g) :=
                    ((ZMod.unitOfCoprime (q.val / g) hcop'.symm)⁻¹ : (ZMod (m / g))ˣ)
                  obtain ⟨C'⟩ := ihm (m / g) hgm_lt g v
                  exact ⟨@brickCycleOneLift m g _ hg_nz hg2 hgm q hgs hcop' hm'_nz C'⟩
          · have hd_ge3 : 3 ≤ d := by
              have := NeZero.ne d; omega
            have hd0_nz : NeZero (d - 2) := ⟨by omega⟩
            obtain ⟨C₀⟩ := ihd (d - 2) (by omega) (q - 1)
            have hd_eq : (d - 2) + 2 = d := by omega
            exact ⟨(@brickCycleStepTwo (d - 2) m hd0_nz _ hm2 q C₀).castD hd_eq⟩
theorem exists_brickCycle (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m) :
    Nonempty (BrickCycle d m q) :=
  brickAux m d q
end BrickHamiltonian
end
section
namespace DihedralHamiltonian
open SimpleGraph DihedralGroup
section Helpers
private def walkOfChainAux {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (u v : V), L.IsChain G.Adj → L.head? = some u → L.getLast? = some v →
      { w : G.Walk u v // w.support = L }
  | [], _, _, _, hu, _ => by simp at hu
  | [a], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    exact ⟨Walk.nil, rfl⟩
  | a :: b :: rest, u, v, hc, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have hadj : G.Adj a b := (List.isChain_cons_cons.mp hc).1
    have hrest : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    have hv' : (b :: rest).getLast? = some v := by simpa [List.getLast?_cons_cons] using hv
    have ⟨w, hw⟩ := walkOfChainAux (b :: rest) b v hrest rfl hv'
    exact ⟨Walk.cons hadj w, by simp [Walk.support_cons, hw]⟩
theorem isChain_and_last_of_zip_rotate {α : Type*} (R : α → α → Prop)
    {L : List α} (hne : L ≠ []) (h : ∀ p ∈ L.zip (L.rotate 1), R p.1 p.2) :
    L.IsChain R ∧ R (L.getLast hne) (L.head hne) := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  refine ⟨List.isChain_iff_getElem.mpr fun i hi => ?_, ?_⟩
  · have := h _ (BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mpr ⟨i, by omega, rfl⟩)
    simpa [Nat.mod_eq_of_lt hi] using this
  · have := h _ (BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mpr ⟨L.length - 1, by omega, rfl⟩)
    have hm : ((L.length - 1) + 1) % L.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    simpa [hm, List.head_eq_getElem_zero, List.getLast_eq_getElem] using this
theorem isHamiltonian_of_cyclicList {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List V) (hnd : L.Nodup) (hlen : L.length = Fintype.card V) (h3 : 3 ≤ L.length)
    (hadj : ∀ p ∈ L.zip (L.rotate 1), G.Adj p.1 p.2) : G.IsHamiltonian := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hchain, hwrap⟩ := isChain_and_last_of_zip_rotate G.Adj hne hadj
  obtain ⟨w, hw⟩ := walkOfChainAux L (L.head hne) (L.getLast hne) hchain
    (List.head?_eq_some_head hne) (List.getLast?_eq_some_getLast hne)
  have hw_path : w.IsPath := by rw [Walk.isPath_def, hw]; exact hnd
  have hw_len : w.length = Fintype.card V - 1 := by
    have hsup := w.length_support
    rw [hw, hlen] at hsup
    omega
  have hw_ham : w.IsHamiltonian :=
    Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hw_path, hw_len⟩
  exact hw_ham.isHamiltonian_of_adj hwrap.symm (by omega)
private theorem addOrderOf_mul_inj {n : ℕ} [NeZero n] (s : ZMod n) :
    ∀ k₁ k₂ : Fin (addOrderOf s), (k₁.val : ZMod n) * s = (k₂.val : ZMod n) * s → k₁ = k₂ := by
  intro k₁ k₂ heq
  apply Fin.ext
  have hk₁ := k₁.isLt
  have hk₂ := k₂.isLt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hd : ((k₂.val - k₁.val : ℕ) : ZMod n) * s = 0 := by
      rw [Nat.cast_sub (by omega)]; linear_combination -heq
    have hns : (k₂.val - k₁.val) • s = 0 := by rwa [nsmul_eq_mul]
    have hle := addOrderOf_le_of_nsmul_eq_zero (by omega) hns
    omega
  · have hd : ((k₁.val - k₂.val : ℕ) : ZMod n) * s = 0 := by
      rw [Nat.cast_sub (by omega)]; linear_combination heq
    have hns : (k₁.val - k₂.val) • s = 0 := by rwa [nsmul_eq_mul]
    have hle := addOrderOf_le_of_nsmul_eq_zero (by omega) hns
    omega
end Helpers
section ThreeReflections
private theorem reflComb {n : ℕ} [NeZero n]
    (c : Fin 3 → ZMod n)
    (hgen : Subgroup.closure ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n)) = ⊤) :
    ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1 := by
  let s := c 1 - c 0
  let t := c 2 - c 0
  let H : Subgroup (DihedralGroup n) :=
    { carrier := {g | match g with
        | r x => ∃ a b : ZMod n, x = a * s + b * t
        | sr x => ∃ a b : ZMod n, x - c 0 = a * s + b * t}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro (x | x) (y | y) ⟨ax, bx, hx⟩ ⟨ay, by_, hy⟩
        · exact ⟨ax + ay, bx + by_, by linear_combination hx + hy⟩
        · exact ⟨ay - ax, by_ - bx, by linear_combination hy - hx⟩
        · exact ⟨ax + ay, bx + by_, by linear_combination hx + hy⟩
        · exact ⟨ay - ax, by_ - bx, by linear_combination hy - hx⟩
      inv_mem' := by
        rintro (x | x) ⟨a, b, hx⟩
        · exact ⟨-a, -b, by linear_combination -hx⟩
        · exact ⟨a, b, hx⟩ }
  have hsub : ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n)) ⊆ H := by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp [s]⟩
    · exact ⟨0, 1, by simp [t]⟩
  have htop : H = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le H).mpr hsub)
  have h1 : (r (1 : ZMod n) : DihedralGroup n) ∈ H := htop ▸ Subgroup.mem_top _
  rcases h1 with ⟨a, b, hab⟩
  exact ⟨a, b, hab.symm⟩
private theorem ring_inj_brick {n d : ℕ} [NeZero n] {s t : ZMod n}
    (hmd : addOrderOf s * d = n) (hst : ∃ a b : ZMod n, a * s + b * t = 1)
    {k k' j j' : ℕ} (hk : k < d) (hk' : k' < d)
    (hj : j < addOrderOf s) (hj' : j' < addOrderOf s)
    (heq : (k : ZMod n) * t + (j : ZMod n) * s = (k' : ZMod n) * t + (j' : ZMod n) * s) :
    k = k' ∧ j = j' := by
  set m := addOrderOf s
  have hms : (m : ZMod n) * s = 0 := by rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero s
  have : NeZero m := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a, b, hab⟩ := hst
  set K : ℤ := (k : ℤ) - k'
  set J : ℤ := (j : ℤ) - j'
  have hKJ : (K : ZMod n) * t = -(J : ZMod n) * s := by
    simp only [K, J]; push_cast; linear_combination heq
  have hK : (K : ZMod n) = ((K : ZMod n) * a - b * J) * s := by
    calc (K : ZMod n) = (K : ZMod n) * 1 := (mul_one _).symm
      _ = (K : ZMod n) * (a * s + b * t) := by rw [hab]
      _ = (K : ZMod n) * a * s + b * ((K : ZMod n) * t) := by ring
      _ = (K : ZMod n) * a * s + b * (-(J : ZMod n) * s) := by rw [hKJ]
      _ = ((K : ZMod n) * a - b * J) * s := by ring
  have hmK : ((m * K : ℤ) : ZMod n) = 0 := by
    push_cast; rw [hK]; linear_combination ((K : ZMod n) * a - b * J) * hms
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hmd] at hmK
  push_cast at hmK
  obtain ⟨c, hc⟩ := mul_dvd_mul_iff_left (by omega : (m : ℤ) ≠ 0) |>.mp hmK
  have hk_eq : k = k' := by
    have : K = 0 := by
      by_contra hK0
      have hc0 : c ≠ 0 := fun hc0 => hK0 (by simp [hc, hc0])
      have h1 : (d : ℤ) ≤ |K| := by
        rw [hc, abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hc0)
      have h2 : |K| < d := abs_lt.mpr ⟨by omega, by omega⟩
      omega
    omega
  refine ⟨hk_eq, ?_⟩
  subst hk_eq
  have hj_eq : (j : ZMod n) * s = (j' : ZMod n) * s := by linear_combination heq
  exact congrArg Fin.val (addOrderOf_mul_inj s ⟨j, hj⟩ ⟨j', hj'⟩ hj_eq)
theorem _root_.DihedralGroup.isHamiltonian_mulCayley_three_reflections {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (c : Fin 3 → ZMod n)
    (hgen : Subgroup.closure ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n)) = ⊤) :
    (SimpleGraph.mulCayley ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n))).IsHamiltonian := by
  set s := c 1 - c 0
  set t := c 2 - c 0
  have hst := reflComb c hgen
  set m := addOrderOf s
  set d := n / m
  have hm_pos : 0 < m := addOrderOf_pos s
  have hm_dvd : m ∣ n := by simpa [ZMod.card] using addOrderOf_dvd_card (x := s)
  have hmd : m * d = n := Nat.mul_div_cancel' hm_dvd
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · rw [hd0, mul_zero] at hmd; omega
    · exact hd
  have hms : (m : ZMod n) * s = 0 := by rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero s
  have : NeZero m := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  let φ : Fin d × Fin m → ZMod n := fun p => (p.1.val : ZMod n) * t + (p.2.val : ZMod n) * s
  have hφ_inj : Function.Injective φ := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
    obtain ⟨hk, hj⟩ := ring_inj_brick hmd hst k₁.isLt k₂.isLt j₁.isLt j₂.isLt heq
    exact Prod.ext (Fin.ext hk) (Fin.ext hj)
  have hφ_surj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, mul_comm,
        hmd]⟩).2
  obtain ⟨⟨k₀, j₀⟩, hk₀j₀⟩ := hφ_surj ((d : ZMod n) * t)
  have hk₀0 : k₀.val = 0 := by
    obtain ⟨a, b, hab⟩ := hst
    have hm_mul : (m : ZMod n) * ((d : ZMod n) * t) =
        (m : ZMod n) * ((k₀.val : ZMod n) * t + (j₀.val : ZMod n) * s) :=
      congrArg ((m : ZMod n) * ·) hk₀j₀.symm
    have hmd0 : (m : ZMod n) * (d : ZMod n) = 0 := by
      rw [← Nat.cast_mul, hmd, ZMod.natCast_self]
    have hmk_t : (m : ZMod n) * (k₀.val : ZMod n) * t = 0 := by
      calc (m : ZMod n) * (k₀.val : ZMod n) * t
          = (m : ZMod n) * ((k₀.val : ZMod n) * t + (j₀.val : ZMod n) * s) -
              (j₀.val : ZMod n) * ((m : ZMod n) * s) := by ring
        _ = ((m : ZMod n) * (d : ZMod n)) * t - (j₀.val : ZMod n) * ((m : ZMod n) * s) := by
            rw [← hm_mul]; ring
        _ = 0 := by rw [hmd0, hms, zero_mul, mul_zero, sub_zero]
    have hmk_1 : ((m * k₀.val : ℕ) : ZMod n) = 0 := by
      push_cast
      calc (m : ZMod n) * (k₀.val : ZMod n)
          = (m : ZMod n) * (k₀.val : ZMod n) * 1 := (mul_one _).symm
        _ = (m : ZMod n) * (k₀.val : ZMod n) * (a * s + b * t) := by rw [hab]
        _ = (k₀.val : ZMod n) * a * ((m : ZMod n) * s) +
              b * ((m : ZMod n) * (k₀.val : ZMod n) * t) := by ring
        _ = 0 := by rw [hms, hmk_t, mul_zero, mul_zero, add_zero]
    have hdvd : n ∣ m * k₀.val := (ZMod.natCast_eq_zero_iff _ _).mp hmk_1
    have hlt : m * k₀.val < m * d := Nat.mul_lt_mul_of_pos_left k₀.isLt hm_pos
    rw [hmd] at hlt
    have hmul0 : m * k₀.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (Nat.mul_eq_zero.mp hmul0).resolve_left (by omega)
  set q : ZMod m := (j₀.val : ZMod m)
  have hq_val : q.val = j₀.val := ZMod.val_natCast_of_lt j₀.isLt
  have hqt : (d : ZMod n) * t = (q.val : ZMod n) * s := by
    dsimp only [φ] at hk₀j₀
    rw [hk₀0, Nat.cast_zero, zero_mul, zero_add] at hk₀j₀
    rw [hq_val, hk₀j₀]
  let toDihedral : BrickHamiltonian.BrickVertex d m → DihedralGroup n := fun (k, j, b) =>
    let x := (k.val : ZMod n) * t + (j.val : ZMod n) * s
    if b then r (-x) else sr (c 0 + x)
  have htoDihedral_inj : Function.Injective toDihedral := by
    intro ⟨k₁, j₁, b₁⟩ ⟨k₂, j₂, b₂⟩ heq
    cases b₁ <;> cases b₂
    · simp only [toDihedral, ↓reduceIte, Bool.false_eq_true, sr.injEq] at heq
      have heq' : (k₁.val : ZMod n) * t + (j₁.val : ZMod n) * s =
          (k₂.val : ZMod n) * t + (j₂.val : ZMod n) * s := by linear_combination heq
      obtain ⟨hk, hj⟩ := ring_inj_brick hmd hst k₁.isLt k₂.isLt (ZMod.val_lt j₁)
        (ZMod.val_lt j₂) heq'
      exact Prod.ext (Fin.ext hk) (Prod.ext (ZMod.val_injective m hj) rfl)
    · simp [toDihedral] at heq
    · simp [toDihedral] at heq
    · simp only [toDihedral, ↓reduceIte, r.injEq] at heq
      have heq' : (k₁.val : ZMod n) * t + (j₁.val : ZMod n) * s =
          (k₂.val : ZMod n) * t + (j₂.val : ZMod n) * s := by linear_combination -heq
      obtain ⟨hk, hj⟩ := ring_inj_brick hmd hst k₁.isLt k₂.isLt (ZMod.val_lt j₁)
        (ZMod.val_lt j₂) heq'
      exact Prod.ext (Fin.ext hk) (Prod.ext (ZMod.val_injective m hj) rfl)
  have hzadd_mul_s : ∀ x y : ZMod m, (((x + y).val : ℕ) : ZMod n) * s =
      (x.val : ZMod n) * s + (y.val : ZMod n) * s := by
    intro x y
    have hdiv := Nat.div_add_mod (x.val + y.val) m
    have hval : (x + y).val = (x.val + y.val) % m := ZMod.val_add x y
    have hnat : ((x + y).val : ZMod n) + (((x.val + y.val) / m : ℕ) : ZMod n) * (m : ZMod n) =
        (x.val : ZMod n) + (y.val : ZMod n) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, hval, add_comm, mul_comm, hdiv, Nat.cast_add]
    calc (((x + y).val : ℕ) : ZMod n) * s
        = ((x.val : ZMod n) + (y.val : ZMod n) -
            (((x.val + y.val) / m : ℕ) : ZMod n) * (m : ZMod n)) * s := by
          rw [show ((x + y).val : ZMod n) = (x.val : ZMod n) + (y.val : ZMod n) -
            (((x.val + y.val) / m : ℕ) : ZMod n) * (m : ZMod n) by linear_combination hnat]
      _ = (x.val : ZMod n) * s + (y.val : ZMod n) * s := by
          linear_combination -(((x.val + y.val) / m : ℕ) : ZMod n) * hms
  have h1_mul_s : ((1 : ZMod m).val : ZMod n) * s = s := by
    by_cases hm1 : m = 1
    · have hs0 : s = 0 := by simpa [hm1] using hms
      have h10 : (1 : ZMod m) = 0 := by
        have : Subsingleton (ZMod m) := by rw [hm1]; infer_instance
        exact Subsingleton.elim 1 0
      rw [h10, ZMod.val_zero, Nat.cast_zero, zero_mul, hs0]
    · have hgt : 1 < m := by omega
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt, Nat.cast_one, one_mul]
  have hstep : ∀ (v : BrickHamiltonian.BrickVertex d m) (i : Fin 3),
      toDihedral (BrickHamiltonian.brickStep d m q v i) = toDihedral v * sr (c i) := by
    intro ⟨k, j, b⟩ i
    have hj_add : (((j + 1 : ZMod m).val : ℕ) : ZMod n) * s = (j.val : ZMod n) * s + s := by
      rw [hzadd_mul_s j 1, h1_mul_s]
    have hj_sub : (((j - 1 : ZMod m).val : ℕ) : ZMod n) * s = (j.val : ZMod n) * s - s := by
      have h := hzadd_mul_s (j - 1) 1
      rw [show j - 1 + 1 = j by ring, h1_mul_s] at h
      linear_combination -h
    have hj_q : (((j + q : ZMod m).val : ℕ) : ZMod n) * s =
        (j.val : ZMod n) * s + (q.val : ZMod n) * s := hzadd_mul_s j q
    have hj_sub_q : (((j - q : ZMod m).val : ℕ) : ZMod n) * s =
        (j.val : ZMod n) * s - (q.val : ZMod n) * s := by
      have h := hzadd_mul_s (j - q) q
      rw [show j - q + q = j by ring] at h
      linear_combination -h
    have hc1 : c 1 = c 0 + s := by dsimp [s]; ring
    have hc2 : c 2 = c 0 + t := by dsimp [t]; ring
    fin_cases i
    · cases b
      · simp [toDihedral, BrickHamiltonian.brickStep]
      · simp [toDihedral, BrickHamiltonian.brickStep]; ring
    · change toDihedral (BrickHamiltonian.brickStep d m q (k, j, b) 1) =
        toDihedral (k, j, b) * sr (c 1)
      cases b
      · dsimp only [toDihedral, BrickHamiltonian.brickStep]
        simp only [hj_sub, ↓reduceIte, Bool.false_eq_true, sr_mul_sr, r.injEq]
        rw [hc1]; ring
      · dsimp only [toDihedral, BrickHamiltonian.brickStep]
        simp only [hj_add, ↓reduceIte, Bool.false_eq_true, r_mul_sr, sr.injEq]
        rw [hc1]; ring
    · change toDihedral (BrickHamiltonian.brickStep d m q (k, j, b) 2) =
        toDihedral (k, j, b) * sr (c 2)
      cases b
      · by_cases hk : 0 < k.val
        · dsimp only [toDihedral, BrickHamiltonian.brickStep]
          simp only [hk, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, sr_mul_sr, r.injEq]
          rw [Nat.cast_sub hk, Nat.cast_one, hc2]; ring
        · have hk0 : k.val = 0 := by omega
          dsimp only [toDihedral, BrickHamiltonian.brickStep]
          simp only [hk0, lt_irrefl, ↓reduceDIte, hj_sub_q, ↓reduceIte, Bool.false_eq_true,
            sr_mul_sr, r.injEq, Nat.cast_zero, zero_mul, zero_add]
          rw [← hqt, Nat.cast_sub hd_pos, Nat.cast_one, hc2]; ring
      · by_cases hk : k.val + 1 < d
        · dsimp only [toDihedral, BrickHamiltonian.brickStep]
          simp only [hk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, r_mul_sr, sr.injEq,
            Nat.cast_add, Nat.cast_one]
          rw [hc2]; ring
        · have hkd : k.val + 1 = d := by omega
          have hkd' : (k.val : ZMod n) + 1 = (d : ZMod n) := by
            rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, hkd]
          dsimp only [toDihedral, BrickHamiltonian.brickStep]
          simp only [hk, ↓reduceDIte, hj_q, Bool.false_eq_true, ↓reduceIte, r_mul_sr, sr.injEq,
            Nat.cast_zero, zero_mul, zero_add]
          rw [← hqt, hc2]
          linear_combination -hkd' * t
  obtain ⟨C⟩ := BrickHamiltonian.exists_brickCycle d m q
  let L : List (DihedralGroup n) := C.entries.map fun e => toDihedral e.1
  refine isHamiltonian_of_cyclicList L ?_ ?_ ?_ ?_
  · rw [show L = (C.entries.map Prod.fst).map toDihedral by simp [L, List.map_map]]
    exact C.nodup.map htoDihedral_inj
  · rw [List.length_map, C.length_eq, DihedralGroup.card]
    calc 2 * d * m = 2 * (m * d) := by ring
      _ = 2 * n := by rw [hmd]
  · rw [List.length_map, C.length_eq]
    calc 3 ≤ 2 * 2 := by omega
      _ ≤ 2 * n := by omega
      _ = 2 * (m * d) := by rw [hmd]
      _ = 2 * d * m := by ring
  · intro p hp
    obtain ⟨idx, hidx, rfl⟩ := BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mp hp
    simp only [L, List.length_map] at hidx
    have hlen_pos : 0 < C.entries.length := Nat.zero_lt_of_lt hidx
    simp only [L, List.length_map, List.getElem_map]
    set e := C.entries[idx]
    have hchain := C.chain _ (BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mpr ⟨idx, hidx, rfl⟩)
    dsimp only at hchain
    rw [hchain, hstep]
    have hne : toDihedral e.1 ≠ toDihedral e.1 * sr (c e.2) := by
      rw [← hstep]
      intro heq
      have hveq : e.1 = BrickHamiltonian.brickStep d m q e.1 e.2 := htoDihedral_inj heq
      have hb : e.1.2.2 = (BrickHamiltonian.brickStep d m q e.1 e.2).2.2 :=
        congrArg (Prod.snd ∘ Prod.snd) hveq
      rw [BrickHamiltonian.brickStep_snd_snd] at hb
      cases he : e.1.2.2 <;> simp [he] at hb
    rw [mulCayley_adj']
    refine ⟨hne, sr (c e.2), ?_, Or.inl rfl⟩
    rcases (show e.2 = 0 ∨ e.2 = 1 ∨ e.2 = 2 by
      rcases e.2 with ⟨k, hk⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp) with h | h | h <;>
      simp [h]
end ThreeReflections
end DihedralHamiltonian
end
section
namespace DihedralGroup
variable {n : ℕ} [NeZero n]
theorem closure_three_reflections (c : Fin 3 → ZMod n)
    (h : ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1) :
    Subgroup.closure ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n)) = ⊤ := by
  set T := Subgroup.closure ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n))
  let K : AddSubgroup (ZMod n) :=
    { carrier := {d | r d ∈ T}
      add_mem' := fun {a b} ha hb => by
        show r (a + b) ∈ T
        rw [← r_mul_r]; exact T.mul_mem ha hb
      zero_mem' := by show r 0 ∈ T; rw [← one_def]; exact T.one_mem
      neg_mem' := fun {a} ha => by
        show r (-a) ∈ T
        rw [← inv_r]; exact T.inv_mem ha }
  have h0 : sr (c 0) ∈ T := Subgroup.subset_closure (by simp)
  have hd : ∀ i, c i - c 0 ∈ K := fun i => by
    show r (c i - c 0) ∈ T
    rw [← sr_mul_sr]
    exact T.mul_mem h0 (Subgroup.subset_closure (by fin_cases i <;> simp))
  have hmul : ∀ (a : ZMod n) {d}, d ∈ K → a * d ∈ K := fun a d hd => by
    rw [← ZMod.natCast_zmod_val a, ← nsmul_eq_mul]; exact K.nsmul_mem hd _
  have hall : ∀ k : ZMod n, k ∈ K := fun k => by
    obtain ⟨a, b, hab⟩ := h
    simpa [hab] using hmul k (K.add_mem (hmul a (hd 1)) (hmul b (hd 2)))
  rw [eq_top_iff]
  rintro (k | k) -
  · exact hall k
  · have : r (c 0 - k) * sr (c 0) = sr k := by simp
    rw [← this]; exact T.mul_mem (hall _) h0
end DihedralGroup
namespace SimpleGraph
variable {n : ℕ}
theorem cyclicHaar_mono {S T : Set (ZMod n)} (h : S ⊆ T) : cyclicHaar S ≤ cyclicHaar T := by
  rintro (x | x) (y | y) hadj
  · exact hadj
  · exact h hadj
  · exact h hadj
  · exact hadj
namespace CyclicHaar
open DihedralGroup
def isoMulCayley (S : Set (ZMod n)) :
    cyclicHaar S ≃g mulCayley (sr '' S : Set (DihedralGroup n)) where
  toFun
    | .inl x => r (-x)
    | .inr y => sr y
  invFun
    | r x => .inl (-x)
    | sr y => .inr y
  left_inv := by rintro (x | x) <;> simp
  right_inv := by rintro (x | x) <;> simp
  map_rel_iff' := by
    have key : ∀ x y : ZMod n,
        (mulCayley (sr '' S : Set (DihedralGroup n))).Adj (r (-x)) (sr y) ↔ y - x ∈ S := by
      intro x y
      simp only [mulCayley_adj', ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        Set.exists_mem_image, r_mul_sr, sr_mul_sr, sr.injEq, r.injEq]
      constructor
      · rintro ⟨s, hs, h | h⟩
        · rwa [← h, sub_neg_eq_add, add_sub_cancel_right]
        · rwa [show y - x = s by linear_combination h]
      · exact fun h => ⟨_, h, .inl (by ring)⟩
    rintro (x | x) (y | y)
    · simp [cyclicHaar, mulCayley_adj']
    · exact key x y
    · exact (adj_comm _ _ _).trans (key y x)
    · simp [cyclicHaar, mulCayley_adj']
end CyclicHaar
open CyclicHaar DihedralGroup
variable [NeZero n]
theorem isHamiltonian_cyclicHaar_of_combination (hn : 2 ≤ n) {S : Set (ZMod n)} {x y z : ZMod n}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hcomb : ∃ a b : ZMod n, a * (y - x) + b * (z - x) = 1) : (cyclicHaar S).IsHamiltonian := by
  have hC := isHamiltonian_mulCayley_three_reflections hn ![x, y, z]
    (closure_three_reflections ![x, y, z] hcomb)
  have himg : (sr '' {x, y, z} : Set (DihedralGroup n)) = {sr x, sr y, sr z} := by
    simp [Set.image_insert_eq]
  have hT : (cyclicHaar {x, y, z}).IsHamiltonian := by
    obtain ⟨u, w, hw⟩ := hC (by rw [DihedralGroup.card]; omega)
    have e := (isoMulCayley {x, y, z}).symm
    rw [himg] at e
    exact (hw.map (f := e.toHom) e.bijective).isHamiltonian
  exact hT.mono (cyclicHaar_mono (by simp [Set.insert_subset_iff, hx, hy, hz]))
end SimpleGraph
end
section
variable {A : Type*} [AddCommGroup A]
namespace HaarPath
def diffSpan (S : Set A) : AddSubgroup A :=
  AddSubgroup.closure {d | ∃ x ∈ S, ∃ y ∈ S, d = x - y}
theorem sub_mem_diffSpan {S : Set A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) : x - y ∈ diffSpan S :=
  AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩
theorem diffSpan_le {S : Set A} {B : AddSubgroup A} {r : A} (h : ∀ x ∈ S, x - r ∈ B) :
    diffSpan S ≤ B := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simpa using B.sub_mem (h x hx) (h y hy)
theorem diffSpan_mono {S T : Set A} (h : S ⊆ T) : diffSpan S ≤ diffSpan T :=
  AddSubgroup.closure_mono fun _ ⟨x, hx, y, hy, e⟩ => ⟨x, h hx, y, h hy, e⟩
def IsMinimal (S : Set A) : Prop := ∀ t ∈ S, diffSpan (S \ {t}) ≠ diffSpan S
theorem diffSpan_eq_sup {S : Set A} {t r : A} (ht : t ∈ S) (hr : r ∈ S \ {t}) :
    diffSpan S = diffSpan (S \ {t}) ⊔ AddSubgroup.zmultiples (t - r) := by
  refine le_antisymm (diffSpan_le (r := r) fun x hx => ?_)
    (sup_le (diffSpan_mono Set.sdiff_subset) ?_)
  · rcases eq_or_ne x t with rfl | hxt
    · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
    · exact AddSubgroup.mem_sup_left (sub_mem_diffSpan ⟨hx, hxt⟩ hr)
  · rw [AddSubgroup.zmultiples_le]
    exact sub_mem_diffSpan ht hr.1
theorem sub_notMem_of_isMinimal {S : Set A} (hS : IsMinimal S) {t r : A} (ht : t ∈ S)
    (hr : r ∈ S \ {t}) : t - r ∉ diffSpan (S \ {t}) := fun h => hS t ht <| by
  rw [diffSpan_eq_sup ht hr, eq_comm, sup_eq_left, AddSubgroup.zmultiples_le]
  exact h
omit [AddCommGroup A] in
private theorem ncard_pair_le (x y : A) : ({x, y} : Set A).ncard ≤ 2 :=
  (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
theorem IsMinimal.sdiff {S : Set A} (hS : IsMinimal S) (h4 : 4 ≤ S.ncard) (t : A) :
    IsMinimal (S \ {t}) := by
  intro u hu h
  obtain ⟨v, hv, hvn⟩ : ∃ v ∈ S, v ∉ ({t, u} : Set A) := by
    refine Set.exists_mem_notMem_of_ncard_lt_ncard ?_
    exact (ncard_pair_le t u).trans_lt (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvn
  refine sub_notMem_of_isMinimal hS hu.1 (r := v) ⟨hv, hvn.2⟩ ?_
  have h1 : u - v ∈ diffSpan (S \ {t}) := sub_mem_diffSpan hu ⟨hv, hvn.1⟩
  rw [← h] at h1
  exact diffSpan_mono (Set.sdiff_subset_sdiff_left Set.sdiff_subset) h1
section Finite
variable [Finite A]
theorem add_mem_ends_of_le {S : Set A} {t r : A} {l : ℕ} (ht : t ∈ S) (hr : r ∈ S \ {t})
    (hne : (ends (S \ {t}) (diffSpan (S \ {t}))).Nonempty)
    (hf : Folds (ends (S \ {t}) (diffSpan (S \ {t}))) (diffSpan (S \ {t})) r l)
    (hl : l ≤ addOrderOf (QuotientAddGroup.mk (s := diffSpan (S \ {t})) (t - r)))
    {x : A} (hx : x - t ∈ diffSpan (S \ {t})) : x ∈ ends S (diffSpan S) := by
  classical
  set B := diffSpan (S \ {t}) with hB
  set q : A ⧸ B := QuotientAddGroup.mk (t - r) with hq
  have key : ∀ i : ℕ, addOrderOf q ∣ i ↔ i • (t - r) ∈ B :=
    QuotientAddGroup.addOrderOf_mk_dvd_iff_nsmul_mem B (t - r)
  refine mem_ends_of_folds (m := addOrderOf q) (fun s hs => sub_mem_diffSpan hs hr) ht
    Set.sdiff_subset (addOrderOf_pos q) ((key _).1 dvd_rfl)
    (fun i h0 h1 h => ?_) (fun z => ?_) hne hf hl hx
  · exact absurd (Nat.le_of_dvd h0 ((key i).2 h)) (by omega)
  · have h1 : z ∈ diffSpan S ↔ -(QuotientAddGroup.mk z : A ⧸ B) ∈ AddSubgroup.zmultiples q := by
      rw [neg_mem_iff, diffSpan_eq_sup ht hr, ← hB, AddSubgroup.mem_sup]
      constructor
      · rintro ⟨b, hb, c, hc, rfl⟩
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hc
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff b).2 hb, zero_add,
          QuotientAddGroup.mk_zsmul]
        exact AddSubgroup.zsmul_mem_zmultiples _ _
      · intro h
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
        refine ⟨z - k • (t - r), ?_, _, AddSubgroup.zsmul_mem_zmultiples _ k, by abel⟩
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul,
          ← hq, hk, sub_self]
    rw [h1, mem_zmultiples_iff_mem_range_addOrderOf]
    simp only [Finset.mem_image, Finset.mem_range]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, ← hq,
      add_comm, add_eq_zero_iff_eq_neg]
def CubicFolds (A : Type*) [AddCommGroup A] (l : ℕ) : Prop :=
  ∀ S : Set A, S.ncard = 3 → IsMinimal S → ∀ r ∈ S,
    (ends S (diffSpan S)).Nonempty ∧ Folds (ends S (diffSpan S)) (diffSpan S) r l
noncomputable def steps (S : Set A) (t r : A) : ℕ :=
  addOrderOf (QuotientAddGroup.mk (s := diffSpan (S \ {t})) (t - r))
omit [Finite A] in
theorem steps_dvd_card (S : Set A) (t r : A) : steps S t r ∣ Nat.card A :=
  (addOrderOf_dvd_natCard _).trans (AddSubgroup.card_quotient_dvd_card _)
omit [Finite A] in
theorem steps_congr {S : Set A} {t r r' : A} (hr : r ∈ S \ {t}) (hr' : r' ∈ S \ {t}) :
    steps S t r = steps S t r' := by
  unfold steps
  congr 1
  rw [QuotientAddGroup.eq]
  simpa using sub_mem_diffSpan hr hr'
theorem one_lt_steps {S : Set A} (hS : IsMinimal S) {t r : A} (ht : t ∈ S) (hr : r ∈ S \ {t}) :
    1 < steps S t r := by
  have h1 : steps S t r ≠ 1 := fun h => sub_notMem_of_isMinimal hS ht hr
    ((QuotientAddGroup.eq_zero_iff _).1 (AddMonoid.addOrderOf_eq_one_iff.1 h))
  have h2 : 0 < steps S t r := addOrderOf_pos _
  omega
omit [Finite A] in
theorem diffSpan_le_sup {S : Set A} {u v w : A} (huv : u ≠ v) (hw : w ∈ S) (hwu : w ≠ u)
    (hwv : w ≠ v) : diffSpan S ≤ diffSpan (S \ {u}) ⊔ diffSpan (S \ {v}) := by
  refine diffSpan_le (r := w) fun z hz => ?_
  rcases eq_or_ne z u with rfl | hzu
  · exact AddSubgroup.mem_sup_right (sub_mem_diffSpan ⟨hz, huv⟩ ⟨hw, hwv⟩)
  · exact AddSubgroup.mem_sup_left (sub_mem_diffSpan ⟨hz, hzu⟩ ⟨hw, hwu⟩)
omit [Finite A] in
theorem coprime_steps [IsAddCyclic A] {S : Set A} {u v w : A} (huv : u ≠ v) (hu : u ∈ S)
    (hv : v ∈ S) (hw : w ∈ S) (hwu : w ≠ u) (hwv : w ≠ v) :
    (steps S u w).Coprime (steps S v w) := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := diffSpan S)
  have key : ∀ t ∈ S, w ≠ t → ∀ x ∈ diffSpan (S \ {t}), ∃ k : ℤ, k • (g : A) = x ∧
      (steps S t w : ℤ) ∣ k := by
    intro t ht hwt x hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      (hg ⟨x, diffSpan_mono Set.sdiff_subset hx⟩)
    have hk' : k • (g : A) = x := congrArg Subtype.val hk
    refine ⟨k, hk', ?_⟩
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨t - w, sub_mem_diffSpan ht hw⟩)
    have hc' : c • (g : A) = t - w := congrArg Subtype.val hc
    have hgm : (g : A) ∈ diffSpan (S \ {t}) ⊔ AddSubgroup.zmultiples (t - w) := by
      rw [← diffSpan_eq_sup ht ⟨hw, hwt⟩]; exact g.2
    obtain ⟨b, hb, d, hd, hbd⟩ := AddSubgroup.mem_sup.1 hgm
    obtain ⟨e, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hd
    have hq : (QuotientAddGroup.mk (g : A) : A ⧸ diffSpan (S \ {t})) =
        e • QuotientAddGroup.mk (t - w) := by
      rw [← hbd, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff b).2 hb, zero_add,
        QuotientAddGroup.mk_zsmul]
    have hq' : (QuotientAddGroup.mk (t - w) : A ⧸ diffSpan (S \ {t})) =
        c • QuotientAddGroup.mk (g : A) := by rw [← hc', QuotientAddGroup.mk_zsmul]
    have h0 : k • (QuotientAddGroup.mk (g : A) : A ⧸ diffSpan (S \ {t})) = 0 := by
      rw [← QuotientAddGroup.mk_zsmul, hk', (QuotientAddGroup.eq_zero_iff x).2 hx]
    refine addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_
    rw [hq', smul_smul, mul_comm, ← smul_smul, h0, smul_zero]
  obtain ⟨b, hb, c, hc, hbc⟩ := AddSubgroup.mem_sup.1 (diffSpan_le_sup huv hw hwu hwv g.2)
  obtain ⟨i, rfl, hi⟩ := key u hu hwu b hb
  obtain ⟨j, rfl, hj⟩ := key v hv hwv c hc
  obtain ⟨k, hk, hk'⟩ := key u hu hwu 0 (AddSubgroup.zero_mem _)
  have h1 : (i + j - 1) • (g : A) = 0 := by rw [sub_smul, add_smul, one_smul, hbc, sub_self]
  have hdvd : (steps S u w : ℤ) ∣ i + j - 1 := by
    have hgu : (QuotientAddGroup.mk (g : A) : A ⧸ diffSpan (S \ {u})) ∈
        AddSubgroup.zmultiples (QuotientAddGroup.mk (g : A)) := AddSubgroup.mem_zmultiples _
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨u - w, sub_mem_diffSpan hu hw⟩)
    have hc' : c • (g : A) = u - w := congrArg Subtype.val hc
    refine addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_
    rw [← hc', QuotientAddGroup.mk_zsmul, smul_smul, mul_comm, ← smul_smul,
      ← QuotientAddGroup.mk_zsmul, h1, QuotientAddGroup.mk_zero, smul_zero]
  rw [← Nat.isCoprime_iff_coprime]
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hy⟩ := hj
  obtain ⟨z, hz⟩ := hdvd
  exact ⟨x - z, y, by linear_combination hz - hx - hy⟩
def EnoughSteps (n l : ℕ) : Prop := ∀ a b c : ℕ, a ∣ n → b ∣ n → c ∣ n → 1 < a → 1 < b → 1 < c →
  a.Coprime b → a.Coprime c → b.Coprime c → l ≤ a ∨ l ≤ b ∨ l ≤ c
theorem enoughSteps_five (n : ℕ) : EnoughSteps n 5 := by
  intro a b c _ _ _ ha hb hc hab hac hbc
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert hab hac hbc <;> decide
theorem exists_le_steps [IsAddCyclic A] {l : ℕ} (hl : EnoughSteps (Nat.card A) l) {S : Set A}
    (hS : IsMinimal S) (h4 : 4 ≤ S.ncard) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (∀ r ∈ S \ {u}, l ≤ steps S u r) ∧ ∀ r ∈ S \ {v}, l ≤ steps S v r := by
  have three : ∀ B : Set A, B ⊆ S → 3 ≤ B.ncard → ∃ u ∈ B, ∀ r ∈ S \ {u}, l ≤ steps S u r := by
    intro B hB h3
    obtain ⟨T, hT, hT3⟩ := Set.exists_subset_card_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.1 hT3
    obtain ⟨w, hw, hwn⟩ : ∃ w ∈ S, w ∉ ({a, b, c} : Set A) :=
      Set.exists_mem_notMem_of_ncard_lt_ncard (by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwn
    have ha := hB (hT (by simp : a ∈ ({a, b, c} : Set A)))
    have hb := hB (hT (by simp : b ∈ ({a, b, c} : Set A)))
    have hc := hB (hT (by simp : c ∈ ({a, b, c} : Set A)))
    have fin : ∀ t ∈ ({a, b, c} : Set A), w ≠ t → l ≤ steps S t w →
        ∃ u ∈ B, ∀ r ∈ S \ {u}, l ≤ steps S u r := fun t ht hwt h =>
      ⟨t, hT ht, fun r hr => (steps_congr ⟨hw, hwt⟩ hr) ▸ h⟩
    rcases hl _ _ _ (steps_dvd_card S a w) (steps_dvd_card S b w) (steps_dvd_card S c w)
      (one_lt_steps hS ha ⟨hw, hwn.1⟩) (one_lt_steps hS hb ⟨hw, hwn.2.1⟩)
      (one_lt_steps hS hc ⟨hw, hwn.2.2⟩) (coprime_steps hab ha hb hw hwn.1 hwn.2.1)
      (coprime_steps hac ha hc hw hwn.1 hwn.2.2) (coprime_steps hbc hb hc hw hwn.2.1 hwn.2.2)
      with h | h | h
    · exact fin a (by simp) hwn.1 h
    · exact fin b (by simp) hwn.2.1 h
    · exact fin c (by simp) hwn.2.2 h
  obtain ⟨u, hu, hu'⟩ := three S subset_rfl (by omega)
  obtain ⟨v, hv, hv'⟩ := three (S \ {u}) Set.sdiff_subset
    (by rw [Set.ncard_sdiff_singleton_of_mem hu]; omega)
  exact ⟨u, hu, v, hv.1, fun h => hv.2 h.symm, hu', hv'⟩
theorem mem_ends_of_cubicFolds [IsAddCyclic A] {l : ℕ} (hl : EnoughSteps (Nat.card A) l)
    (h3 : CubicFolds A l) :
    ∀ k, ∀ S : Set A, S.ncard = k + 4 → IsMinimal S → ∀ t ∈ S, (∀ r ∈ S \ {t}, l ≤ steps S t r) →
      ∀ x, x - t ∈ diffSpan (S \ {t}) → x ∈ ends S (diffSpan S) := by
  intro k
  induction k with
  | zero =>
    intro S hc hS t ht htl x hx
    have hc' : (S \ {t}).ncard = 3 := by rw [Set.ncard_sdiff_singleton_of_mem ht, hc]
    obtain ⟨r, hr⟩ : (S \ {t}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨hne, hf⟩ := h3 _ hc' (hS.sdiff (by omega) t) r hr
    exact add_mem_ends_of_le ht hr hne hf (htl r hr) hx
  | succ k ih =>
    intro S hc hS t ht _ x hx
    have hc' : (S \ {t}).ncard = k + 4 := by rw [Set.ncard_sdiff_singleton_of_mem ht, hc]; rfl
    have hS' := hS.sdiff (by omega) t
    obtain ⟨u, hu, v, hv, huv, hul, hvl⟩ := exists_le_steps hl hS' (by omega)
    have hU := ih _ hc' hS' u hu hul
    have hV := ih _ hc' hS' v hv hvl
    refine add_mem_ends_of_le ht hu (l := 2) ⟨u, hU u (by simp)⟩ (fun y hy => ?_)
      (one_lt_steps hS ht hu) hx
    obtain ⟨w, hw, hwn⟩ : ∃ w ∈ S \ {t}, w ∉ ({u, v} : Set A) :=
      Set.exists_mem_notMem_of_ncard_lt_ncard ((ncard_pair_le u v).trans_lt (by omega))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwn
    have hy' : y - u - v ∈ diffSpan (S \ {t}) := by
      have := AddSubgroup.add_mem _ hy (sub_mem_diffSpan hu hv)
      rwa [show y - 2 • u + (u - v) = y - u - v by rw [two_smul]; abel] at this
    obtain ⟨b, hb, c, hc, hbc⟩ :=
      AddSubgroup.mem_sup.1 (diffSpan_le_sup huv hw hwn.1 hwn.2 hy')
    refine ⟨[u + b, v + c], rfl, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hU _ (by simpa using hb), hV _ (by simpa using hc)⟩
    · rw [List.sum_cons, List.sum_singleton, show u + b + (v + c) = b + c + u + v by abel, hbc]
      abel
theorem exists_isMinimal (S : Set A) : ∃ T ⊆ S, diffSpan T = diffSpan S ∧ IsMinimal T := by
  induction h : S.ncard using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hS : IsMinimal S
    · exact ⟨S, subset_rfl, rfl, hS⟩
    · simp only [IsMinimal, not_forall, not_not] at hS
      obtain ⟨t, ht, he⟩ := hS
      obtain ⟨T, hT, h1, h2⟩ := ih _ (h ▸ Set.ncard_sdiff_singleton_lt_of_mem ht) (S \ {t}) rfl
      exact ⟨T, hT.trans Set.sdiff_subset, h1.trans he, h2⟩
end Finite
theorem diffSpan_eq_top {n : ℕ} {S : Set (ZMod n)} (h : (SimpleGraph.cyclicHaar S).Connected)
    {r : ZMod n} (hr : r ∈ S) : diffSpan S = ⊤ := by
  let f : ZMod n ⊕ ZMod n → ZMod n := Sum.elim id fun y => y - r
  have hadj : ∀ u v, (SimpleGraph.cyclicHaar S).Adj u v → f v - f u ∈ diffSpan S := by
    rintro (a | a) (b | b) h
    · exact h.elim
    · have := sub_mem_diffSpan (S := S) h hr
      simpa [f, sub_right_comm] using this
    · have := sub_mem_diffSpan (S := S) hr h
      rwa [show r - (a - b) = f (.inl b) - f (.inr a) by simp [f]; abel] at this
    · exact h.elim
  refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
  have := (h.preconnected (.inl x) (.inl 0)).apply_eq_apply (f := fun u => (f u : ZMod n ⧸ diffSpan S))
    fun u v h => QuotientAddGroup.eq_iff_sub_mem.2 (hadj _ _ h.symm)
  simpa [f] using QuotientAddGroup.eq_iff_sub_mem.1 this
end HaarPath
namespace SimpleGraph
open HaarPath
theorem exists_combination_of_diffSpan {n : ℕ} {x y z : ZMod n}
    (h : diffSpan ({x, y, z} : Set (ZMod n)) = ⊤) :
    ∃ a b : ZMod n, a * (y - x) + b * (z - x) = 1 := by
  let K : AddSubgroup (ZMod n) := (Ideal.span {y - x, z - x}).toAddSubgroup
  have h1 : diffSpan ({x, y, z} : Set (ZMod n)) ≤ K := diffSpan_le (r := x) (by
    rintro w (rfl | rfl | rfl)
    · simp [K]
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp))
  have : (1 : ZMod n) ∈ Ideal.span {y - x, z - x} := h1 (h ▸ AddSubgroup.mem_top _)
  exact Ideal.mem_span_pair.1 this
theorem isHamiltonian_cyclicHaar_of_folds {n : ℕ} [NeZero n] (hn : 2 ≤ n) {l : ℕ}
    (hl : EnoughSteps n l) (h3 : CubicFolds (ZMod n) l) {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected) :
    (cyclicHaar S).IsHamiltonian := by
  have : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨r, hr⟩ : S.Nonempty := by
    by_contra h
    obtain rfl := Set.not_nonempty_iff_eq_empty.1 h
    exact zero_ne_one (Sum.inl_injective ((hconn.preconnected (.inl 0) (.inl 1)).apply_eq_apply (f := id)
      (by rintro (a | a) (b | b) h <;> exact h.elim)))
  obtain ⟨T, hTS, hT, hmin⟩ := exists_isMinimal S
  rw [diffSpan_eq_top hconn hr] at hT
  have small : ∀ x y z, T = {x, y, z} → (cyclicHaar S).IsHamiltonian := by
    rintro x y z rfl
    exact isHamiltonian_cyclicHaar_of_combination hn (hTS (by simp)) (hTS (by simp))
      (hTS (by simp)) (exists_combination_of_diffSpan hT)
  rcases Nat.lt_or_ge T.ncard 4 with h4 | h4
  · interval_cases hc : T.ncard
    · obtain rfl := (Set.ncard_eq_zero (Set.toFinite _)).1 hc
      have h0 : diffSpan (∅ : Set (ZMod n)) = ⊥ := by simp [diffSpan]
      exact absurd (h0.symm.trans hT) bot_ne_top
    · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.1 hc
      exact small x x x (by simp)
    · obtain ⟨x, y, -, rfl⟩ := Set.ncard_eq_two.1 hc
      exact small x y y (by simp)
    · obtain ⟨x, y, z, -, -, -, rfl⟩ := Set.ncard_eq_three.1 hc
      exact small x y z rfl
  · have hl' : EnoughSteps (Nat.card (ZMod n)) l := by rwa [Nat.card_zmod]
    obtain ⟨t, ht, -, -, -, htl, -⟩ := exists_le_steps hl' hmin h4
    have := mem_ends_of_cubicFolds hl' h3 (T.ncard - 4) T (by omega) hmin t ht htl t (by simp)
    rw [hT] at this
    exact HaarPath.isHamiltonian_cyclicHaar hn (hTS ht) (ends_mono hTS this)
end SimpleGraph
end
section
theorem exists_add_of_lt_two_mul_ncard {m : ℕ} [NeZero m] {F : Set (Fin m)} (hF : m < 2 * F.ncard)
    (x : Fin m) : ∃ a ∈ F, ∃ b ∈ F, a + b = x := by
  by_contra! h
  have hd : Disjoint F ((fun b => x - b) '' F) := Set.disjoint_left.2 fun a ha ⟨b, hb, e⟩ =>
    h a ha b hb (by simp only at e; rw [← e, sub_add_cancel])
  have h1 := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ sub_right_injective] at h1
  have h2 := Set.ncard_le_ncard (Set.subset_univ (F ∪ (fun b => x - b) '' F)) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_fin] at h2
  omega
namespace HaarPath
variable {A : Type*} [AddCommGroup A] [Finite A]
omit [Finite A] in
theorem card_diffSpan {S : Set A} {t r : A} (ht : t ∈ S) (hr : r ∈ S \ {t}) :
    Nat.card (diffSpan S) = Nat.card (diffSpan (S \ {t})) * steps S t r := by
  set B := diffSpan (S \ {t}) with hB
  have hle : B ≤ diffSpan S := diffSpan_mono Set.sdiff_subset
  let f : diffSpan S →+ A ⧸ B := (QuotientAddGroup.mk' B).comp (diffSpan S).subtype
  have hker : f.ker = B.addSubgroupOf (diffSpan S) := by
    ext x
    simp [f, AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  have hrange : f.range = AddSubgroup.zmultiples (QuotientAddGroup.mk (t - r) : A ⧸ B) := by
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype, diffSpan_eq_sup ht hr, ← hB,
      AddSubgroup.map_sup, AddMonoidHom.map_zmultiples, QuotientAddGroup.map_mk'_self, bot_sup_eq]
    rfl
  rw [← AddSubgroup.card_mul_index f.ker, AddSubgroup.index_ker, hrange, Nat.card_zmultiples, hker,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv]
  rfl
theorem exists_two_ends (H : HasManyCuts) {s t u : A} (hst : s ≠ t) (hus : u ≠ s) (hut : u ≠ t)
    (h2 : 2 < addOrderOf (s - t)) (h3 : 3 ≤ steps {s, t, u} u s) {x : A}
    (hx : x - 2 • u ∈ diffSpan (({s, t, u} : Set A) \ {u})) :
    ∃ a ∈ ends {s, t, u} (diffSpan {s, t, u}), ∃ b ∈ ends {s, t, u} (diffSpan {s, t, u}),
      a + b = x := by
  set S : Set A := {s, t, u} with hS
  have hSu : S \ {u} = {s, t} := by
    ext z
    simp only [hS, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hz⟩ <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨.inl rfl, hus.symm⟩
      · exact ⟨.inr (.inl rfl), hut.symm⟩
  have hs : s ∈ S := by simp [hS]
  have ht : t ∈ S := by simp [hS]
  have hu : u ∈ S := by simp [hS]
  have hsu : s ∈ S \ {u} := ⟨hs, hus.symm⟩
  have hB : diffSpan (S \ {u}) = AddSubgroup.zmultiples (s - t) := by
    refine le_antisymm (diffSpan_le (r := t) ?_) ?_
    · rw [hSu]
      rintro z (rfl | rfl)
      · exact AddSubgroup.mem_zmultiples _
      · rw [sub_self]; exact AddSubgroup.zero_mem _
    · rw [AddSubgroup.zmultiples_le]
      exact sub_mem_diffSpan hsu ⟨ht, hut.symm⟩
  set δ := s - t with hδ
  set m := addOrderOf δ with hm
  have : NeZero m := ⟨(addOrderOf_pos δ).ne'⟩
  set h := steps S u s with hh
  have hstep : ∀ i : ℕ, i • (u - s) ∈ AddSubgroup.zmultiples δ ↔
      i • (QuotientAddGroup.mk (u - s) : A ⧸ diffSpan (S \ {u})) = 0 := fun i => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hB]
  obtain ⟨α, hα⟩ : ∃ α : ℕ, α • δ = h • (u - s) := by
    have := (hstep h).2 (addOrderOf_nsmul_eq_zero _)
    rwa [← mem_multiples_iff_mem_zmultiples] at this
  have hcard : Nat.card (diffSpan S) = m * h := by
    rw [card_diffSpan hu hsu, hB, Nat.card_zmultiples]
  obtain ⟨k, hk, hF⟩ := H m h2 α
  have key : ∀ y ∈ cutEnds m (α + k), u + y.val • δ ∈ ends S (diffSpan S) := by
    rintro y ⟨j, hj, hy⟩
    obtain ⟨-, h1, h2⟩ := mem_ends_of_isCycleOn (S := S) (C := diffSpan S) hs ht hu rfl rfl rfl
      ((Nat.zero_lt_succ 2).trans_le h3) (fun i h0 h1 h' => absurd (addOrderOf_le_of_nsmul_eq_zero h0 ((hstep i).1 h'))
        (not_le.2 h1)) hα.symm (sub_mem_diffSpan hs ht) (sub_mem_diffSpan hu hs) hcard
      (hk.trans_le h3) hj
    rcases hy with rfl | rfl
    · exact h1
    · convert h2 using 2
      have := mod_addOrderOf_nsmul δ (j.val + 1)
      rw [← this, Fin.val_add, show ((1 : Fin m) : ℕ) = 1 % m from Fin.val_ofNat .., Nat.add_mod_mod]
  rw [hB, ← mem_multiples_iff_mem_zmultiples] at hx
  obtain ⟨e, he⟩ := hx
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_lt_two_mul_ncard hF (Fin.ofNat m e)
  refine ⟨_, key a ha, _, key b hb, ?_⟩
  have h1 : (a.val + b.val) • δ = e • δ := by
    have := congrArg Fin.val hab
    rw [Fin.val_add, Fin.val_ofNat] at this
    rw [← mod_addOrderOf_nsmul δ (a.val + b.val), ← mod_addOrderOf_nsmul δ e]
    exact congrArg (· • δ) this
  simp only at he
  rw [show u + a.val • δ + (u + b.val • δ) = (a.val + b.val) • δ + 2 • u by
    rw [add_smul, two_smul]; abel, h1, he, sub_add_cancel]
theorem exists_two_ends_of_isMinimal [IsAddCyclic A] (H : HasManyCuts) {S : Set A} {s t u : A}
    (hS : S = {s, t, u}) (hmin : IsMinimal S) (hst : s ≠ t) (hus : u ≠ s) (hut : u ≠ t)
    (h3 : 3 ≤ steps S u s) {x : A} (hx : x - 2 • u ∈ diffSpan (S \ {u})) :
    ∃ a ∈ ends S (diffSpan S), ∃ b ∈ ends S (diffSpan S), a + b = x := by
  have hs : s ∈ S := by simp [hS]
  have ht : t ∈ S := by simp [hS]
  have hu : u ∈ S := by simp [hS]
  refine hS ▸ exists_two_ends H hst hus hut ?_ (hS ▸ h3) (hS ▸ hx)
  have hB : Nat.card (diffSpan (S \ {u})) ∣ addOrderOf (s - t) := by
    rw [← Nat.card_zmultiples]
    refine AddSubgroup.card_dvd_of_le (diffSpan_le (r := t) ?_)
    rintro z ⟨hz, hzu⟩
    rw [hS] at hz
    rcases hz with rfl | rfl | rfl
    · exact AddSubgroup.mem_zmultiples _
    · rw [sub_self]; exact AddSubgroup.zero_mem _
    · exact absurd rfl hzu
  have dvd : ∀ {w z : A}, w ∈ S → z ∈ S → z ≠ w → z ≠ u → w ≠ u → steps S w z ∣ addOrderOf (s - t) := by
    intro w z hw hz hzw hzu hwu
    refine Dvd.dvd.trans ?_ hB
    refine (coprime_steps hwu hw hu hz hzw hzu).dvd_of_dvd_mul_right ?_
    rw [← card_diffSpan hu ⟨hz, hzu⟩, card_diffSpan hw ⟨hz, hzw⟩]
    exact Dvd.intro_left _ rfl
  have d1 := dvd hs ht hst.symm hut.symm hus.symm
  have d2 := dvd ht hs hst hus.symm hut.symm
  have c := coprime_steps hst hs ht hu hus hut
  rw [steps_congr (r := u) (r' := t) ⟨hu, hus⟩ ⟨ht, hst.symm⟩,
    steps_congr (r := u) (r' := s) ⟨hu, hut⟩ ⟨hs, hst⟩] at c
  have l1 := one_lt_steps hmin hs ⟨ht, hst.symm⟩
  have l2 := one_lt_steps hmin ht ⟨hs, hst⟩
  have := (c.mul_dvd_of_dvd_of_dvd d1 d2)
  have := Nat.le_of_dvd (addOrderOf_pos _) this
  nlinarith
theorem cubicFolds_four [IsAddCyclic A] (H : HasManyCuts) : CubicFolds A 4 := by
  intro S hc hmin r hr
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Set.ncard_eq_three.1 hc
  have ha : a ∈ S := by simp [hS]
  have hb : b ∈ S := by simp [hS]
  have hc : c ∈ S := by simp [hS]
  let Two : A → Prop := fun u => ∀ x, x - 2 • u ∈ diffSpan (S \ {u}) →
    ∃ a ∈ ends S (diffSpan S), ∃ b ∈ ends S (diffSpan S), a + b = x
  have both : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → u ≠ v → w ≠ u → w ≠ v → Two u → Two v →
      (ends S (diffSpan S)).Nonempty ∧ Folds (ends S (diffSpan S)) (diffSpan S) r 4 := by
    intro u v w hu hv hw huv hwu hwv h1 h2
    refine ⟨?_, fun x hx => ?_⟩
    · obtain ⟨a, ha, -⟩ := h1 (2 • u) (by simp)
      exact ⟨a, ha⟩
    · have hx' : x - 2 • u - 2 • v ∈ diffSpan S := by
        have := AddSubgroup.add_mem _ hx (AddSubgroup.add_mem _
          (AddSubgroup.nsmul_mem _ (sub_mem_diffSpan hr hu) 2)
          (AddSubgroup.nsmul_mem _ (sub_mem_diffSpan hr hv) 2))
        rwa [show x - 4 • r + (2 • (r - u) + 2 • (r - v)) = x - 2 • u - 2 • v by
          rw [show 4 • r = 2 • r + 2 • r by rw [← add_smul], smul_sub, smul_sub]; abel] at this
      obtain ⟨p, hp, q, hq, hpq⟩ := AddSubgroup.mem_sup.1 (diffSpan_le_sup huv hw hwu hwv hx')
      obtain ⟨a, ha, a', ha', e⟩ := h1 (2 • u + p) (by simpa using hp)
      obtain ⟨b, hb, b', hb', e'⟩ := h2 (2 • v + q) (by simpa using hq)
      refine ⟨[a, a', b, b'], rfl, by simp [ha, ha', hb, hb'], ?_⟩
      simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [← add_assoc, e, e', show 2 • u + p + (2 • v + q) = p + q + 2 • u + 2 • v by abel, hpq]
      abel
  have ta : 3 ≤ steps S a b → Two a := fun h x hx =>
    exists_two_ends_of_isMinimal H (s := b) (t := c) (by rw [hS]; ext; simp; tauto) hmin hbc hab hac
      h hx
  have tb : 3 ≤ steps S b a → Two b := fun h x hx =>
    exists_two_ends_of_isMinimal H (s := a) (t := c) (by rw [hS]; ext; simp; tauto) hmin hac
      hab.symm hbc h hx
  have tc : 3 ≤ steps S c a → Two c := fun h x hx =>
    exists_two_ends_of_isMinimal H (s := a) (t := b) hS hmin hab hac.symm hbc.symm h hx
  have la := one_lt_steps hmin ha ⟨hb, hab.symm⟩
  have lb := one_lt_steps hmin hb ⟨ha, hab⟩
  have lc := one_lt_steps hmin hc ⟨ha, hac⟩
  have cab := coprime_steps hab ha hb hc hac.symm hbc.symm
  have cac := coprime_steps hac ha hc hb hab.symm hbc
  have cbc := coprime_steps hbc hb hc ha hab hac
  rw [steps_congr (r := c) (r' := b) ⟨hc, hac.symm⟩ ⟨hb, hab.symm⟩,
    steps_congr (r := c) (r' := a) ⟨hc, hbc.symm⟩ ⟨ha, hab⟩] at cab
  rw [steps_congr (S := S) (t := c) (r := b) (r' := a) ⟨hb, hbc⟩ ⟨ha, hac⟩] at cac
  have two : ∀ {i j : ℕ}, 1 < i → 1 < j → i.Coprime j → 3 ≤ i ∨ 3 ≤ j := by
    intro i j hi hj hij
    by_contra! h
    obtain ⟨rfl, rfl⟩ : i = 2 ∧ j = 2 := by omega
    exact absurd hij (by decide)
  rcases two la lb cab with h | h
  · rcases two lb lc cbc with h' | h'
    · exact both a b c ha hb hc hab hac.symm hbc.symm (ta h) (tb h')
    · exact both a c b ha hc hb hac hab.symm hbc (ta h) (tc h')
  · rcases two la lc cac with h' | h'
    · exact both a b c ha hb hc hab hac.symm hbc.symm (ta h') (tb h)
    · exact both b c a hb hc ha hbc hab hac (tb h) (tc h')
end HaarPath
theorem SimpleGraph.isHamiltonian_cyclicHaar_of_hasManyCuts (H : HasManyCuts) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected) :
    (cyclicHaar S).IsHamiltonian :=
  isHamiltonian_cyclicHaar_of_folds hn (l := 4)
    (fun a b c ha hb hc h1 h2 h3 h4 h5 h6 => by
      have := HaarPath.enoughSteps_five n a b c ha hb hc h1 h2 h3 h4 h5 h6
      omega)
    (HaarPath.cubicFolds_four H) hconn
end
section
theorem CyclicCut.hasManyCuts : HasManyCuts := by
  refine hasManyCuts_of_cutCount fun m hm a => ?_
  rcases Nat.lt_or_ge m 2000 with h1 | h1
  · exact enough_of_lt_2000 hm h1 a
  rcases Nat.lt_or_ge m 23328 with h2 | h2
  · exact enough_of_le_23327 h1 (by omega) a
  rcases Nat.lt_or_ge m 1440000 with h3 | h3
  · exact enough_of_range (by omega) (by omega) a
  · exact enough_of_large h3 a
theorem SimpleGraph.isHamiltonian_cyclicHaar_of_connected {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected) : (cyclicHaar S).IsHamiltonian :=
  isHamiltonian_cyclicHaar_of_hasManyCuts CyclicCut.hasManyCuts hn hconn
end
section
namespace SimpleGraph
variable {n : ℕ}
def bicirculant (R S T : Set (ZMod n)) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj
    | .inl x, .inl y => x ≠ y ∧ (y - x ∈ R ∨ x - y ∈ R)
    | .inr x, .inr y => x ≠ y ∧ (y - x ∈ T ∨ x - y ∈ T)
    | .inl x, .inr y => y - x ∈ S
    | .inr y, .inl x => y - x ∈ S
  symm := ⟨by rintro (x | x) (y | y) h <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | x) h <;> exact h.1 rfl⟩
theorem cyclicHaar_le_bicirculant (R S T : Set (ZMod n)) : cyclicHaar S ≤ bicirculant R S T := by
  rintro (x | x) (y | y) h
  · exact h.elim
  · exact h
  · exact h
  · exact h.elim
theorem isHamiltonian_bicirculant_of_connected [NeZero n] (hn : 2 ≤ n) (R T : Set (ZMod n))
    {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected) : (bicirculant R S T).IsHamiltonian :=
  (isHamiltonian_cyclicHaar_of_connected hn hconn).mono (cyclicHaar_le_bicirculant R S T)
theorem connected_cyclicHaar_of_closure {S : Set (ZMod n)} {s : ZMod n} (hs : s ∈ S)
    (h : AddSubgroup.closure {d | ∃ x ∈ S, ∃ y ∈ S, d = x - y} = ⊤) : (cyclicHaar S).Connected := by
  have step : ∀ d ∈ AddSubgroup.closure {d | ∃ x ∈ S, ∃ y ∈ S, d = x - y}, ∀ z,
      (cyclicHaar S).Reachable (.inl z) (.inl (z + d)) := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hd
      intro z
      have h1 : (cyclicHaar S).Adj (.inl z) (.inr (z + x)) := show z + x - z ∈ S by simpa using hx
      have h2 : (cyclicHaar S).Adj (.inr (z + x)) (.inl (z + (x - y))) :=
        show z + x - (z + (x - y)) ∈ S by rwa [show z + x - (z + (x - y)) = y by abel]
      exact h1.reachable.trans h2.reachable
    | zero => intro z; simp
    | add d e _ _ h1 h2 => intro z; rw [← add_assoc]; exact (h1 z).trans (h2 _)
    | neg d _ h1 =>
      intro z
      have := (h1 (z + -d)).symm
      rwa [neg_add_cancel_right] at this
  have left : ∀ x, (cyclicHaar S).Reachable (.inl 0) (.inl x) := fun x => by
    simpa using step x (h ▸ AddSubgroup.mem_top x) 0
  refine (connected_iff_exists_forall_reachable _).2 ⟨.inl 0, ?_⟩
  rintro (x | x)
  · exact left x
  · exact (left (x - s)).trans (Adj.reachable (show x - (x - s) ∈ S by rwa [sub_sub_cancel]))
end SimpleGraph
end
section
namespace SimpleGraph
theorem isHamiltonian_of_path_of_hom {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (σ : G →g G) (hσ : Function.Injective σ) (hadj : ∀ v, G.Adj v (σ v)) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (hlen : p.length ≠ 0) (hdisj : ∀ w ∈ p.support, σ w ∉ p.support)
    (hcov : ∀ v, v ∈ p.support ∨ ∃ w ∈ p.support, σ w = v) : G.IsHamiltonian := by
  let q : G.Walk a (σ a) := p.append (.cons (hadj b) (p.map σ).reverse)
  have hsupp : q.support = p.support ++ (p.support.map σ).reverse := by
    simp [q, Walk.support_append]
  have hq : q.IsPath := by
    rw [Walk.isPath_def, hsupp, List.nodup_append]
    refine ⟨hp.support_nodup, List.nodup_reverse.2 (hp.support_nodup.map hσ), ?_⟩
    rintro v hv w hw rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hw)
    exact hdisj x hx hv
  have hham : q.IsHamiltonian := hq.isHamiltonian_iff.2 fun v => by
    rw [hsupp, List.mem_append, List.mem_reverse, List.mem_map]
    exact hcov v
  refine hham.isHamiltonian_of_adj (hadj a) ?_
  simp only [q, Walk.length_append, Walk.length_cons, Walk.length_reverse, Walk.length_map]
  omega
variable {n : ℕ}
def bicirculantShift (R S T : Set (ZMod n)) (c : ZMod n) : bicirculant R S T →g bicirculant R S T where
  toFun := Sum.map (· + c) (· + c)
  map_rel' := by
    rintro (x | x) (y | y) h
    · exact ⟨fun e => h.1 (add_right_cancel e), by simpa using h.2⟩
    · change y + c - (x + c) ∈ S
      rwa [add_sub_add_right_eq_sub]
    · change x + c - (y + c) ∈ S
      rwa [add_sub_add_right_eq_sub]
    · exact ⟨fun e => h.1 (add_right_cancel e), by simpa using h.2⟩
theorem bicirculantShift_injective (R S T : Set (ZMod n)) (c : ZMod n) :
    Function.Injective (bicirculantShift R S T c) :=
  Function.Injective.sumMap (add_left_injective c) (add_left_injective c)
theorem isHamiltonian_bicirculant_of_half [NeZero n] {R S T : Set (ZMod n)} {h s : ZMod n}
    (hR : h ∈ R) (hT : h ∈ T) (K : AddSubgroup (ZMod n)) (hK : h ∉ K)
    (hcov : ∀ x, x ∈ K ∨ x - h ∈ K) {a b : ZMod n ⊕ ZMod n} (p : (bicirculant R S T).Walk a b)
    (hp : p.IsPath) (hinl : ∀ x, .inl x ∈ p.support ↔ x ∈ K)
    (hinr : ∀ y, .inr y ∈ p.support ↔ y - s ∈ K) : (bicirculant R S T).IsHamiltonian := by
  have h0 : h ≠ 0 := fun e => hK (e ▸ K.zero_mem)
  have hout : ∀ x, x ∈ K → x + h ∉ K := fun x hx hxh => hK (by simpa using K.sub_mem hxh hx)
  refine isHamiltonian_of_path_of_hom (bicirculantShift R S T h) (bicirculantShift_injective R S T h)
    ?_ p hp ?_ ?_ ?_
  · rintro (x | x)
    · exact ⟨fun e => h0 (by simpa using e.symm), .inl (by simpa [bicirculantShift] using hR)⟩
    · exact ⟨fun e => h0 (by simpa using e.symm), .inl (by simpa [bicirculantShift] using hT)⟩
  · intro hl
    have h1 := (hinl 0).2 K.zero_mem
    have h3 := (hinr s).2 (by simp)
    cases p with
    | nil =>
      rw [Walk.support_nil, List.mem_singleton] at h1 h3
      exact absurd (h1.trans h3.symm) (by simp)
    | cons _ _ => simp at hl
  · rintro (x | y) hw
    · exact fun hx => hout x ((hinl x).1 hw) ((hinl (x + h)).1 hx)
    · intro hy
      refine hout (y - s) ((hinr y).1 hw) ?_
      have := (hinr (y + h)).1 hy
      rwa [add_sub_right_comm] at this
  · rintro (x | y)
    · refine (hcov x).imp (hinl x).2 fun hx => ⟨.inl (x - h), (hinl _).2 hx, ?_⟩
      simp [bicirculantShift]
    · refine (hcov (y - s)).imp (hinr y).2 fun hy => ⟨.inr (y - h), (hinr _).2 ?_, ?_⟩
      · rwa [sub_right_comm]
      · simp [bicirculantShift]
end SimpleGraph
end
section
namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {E F : Set (Sym2 V)} {x y x' y' : V}
def PathOn (G : SimpleGraph V) (X : Set V) (E : Set (Sym2 V)) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ (∀ v, v ∈ p.support ↔ v ∈ X) ∧ ∀ e, e ∈ p.edges ↔ e ∈ E
def CycleOn (G : SimpleGraph V) (X : Set V) (E : Set (Sym2 V)) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (∀ w, w ∈ c.support ↔ w ∈ X) ∧ ∀ e, e ∈ c.edges ↔ e ∈ E
theorem PathOn.symm (h : PathOn G X E x y) : PathOn G X E y x := by
  obtain ⟨p, hp, hX, hE⟩ := h
  exact ⟨p.reverse, hp.reverse, by simpa using hX, by simpa using hE⟩
private theorem pathOn_of_dart {v : V} (c : G.Walk v v) (hc : c.IsCycle) (hxy : G.Adj x y)
    (hd : (⟨(x, y), hxy⟩ : G.Dart) ∈ c.darts) :
    PathOn G {w | w ∈ c.support} ({e | e ∈ c.edges} \ {s(x, y)}) y x := by
  classical
  have hx : x ∈ c.support := c.dart_fst_mem_support_of_mem_darts hd
  have hc' := hc.rotate hx
  have hd' : (⟨(x, y), hxy⟩ : G.Dart) ∈ (c.rotate x hx).darts :=
    (c.rotate_darts x hx).mem_iff.2 hd
  have hs : ∀ w, w ∈ (c.rotate x hx).support ↔ w ∈ c.support := fun w => c.mem_support_rotate_iff x hx
  have he : ∀ e, e ∈ (c.rotate x hx).edges ↔ e ∈ c.edges := fun e => (c.rotate_edges x hx).mem_iff
  generalize c.rotate x hx = r at hc' hd' hs he
  cases r with
  | nil => simp at hd'
  | @cons _ w _ h p =>
    obtain ⟨hp, hnot⟩ := (Walk.cons_isCycle_iff p h).1 hc'
    have hw : w = y := by
      have hn := hc'.nodup_dropLast_support
      rw [← Walk.map_fst_darts, Walk.darts_cons, List.map_cons, List.nodup_cons] at hn
      rw [Walk.darts_cons, List.mem_cons] at hd'
      rcases hd' with heq | hin
      · exact (congrArg (fun d : G.Dart => d.snd) heq).symm
      · exact (hn.1 (List.mem_map.mpr ⟨_, hin, rfl⟩)).elim
    subst hw
    refine ⟨p, hp, fun v => ?_, fun e => ?_⟩
    · rw [Set.mem_ofPred_eq, ← hs v, Walk.support_cons, List.mem_cons]
      exact ⟨.inr, fun h => h.elim (fun h => h ▸ p.end_mem_support) id⟩
    · rw [Set.mem_sdiff, Set.mem_ofPred_eq, ← he e, Walk.edges_cons, List.mem_cons, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨.inr h, fun e' => hnot (e' ▸ h)⟩, fun h => h.1.resolve_left h.2⟩
theorem CycleOn.pathOn (h : CycleOn G X E) (he : s(x, y) ∈ E) : PathOn G X (E \ {s(x, y)}) x y := by
  obtain ⟨v, c, hc, hX, hE⟩ := h
  obtain rfl : {w | w ∈ c.support} = X := Set.ext hX
  obtain rfl : {e | e ∈ c.edges} = E := Set.ext hE
  obtain ⟨⟨⟨a, b⟩, hab⟩, hd, hde⟩ := List.mem_map.1 (show s(x, y) ∈ c.edges from he)
  rcases Sym2.eq_iff.1 (show s(a, b) = s(x, y) from hde) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (pathOn_of_dart c hc hab hd).symm
  · rw [Sym2.eq_swap]
    exact pathOn_of_dart c hc hab hd
theorem PathOn.cycleOn (h : PathOn G X E x y) (h' : PathOn G Y F x' y') (hXY : Disjoint X Y)
    (hx : G.Adj x x') (hy : G.Adj y y') (hne : x ≠ y ∨ x' ≠ y') :
    CycleOn G (X ∪ Y) (E ∪ F ∪ {s(x, x'), s(y, y')}) := by
  obtain ⟨p, hp, hpX, hpE⟩ := h
  obtain ⟨q, hq, hqY, hqF⟩ := h'
  have hdis : ∀ {v}, v ∈ p.support → v ∈ q.support → False := fun hv hv' =>
    Set.disjoint_left.1 hXY ((hpX _).1 hv) ((hqY _).1 hv')
  have hr : (p.append (.cons hy q.reverse)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp.support_nodup, by simpa using hq.support_nodup, ?_⟩
    rintro v hv w hw rfl
    exact hdis hv (by simpa using hw)
  refine ⟨x', .cons hx.symm (p.append (.cons hy q.reverse)), (Walk.cons_isCycle_iff _ _).2 ⟨hr, ?_⟩,
    fun v => ?_, fun e => ?_⟩
  · rw [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.mem_append, List.mem_cons,
      List.mem_reverse]
    rintro (h | h | h)
    · exact hdis (p.fst_mem_support_of_mem_edges h) q.start_mem_support
    · rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · exact hdis p.end_mem_support q.start_mem_support
      · exact hne.elim (fun h => h h2) fun h => h h1
    · exact hdis p.start_mem_support (q.snd_mem_support_of_mem_edges h)
  · have := q.start_mem_support
    simp only [Walk.support_cons, Walk.support_append, List.mem_cons, List.mem_append, List.tail_cons,
      Walk.support_reverse, List.mem_reverse, Set.mem_union, ← hpX, ← hqY]
    exact ⟨fun h => h.elim (fun h => .inr (h ▸ this)) id, .inr⟩
  · simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_reverse, List.mem_cons, List.mem_append,
      List.mem_reverse, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, hpE, hqF,
      Sym2.eq_swap (a := x') (b := x)]
    tauto
theorem CycleOn.merge (h : CycleOn G X E) (h' : CycleOn G Y F) (hXY : Disjoint X Y) (he : s(x, y) ∈ E)
    (he' : s(x', y') ∈ F) (hx : G.Adj x x') (hy : G.Adj y y') :
    CycleOn G (X ∪ Y) (E \ {s(x, y)} ∪ F \ {s(x', y')} ∪ {s(x, x'), s(y, y')}) := by
  refine (h.pathOn he).cycleOn (h'.pathOn he') hXY hx hy (.inl ?_)
  rintro rfl
  obtain ⟨_, c, -, -, hE⟩ := h
  exact G.irrefl (c.adj_of_mem_edges ((hE _).2 he))
theorem CycleOn.chain {Z : ℕ → Set V} {D : ℕ → Set (Sym2 V)} {a b : ℕ → ℕ → V} {l : ℕ}
    (hc : ∀ j ≤ l, CycleOn G (Z j) (D j)) (hZ : ∀ i j, i < j → j ≤ l → Disjoint (Z i) (Z j))
    (hab : ∀ i < 2, ∀ j ≤ l, s(a i j, b i j) ∈ D j) (hne : ∀ j ≤ l, s(a 0 j, b 0 j) ≠ s(a 1 j, b 1 j))
    (ha : ∀ j < l, G.Adj (a (j % 2) j) (a (j % 2) (j + 1)))
    (hb : ∀ j < l, G.Adj (b (j % 2) j) (b (j % 2) (j + 1))) :
    ∃ E, CycleOn G {v | ∃ j ≤ l, v ∈ Z j} E ∧
      (∀ j ≤ l, ∀ e ∈ D j, e ≠ s(a 0 j, b 0 j) → e ≠ s(a 1 j, b 1 j) → e ∈ E) ∧
      s(a (l % 2) l, b (l % 2) l) ∈ E ∧
      ∀ j < l, s(a (j % 2) j, a (j % 2) (j + 1)) ∈ E ∧ s(b (j % 2) j, b (j % 2) (j + 1)) ∈ E := by
  induction l with
  | zero =>
    refine ⟨D 0, ?_, fun j hj e he _ _ => ?_, hab 0 (by omega) 0 le_rfl, fun j hj => absurd hj (by omega)⟩
    · have : {v | ∃ j ≤ 0, v ∈ Z j} = Z 0 := by ext v; simp
      rw [this]
      exact hc 0 le_rfl
    · obtain rfl : j = 0 := by omega
      exact he
  | succ l ih =>
    obtain ⟨E, hE, hkeep, hlast, hjoin⟩ := ih (fun j hj => hc j (by omega))
      (fun i j hij hj => hZ i j hij (by omega)) (fun i hi j hj => hab i hi j (by omega))
      (fun j hj => hne j (by omega)) (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
    have hdis : Disjoint {v | ∃ j ≤ l, v ∈ Z j} (Z (l + 1)) :=
      Set.disjoint_left.2 fun v ⟨j, hj, hv⟩ hv' =>
        Set.disjoint_left.1 (hZ j (l + 1) (by omega) le_rfl) hv hv'
    have hsupp : ∀ {e : Sym2 V} {v : V}, e ∈ D (l + 1) → v ∈ e → v ∈ Z (l + 1) := by
      obtain ⟨_, c, -, hX, hD⟩ := hc (l + 1) le_rfl
      exact fun he hv => (hX _).1 (Walk.mem_support_of_mem_edges ((hD _).2 he) hv)
    have hsupp' : ∀ {j : ℕ}, j ≤ l → ∀ {e : Sym2 V} {v : V}, e ∈ D j → v ∈ e → v ∈ Z j := by
      intro j hj
      obtain ⟨_, c, -, hX, hD⟩ := hc j (by omega)
      exact fun he hv => (hX _).1 (Walk.mem_support_of_mem_edges ((hD _).2 he) hv)
    have hl2 : l % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm := hE.merge (hc (l + 1) le_rfl) hdis hlast (hab (l % 2) hl2 (l + 1) le_rfl) (ha l (by omega))
      (hb l (by omega))
    have hun : {v | ∃ j ≤ l + 1, v ∈ Z j} = {v | ∃ j ≤ l, v ∈ Z j} ∪ Z (l + 1) := by
      ext v
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases Nat.lt_or_ge l j with h | h
        · obtain rfl : j = l + 1 := by omega
          exact .inr hv
        · exact .inl ⟨j, h, hv⟩
      · rintro (⟨j, hj, hv⟩ | hv)
        · exact ⟨j, by omega, hv⟩
        · exact ⟨l + 1, le_rfl, hv⟩
    rw [hun]
    refine ⟨_, hm, ?_, ?_, ?_⟩
    · intro j hj e he h0 h1
      rcases Nat.lt_or_ge l j with h | h
      · obtain rfl : j = l + 1 := by omega
        refine .inl (.inr ⟨he, ?_⟩)
        rintro rfl
        rcases Nat.mod_two_eq_zero_or_one l with h' | h' <;> simp [h'] at h0 h1
      · refine .inl (.inl ⟨hkeep j h e he h0 h1, ?_⟩)
        rintro rfl
        have hv : a (l % 2) l ∈ Z j := hsupp' h he (by simp)
        have hv' : a (l % 2) l ∈ Z l := hsupp' le_rfl (hab _ hl2 l (by omega)) (by simp)
        rcases Nat.lt_or_ge j l with h2 | h2
        · exact Set.disjoint_left.1 (hZ j l h2 (by omega)) hv hv'
        · obtain rfl : j = l := by omega
          rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;> simp [h'] at h0 h1
    · refine .inl (.inr ⟨hab _ (Nat.mod_lt _ (by omega)) _ le_rfl, fun h => ?_⟩)
      have := hne (l + 1) le_rfl
      rcases Nat.mod_two_eq_zero_or_one l with h' | h'
      · rw [h', show (l + 1) % 2 = 1 by omega] at h
        exact this h.symm
      · rw [h', show (l + 1) % 2 = 0 by omega] at h
        exact this h
    · intro j hj
      rcases Nat.lt_or_ge j l with h | h
      · obtain ⟨h1, h2⟩ := hjoin j h
        have hz : ∀ i < 2, a i j ∈ Z j ∧ b i j ∈ Z j := fun i hi =>
          ⟨hsupp' h.le (hab i hi j (by omega)) (by simp), hsupp' h.le (hab i hi j (by omega)) (by simp)⟩
        have hz' := hab (l % 2) hl2 l (by omega)
        have hj2 : j % 2 < 2 := Nat.mod_lt _ (by omega)
        have key : ∀ {v w : V}, v ∈ Z j → s(v, w) ≠ s(a (l % 2) l, b (l % 2) l) := by
          intro v w hv he
          have : v ∈ Z l := hsupp' le_rfl hz' (he ▸ Sym2.mem_mk_left v w)
          exact Set.disjoint_left.1 (hZ j l h (by omega)) hv this
        exact ⟨.inl (.inl ⟨h1, key (hz _ hj2).1⟩), .inl (.inl ⟨h2, key (hz _ hj2).2⟩)⟩
      · obtain rfl : j = l := by omega
        exact ⟨.inr (by simp), .inr (by simp)⟩
theorem CycleOn.isHamiltonian [Fintype V] [DecidableEq V] (h : CycleOn G Set.univ E) : G.IsHamiltonian := by
  obtain ⟨v, c, hc, hX, -⟩ := h
  exact ((Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support).2
    ⟨hc, fun w => (hX w).2 trivial⟩).isHamiltonian
end SimpleGraph
end
section
open scoped Pointwise
namespace SimpleGraph
theorem CycleOn.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {X : Set V} {E : Set (Sym2 V)}
    (h : CycleOn G X E) (f : G →g H) (hf : Function.Injective f) :
    CycleOn H (f '' X) (Sym2.map f '' E) := by
  obtain ⟨v, c, hc, hX, hE⟩ := h
  refine ⟨f v, c.map f, hc.map hf, fun w => ?_, fun e => ?_⟩
  · simp [Walk.support_map, List.mem_map, hX]
  · simp [Walk.edges_map, List.mem_map, hE]
variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a : ZMod n}
def bicirculantPart (K : AddSubgroup (ZMod n)) (s : ZMod n) : Set (ZMod n ⊕ ZMod n) :=
  {v | Sum.elim (· ∈ K) (fun y => y - s ∈ K) v}
def HasRichCycle (R S T : Set (ZMod n)) (K : AddSubgroup (ZMod n)) (s : ZMod n) : Prop :=
  ∃ E, CycleOn (bicirculant R S T) (bicirculantPart K s) E ∧
    (∃ x y z w : ZMod n, s(.inl x, .inl y) ∈ E ∧ s(.inl z, .inl w) ∈ E ∧
      (s(.inl x, .inl y) : Sym2 (ZMod n ⊕ ZMod n)) ≠ s(.inl z, .inl w)) ∧
    ∃ x y z w : ZMod n, s(.inr x, .inr y) ∈ E ∧ s(.inr z, .inr w) ∈ E ∧
      (s(.inr x, .inr y) : Sym2 (ZMod n ⊕ ZMod n)) ≠ s(.inr z, .inr w)
theorem exists_translates [NeZero n] (K : AddSubgroup (ZMod n)) (a : ZMod n) :
    ∃ l : ℕ, (∀ i j : ℕ, i < j → j ≤ l → ∀ x, x - i • a ∈ K → x - j • a ∉ K) ∧
      ∀ x, x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ j ≤ l, x - j • a ∈ K := by
  have hN : 0 < addOrderOf (a : ZMod n ⧸ K) := addOrderOf_pos _
  have hk : ∀ k : ℕ, k • a ∈ K ↔ addOrderOf (a : ZMod n ⧸ K) ∣ k := fun k =>
    (QuotientAddGroup.addOrderOf_mk_dvd_iff_nsmul_mem K a k).symm
  refine ⟨addOrderOf (a : ZMod n ⧸ K) - 1, fun i j hij hj x hi hj' => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have h1 := K.sub_mem hi hj'
    rw [show x - i • a - (x - j • a) = (j - i) • a by
      rw [sub_nsmul a hij.le]; abel, hk] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  · obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k • a = k' • a := by
      rw [mem_zmultiples_iff_mem_range_addOrderOf] at hz
      obtain ⟨k', -, h'⟩ := Finset.mem_image.1 hz
      exact ⟨k', h'.symm⟩
    refine ⟨k' % addOrderOf (a : ZMod n ⧸ K), by have := Nat.mod_lt k' hN; omega, ?_⟩
    have h2 : (addOrderOf (a : ZMod n ⧸ K) * (k' / addOrderOf (a : ZMod n ⧸ K))) • a ∈ K :=
      (hk _).2 (Nat.dvd_mul_right _ _)
    have h3 : k • a = (addOrderOf (a : ZMod n ⧸ K) * (k' / addOrderOf (a : ZMod n ⧸ K))) • a +
        (k' % addOrderOf (a : ZMod n ⧸ K)) • a := by rw [hk', ← add_nsmul, Nat.div_add_mod]
    rw [h3, ← add_assoc, add_sub_cancel_right]
    exact K.add_mem hy h2
  · rintro ⟨j, -, hx⟩
    have := AddSubgroup.add_mem_sup hx (AddSubgroup.mem_zmultiples_iff.2 ⟨(j : ℤ), natCast_zsmul a j⟩)
    rwa [sub_add_cancel] at this
theorem mem_image_shift (c : ZMod n) (v : ZMod n ⊕ ZMod n) :
    v ∈ bicirculantShift R S T c '' bicirculantPart K s ↔
      Sum.elim (fun x => x - c ∈ K) (fun y => y - s - c ∈ K) v := by
  constructor
  · rintro ⟨x | y, hx, rfl⟩
    · simpa [bicirculantShift, bicirculantPart] using hx
    · have : y - s ∈ K := hx
      change y + c - s - c ∈ K
      rwa [show y + c - s - c = y - s by abel]
  · rcases v with x | y <;> intro h
    · exact ⟨.inl (x - c), h, by simp [bicirculantShift]⟩
    · refine ⟨.inr (y - c), ?_, by simp [bicirculantShift]⟩
      change y - c - s ∈ K
      rwa [sub_right_comm]
theorem HasRichCycle.sup_left [NeZero n] (h : HasRichCycle R S T K s) (ha : a ∈ R) (ha0 : a ≠ 0) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  by_cases haK : a ∈ K
  · rwa [sup_eq_left.2 (AddSubgroup.zmultiples_le_of_mem haK)]
  obtain ⟨E, hE, ⟨x, y, z, w, hxy, hzw, hne⟩, x', y', z', w', hxy', hzw', hne'⟩ := h
  obtain ⟨l, hdis, hcov⟩ := exists_translates K a
  have hl : 0 < l := by
    refine Nat.pos_of_ne_zero fun hl => haK ?_
    obtain ⟨j, hj, h⟩ := (hcov a).1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a))
    obtain rfl : j = 0 := by omega
    simpa using h
  let σ : ℕ → (bicirculant R S T →g bicirculant R S T) := fun j => bicirculantShift R S T (j • a)
  have hσ : ∀ j, Function.Injective (σ j) := fun j => bicirculantShift_injective R S T _
  let A : ℕ → ℕ → ZMod n := fun i j => (if i = 0 then x else z) + j • a
  let B : ℕ → ℕ → ZMod n := fun i j => (if i = 0 then y else w) + j • a
  have hstep : ∀ t : ZMod n, ∀ j : ℕ,
      (bicirculant R S T).Adj (.inl (t + j • a)) (.inl (t + (j + 1) • a)) := by
    intro t j
    have e : t + (j + 1) • a - (t + j • a) = a := by rw [succ_nsmul]; abel
    exact ⟨fun h => ha0 (by rw [← e, ← h, sub_self]), .inl (by rwa [e])⟩
  obtain ⟨E', hE', hkeep, -, hjoin⟩ := CycleOn.chain (G := bicirculant R S T) (l := l)
    (Z := fun j => σ j '' bicirculantPart K s) (D := fun j => Sym2.map (σ j) '' E)
    (a := fun i j => .inl (A i j)) (b := fun i j => .inl (B i j))
    (fun j _ => hE.map (σ j) (hσ j))
    (fun i j hij hj => Set.disjoint_left.2 fun v hv hv' => by
      rw [mem_image_shift] at hv hv'
      rcases v with v | v
      · exact hdis i j hij hj v hv hv'
      · exact hdis i j hij hj (v - s) hv hv')
    (fun i hi j _ => by
      interval_cases i
      · exact ⟨_, hxy, rfl⟩
      · exact ⟨_, hzw, rfl⟩)
    (fun j _ h => hne ((Sym2.map.injective (hσ j)) h))
    (fun j _ => hstep _ j) (fun j _ => hstep _ j)
  have hset : {v | ∃ j ≤ l, v ∈ σ j '' bicirculantPart K s} =
      bicirculantPart (K ⊔ AddSubgroup.zmultiples a) s := by
    ext v
    simp only [Set.mem_ofPred_eq, σ, mem_image_shift]
    rcases v with v | v
    · exact (hcov v).symm
    · exact (hcov (v - s)).symm
  rw [hset] at hE'
  have h0 : ∀ e ∈ E, e ≠ s(.inl x, .inl y) → e ≠ s(.inl z, .inl w) → e ∈ E' := by
    intro e he h1 h2
    have hid : Sym2.map (σ 0) e = e := by
      have : (σ 0 : ZMod n ⊕ ZMod n → ZMod n ⊕ ZMod n) = id := by
        funext v; rcases v with v | v <;> simp [σ, bicirculantShift]
      rw [this, Sym2.map_id, id]
    exact hkeep 0 (by omega) e ⟨e, he, hid⟩ (by simpa [A, B] using h1) (by simpa [A, B] using h2)
  refine ⟨E', hE', ?_, x', y', z', w', h0 _ hxy' (by simp) (by simp), h0 _ hzw' (by simp) (by simp), hne'⟩
  obtain ⟨h1, h2⟩ := hjoin 0 hl
  refine ⟨_, _, _, _, h1, h2, fun he => ?_⟩
  obtain ⟨_, c, -, hX, hD⟩ := hE
  have hxy2 := (hD _).2 hxy
  have hx : x ∈ K := (hX (.inl x)).1 (c.fst_mem_support_of_mem_edges hxy2)
  have hy : y ∈ K := (hX (.inl y)).1 (c.snd_mem_support_of_mem_edges hxy2)
  rcases Sym2.eq_iff.1 he with ⟨h3, -⟩ | ⟨h3, -⟩
  · refine (c.adj_of_mem_edges hxy2).ne ?_
    simpa [A, B] using h3
  · have h4 : x = y + a := by simpa [A, B] using h3
    exact haK (by simpa [h4] using K.sub_mem hx hy)
def bicirculantSwap (R S T : Set (ZMod n)) (s : ZMod n) : bicirculant R S T →g bicirculant T (-S) R where
  toFun := Sum.elim (fun x => .inr (x - s)) (fun y => .inl (y - s))
  map_rel' := by
    rintro (x | x) (y | y) h
    · exact ⟨fun e => h.1 (sub_left_injective e), by simpa using h.2⟩
    · change -(x - s - (y - s)) ∈ S
      rwa [sub_sub_sub_cancel_right, neg_sub]
    · change -(y - s - (x - s)) ∈ S
      rwa [sub_sub_sub_cancel_right, neg_sub]
    · exact ⟨fun e => h.1 (sub_left_injective e), by simpa using h.2⟩
theorem HasRichCycle.swap (h : HasRichCycle R S T K s) : HasRichCycle T (-S) R K (-s) := by
  obtain ⟨E, hE, ⟨x, y, z, w, hxy, hzw, hne⟩, x', y', z', w', hxy', hzw', hne'⟩ := h
  have hinj : Function.Injective (bicirculantSwap R S T s) := by
    rintro (x | x) (y | y) e
    · exact congrArg _ (sub_left_injective (Sum.inr_injective e))
    · exact absurd e Sum.inr_ne_inl
    · exact absurd e Sum.inl_ne_inr
    · exact congrArg _ (sub_left_injective (Sum.inl_injective e))
  have hset : bicirculantSwap R S T s '' bicirculantPart K s = bicirculantPart K (-s) := by
    ext v
    constructor
    · rintro ⟨x | x, hx, rfl⟩
      · change x - s - -s ∈ K
        rwa [sub_neg_eq_add, sub_add_cancel]
      · exact hx
    · rcases v with x | x <;> intro hx
      · exact ⟨.inr (x + s), show x + s - s ∈ K by rwa [add_sub_cancel_right],
          congrArg Sum.inl (add_sub_cancel_right x s)⟩
      · exact ⟨.inl (x + s), show x + s ∈ K by rwa [← sub_neg_eq_add],
          congrArg Sum.inr (add_sub_cancel_right x s)⟩
  have hE' := hE.map _ hinj
  rw [hset] at hE'
  refine ⟨_, hE', ⟨_, _, _, _, ⟨_, hxy', rfl⟩, ⟨_, hzw', rfl⟩, ?_⟩,
    _, _, _, _, ⟨_, hxy, rfl⟩, ⟨_, hzw, rfl⟩, ?_⟩
  · exact fun e => hne' (Sym2.map.injective hinj e)
  · exact fun e => hne (Sym2.map.injective hinj e)
theorem HasRichCycle.sup_right [NeZero n] (h : HasRichCycle R S T K s) (ha : a ∈ T) (ha0 : a ≠ 0) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have := (h.swap.sup_left ha ha0).swap
  rwa [neg_neg, neg_neg] at this
theorem HasRichCycle.isHamiltonian [NeZero n] (h : HasRichCycle R S T K s)
    (hgen : K ⊔ AddSubgroup.closure (R ∪ T) = ⊤) : (bicirculant R S T).IsHamiltonian := by
  obtain ⟨L, hKL, hL⟩ :=
    (Set.toFinite {L : AddSubgroup (ZMod n) | HasRichCycle R S T L s}).exists_le_maximal h
  have hmem : ∀ a ∈ R ∪ T, a ∈ L := by
    intro a ha
    by_cases ha0 : a = 0
    · exact ha0 ▸ L.zero_mem
    · have h1 : HasRichCycle R S T (L ⊔ AddSubgroup.zmultiples a) s :=
        ha.elim (fun ha => hL.prop.sup_left ha ha0) fun ha => hL.prop.sup_right ha ha0
      have h2 : L ⊔ AddSubgroup.zmultiples a ≤ L := hL.le_of_ge h1 le_sup_left
      exact h2 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a))
  have htop : L = ⊤ := by
    refine top_unique ?_
    rw [← hgen]
    exact sup_le hKL ((AddSubgroup.closure_le (K := L)).2 hmem)
  obtain ⟨E, hE, -⟩ := hL.prop
  have huniv : bicirculantPart L s = Set.univ := by
    subst htop
    refine Set.eq_univ_of_forall ?_
    rintro (v | v)
    · exact AddSubgroup.mem_top v
    · exact AddSubgroup.mem_top (v - s)
  rw [huniv] at hE
  exact hE.isHamiltonian
end SimpleGraph
end
section
namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {E F : Set (Sym2 V)} {x y x' y' : V}
theorem PathOn.congr (h : PathOn G X E x y) (hXY : ∀ v, v ∈ Y ↔ v ∈ X) : PathOn G Y E x y := by
  rwa [Set.ext hXY]
theorem PathOn.join (h : PathOn G X E x y) (h' : PathOn G Y F x' y') (hXY : Disjoint X Y)
    (hy : G.Adj y x') : PathOn G (X ∪ Y) (E ∪ F ∪ {s(y, x')}) x y' := by
  obtain ⟨p, hp, hpX, hpE⟩ := h
  obtain ⟨q, hq, hqY, hqF⟩ := h'
  refine ⟨p.append (.cons hy q), ?_, fun v => ?_, fun e => ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp.support_nodup, by simpa using hq.support_nodup, ?_⟩
    rintro v hv w hw rfl
    exact Set.disjoint_left.1 hXY ((hpX _).1 hv) ((hqY _).1 (by simpa using hw))
  · simp only [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append, Set.mem_union, hpX, hqY]
  · simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons, Set.mem_union,
      Set.mem_singleton_iff, hpE, hqF]
    tauto
variable {Z : ℕ → Set V} {a b a' b' : ℕ → V} {l : ℕ}
theorem exists_pathOn_strands {E₀ : Set (Sym2 V)} (hZ : ∀ i j, i < j → j ≤ l → Disjoint (Z i) (Z j))
    (h0 : PathOn G (Z 0) E₀ (a 0) (b 0))
    (hmid : ∀ j, 0 < j → j ≤ l → ∃ X Y E F, X ∪ Y = Z j ∧ Disjoint X Y ∧
      PathOn G X E (a' j) (a j) ∧ PathOn G Y F (b' j) (b j))
    (ha : ∀ j < l, G.Adj (a j) (a' (j + 1))) (hb : ∀ j < l, G.Adj (b j) (b' (j + 1))) :
    ∃ E, PathOn G {v | ∃ j ≤ l, v ∈ Z j} E (a l) (b l) ∧ E₀ ⊆ E ∧
      ∀ j < l, s(a j, a' (j + 1)) ∈ E ∧ s(b j, b' (j + 1)) ∈ E := by
  induction l with
  | zero =>
    have : {v | ∃ j ≤ 0, v ∈ Z j} = Z 0 := by ext v; simp
    exact ⟨E₀, this ▸ h0, subset_rfl, fun j hj => absurd hj (by omega)⟩
  | succ l ih =>
    obtain ⟨E, hE, hE0, hEj⟩ := ih (fun i j hij hj => hZ i j hij (by omega)) (fun j h1 h2 => hmid j h1 (by omega))
      (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
    obtain ⟨X, Y, E1, E2, hXY, hdis, hX, hY⟩ := hmid (l + 1) (by omega) le_rfl
    have hD : Disjoint {v | ∃ j ≤ l, v ∈ Z j} (X ∪ Y) := hXY ▸
      Set.disjoint_left.2 fun v ⟨j, hj, hv⟩ hv' =>
        Set.disjoint_left.1 (hZ j (l + 1) (by omega) le_rfl) hv hv'
    obtain ⟨hD1, hD2⟩ := Set.disjoint_union_right.1 hD
    have h1 := hE.join hY hD2 (hb l (by omega))
    have h2 := hX.symm.join h1 (Set.disjoint_union_right.2 ⟨hD1.symm, hdis⟩) (ha l (by omega)).symm
    have hun : {v | ∃ j ≤ l + 1, v ∈ Z j} = X ∪ ({v | ∃ j ≤ l, v ∈ Z j} ∪ Y) := by
      rw [Set.union_left_comm, hXY]
      ext v
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases Nat.lt_or_ge l j with h | h
        · obtain rfl : j = l + 1 := by omega
          exact .inr hv
        · exact .inl ⟨j, h, hv⟩
      · rintro (⟨j, hj, hv⟩ | hv)
        · exact ⟨j, by omega, hv⟩
        · exact ⟨l + 1, le_rfl, hv⟩
    rw [← hun] at h2
    refine ⟨_, h2, fun e he => .inl (.inr (.inl (.inl (hE0 he)))), fun j hj => ?_⟩
    rcases Nat.lt_or_ge j l with h | h
    · exact ⟨.inl (.inr (.inl (.inl (hEj j h).1))), .inl (.inr (.inl (.inl (hEj j h).2)))⟩
    · obtain rfl : j = l := by omega
      exact ⟨.inr Sym2.eq_swap, .inl (.inr (.inr rfl))⟩
theorem exists_cycleOn_strands {E₀ F : Set (Sym2 V)} (hZ : ∀ i j, i < j → j ≤ l + 1 → Disjoint (Z i) (Z j))
    (h0 : PathOn G (Z 0) E₀ (a 0) (b 0))
    (hmid : ∀ j, 0 < j → j ≤ l → ∃ X Y E F, X ∪ Y = Z j ∧ Disjoint X Y ∧
      PathOn G X E (a' j) (a j) ∧ PathOn G Y F (b' j) (b j))
    (hlast : PathOn G (Z (l + 1)) F (a' (l + 1)) (b' (l + 1)))
    (ha : ∀ j ≤ l, G.Adj (a j) (a' (j + 1))) (hb : ∀ j ≤ l, G.Adj (b j) (b' (j + 1)))
    (hne : a' (l + 1) ≠ b' (l + 1)) :
    ∃ E, CycleOn G {v | ∃ j ≤ l + 1, v ∈ Z j} E ∧ E₀ ⊆ E ∧ F ⊆ E ∧
      ∀ j ≤ l, s(a j, a' (j + 1)) ∈ E ∧ s(b j, b' (j + 1)) ∈ E := by
  obtain ⟨E, hE, hE0, hEj⟩ := exists_pathOn_strands (l := l) (fun i j hij hj => hZ i j hij (by omega)) h0 hmid
    (fun j hj => ha j hj.le) (fun j hj => hb j hj.le)
  have hD : Disjoint {v | ∃ j ≤ l, v ∈ Z j} (Z (l + 1)) :=
    Set.disjoint_left.2 fun v ⟨j, hj, hv⟩ hv' => Set.disjoint_left.1 (hZ j (l + 1) (by omega) le_rfl) hv hv'
  have hc := hE.cycleOn hlast hD (ha l le_rfl) (hb l le_rfl) (.inr hne)
  have hun : {v | ∃ j ≤ l + 1, v ∈ Z j} = {v | ∃ j ≤ l, v ∈ Z j} ∪ Z (l + 1) := by
    ext v
    constructor
    · rintro ⟨j, hj, hv⟩
      rcases Nat.lt_or_ge l j with h | h
      · obtain rfl : j = l + 1 := by omega
        exact .inr hv
      · exact .inl ⟨j, h, hv⟩
    · rintro (⟨j, hj, hv⟩ | hv)
      · exact ⟨j, by omega, hv⟩
      · exact ⟨l + 1, le_rfl, hv⟩
  rw [← hun] at hc
  refine ⟨_, hc, fun e he => .inl (.inl (hE0 he)), fun e he => .inl (.inr he), fun j hj => ?_⟩
  rcases Nat.lt_or_ge j l with h | h
  · exact ⟨.inl (.inl (hEj j h).1), .inl (.inl (hEj j h).2)⟩
  · obtain rfl : j = l := by omega
    exact ⟨.inr (by simp), .inr (by simp)⟩
end SimpleGraph
end
section
namespace SimpleGraph
section General
variable {V : Type*} {G : SimpleGraph V}
theorem PathOn.ofSeq {w : ℕ → V} {p q : ℕ} (hpq : p ≤ q) (hadj : ∀ i, p ≤ i → i < q → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, p ≤ i → i < j → j ≤ q → w i ≠ w j) :
    ∃ E, PathOn G {v | ∃ i, p ≤ i ∧ i ≤ q ∧ w i = v} E (w p) (w q) := by
  induction q, hpq using Nat.le_induction with
  | base =>
    refine ⟨∅, .nil, .nil, fun v => ?_, fun e => by simp⟩
    rw [Walk.support_nil, List.mem_singleton]
    exact ⟨fun h => ⟨p, le_rfl, le_rfl, h.symm⟩, fun ⟨i, h1, h2, h3⟩ => by
      rw [← h3, Nat.le_antisymm h2 h1]⟩
  | succ q hpq ih =>
    obtain ⟨E, h⟩ := ih (fun i h1 h2 => hadj i h1 (by omega)) (fun i j h1 h2 h3 => hinj i j h1 h2 (by omega))
    have h1 : PathOn G {w (q + 1)} ∅ (w (q + 1)) (w (q + 1)) := ⟨.nil, .nil, by simp, by simp⟩
    have h2 := h.join h1 (Set.disjoint_singleton_right.2 fun ⟨i, h1, h2, h3⟩ => hinj i (q + 1) h1 (by omega) le_rfl h3)
      (hadj q hpq (by omega))
    have : {v | ∃ i, p ≤ i ∧ i ≤ q + 1 ∧ w i = v} = {v | ∃ i, p ≤ i ∧ i ≤ q ∧ w i = v} ∪ {w (q + 1)} := by
      ext v
      constructor
      · rintro ⟨i, h1, h2, h3⟩
        rcases Nat.lt_or_ge q i with h | h
        · obtain rfl : i = q + 1 := by omega
          exact .inr h3.symm
        · exact .inl ⟨i, h1, h, h3⟩
      · rintro (⟨i, h1, h2, h3⟩ | h)
        · exact ⟨i, h1, by omega, h3⟩
        · exact ⟨q + 1, by omega, le_rfl, (Set.mem_singleton_iff.1 h).symm⟩
    rw [← this] at h2
    exact ⟨_, h2⟩
theorem PathOn.close {X : Set V} {E : Set (Sym2 V)} {x y : V} (h : PathOn G X E x y) (hyx : G.Adj y x)
    (hE : s(y, x) ∉ E) : CycleOn G X (insert s(y, x) E) := by
  obtain ⟨p, hp, hX, hpE⟩ := h
  refine ⟨y, .cons hyx p, (Walk.cons_isCycle_iff _ _).2 ⟨hp, fun h => hE ((hpE _).1 h)⟩, fun v => ?_, fun e => ?_⟩
  · rw [Walk.support_cons, List.mem_cons, ← hX]
    exact ⟨fun h => h.elim (fun h => h ▸ p.end_mem_support) id, .inr⟩
  · rw [Walk.edges_cons, List.mem_cons, hpE, Set.mem_insert_iff]
theorem PathOn.chain {Z : ℕ → Set V} {D : ℕ → Set (Sym2 V)} {x y : ℕ → V} {l : ℕ}
    (hp : ∀ j ≤ l, PathOn G (Z j) (D j) (x j) (y j)) (hZ : ∀ i j, i < j → j ≤ l → Disjoint (Z i) (Z j))
    (hadj : ∀ j < l, G.Adj (y j) (x (j + 1))) :
    ∃ E, PathOn G {v | ∃ j ≤ l, v ∈ Z j} E (x 0) (y l) ∧ (∀ j ≤ l, D j ⊆ E) ∧
      (∀ j < l, s(y j, x (j + 1)) ∈ E) ∧
      ∀ e ∈ E, (∃ j ≤ l, e ∈ D j) ∨ ∃ j < l, e = s(y j, x (j + 1)) := by
  induction l with
  | zero =>
    have : {v | ∃ j ≤ 0, v ∈ Z j} = Z 0 := by ext v; simp
    refine ⟨D 0, this ▸ hp 0 le_rfl, fun j hj => ?_, fun j hj => absurd hj (by omega), fun e he => .inl ⟨0, le_rfl, he⟩⟩
    obtain rfl : j = 0 := by omega
    exact subset_rfl
  | succ l ih =>
    obtain ⟨E, hE, h1, h2, h3⟩ := ih (fun j hj => hp j (by omega)) (fun i j hij hj => hZ i j hij (by omega))
      (fun j hj => hadj j (by omega))
    have hD : Disjoint {v | ∃ j ≤ l, v ∈ Z j} (Z (l + 1)) :=
      Set.disjoint_left.2 fun v ⟨j, hj, hv⟩ hv' => Set.disjoint_left.1 (hZ j (l + 1) (by omega) le_rfl) hv hv'
    have h := hE.join (hp (l + 1) le_rfl) hD (hadj l (by omega))
    have hun : {v | ∃ j ≤ l + 1, v ∈ Z j} = {v | ∃ j ≤ l, v ∈ Z j} ∪ Z (l + 1) := by
      ext v
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases Nat.lt_or_ge l j with h | h
        · obtain rfl : j = l + 1 := by omega
          exact .inr hv
        · exact .inl ⟨j, h, hv⟩
      · rintro (⟨j, hj, hv⟩ | hv)
        · exact ⟨j, by omega, hv⟩
        · exact ⟨l + 1, le_rfl, hv⟩
    rw [← hun] at h
    refine ⟨_, h, fun j hj e he => ?_, fun j hj => ?_, fun e he => ?_⟩
    · rcases Nat.lt_or_ge l j with h | h
      · obtain rfl : j = l + 1 := by omega
        exact .inl (.inr he)
      · exact .inl (.inl (h1 j h he))
    · rcases Nat.lt_or_ge j l with h | h
      · exact .inl (.inl (h2 j h))
      · obtain rfl : j = l := by omega
        exact .inr rfl
    · rcases he with (he | he) | he
      · rcases h3 e he with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
        · exact .inl ⟨j, by omega, h⟩
        · exact .inr ⟨j, by omega, h⟩
      · exact .inl ⟨l + 1, le_rfl, he⟩
      · exact .inr ⟨l, by omega, he⟩
end General
variable {n : ℕ} {S : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}
structure SpokeRing (S : Set (ZMod n)) (K : AddSubgroup (ZMod n)) (s : ZMod n) (N : ℕ)
    (w : ℕ → ZMod n ⊕ ZMod n) : Prop where
  four_le : 4 ≤ N
  even : Even N
  adj : ∀ i, (cyclicHaar S).Adj (w i) (w (i + 1))
  eq_iff : ∀ i j, w i = w j ↔ i % N = j % N
  mem_iff : ∀ v, v ∈ bicirculantPart K s ↔ ∃ i, w i = v
  isLeft : ∀ i, (w i).isLeft = decide (Even i)
def bicirculantCell (K : AddSubgroup (ZMod n)) (s c : ZMod n) : Set (ZMod n ⊕ ZMod n) :=
  {v | Sum.elim (fun x => x - c ∈ K) (fun y => y - s - c ∈ K) v}
def ringAt (w : ℕ → ZMod n ⊕ ZMod n) (c : ZMod n) (i : ℕ) : ZMod n ⊕ ZMod n :=
  (w i).map (· + c) (· + c)
theorem bicirculantCell_congr {c d : ZMod n} (h : c - d ∈ K) : bicirculantCell K s c = bicirculantCell K s d := by
  have key : ∀ x, x - c ∈ K ↔ x - d ∈ K := fun x => by
    rw [show x - d = x - c + (c - d) by abel]
    exact (K.add_mem_cancel_right h).symm
  ext v
  rcases v with v | v
  · exact key v
  · exact key (v - s)
theorem disjoint_bicirculantCell {c d : ZMod n} (h : c - d ∉ K) :
    Disjoint (bicirculantCell K s c) (bicirculantCell K s d) := by
  refine Set.disjoint_left.2 fun v hv hv' => h ?_
  rcases v with v | v
  · simpa using K.sub_mem (show v - d ∈ K from hv') (show v - c ∈ K from hv)
  · simpa using K.sub_mem (show v - s - d ∈ K from hv') (show v - s - c ∈ K from hv)
namespace SpokeRing
variable {R T : Set (ZMod n)} {a b c : ZMod n} {i j p q : ℕ}
theorem ringAt_adj (h : SpokeRing S K s N w) (R T : Set (ZMod n)) (c : ZMod n) (i : ℕ) :
    (bicirculant R S T).Adj (ringAt w c i) (ringAt w c (i + 1)) :=
  (bicirculantShift R S T c).map_adj (cyclicHaar_le_bicirculant R S T (h.adj i))
theorem ringAt_eq_iff (h : SpokeRing S K s N w) : ringAt w c i = ringAt w c j ↔ i % N = j % N := by
  rw [← h.eq_iff]
  exact (Function.Injective.sumMap (add_left_injective c) (add_left_injective c)).eq_iff
theorem mem_cell_iff (h : SpokeRing S K s N w) (v : ZMod n ⊕ ZMod n) :
    v ∈ bicirculantCell K s c ↔ ∃ i, ringAt w c i = v := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := (mem_image_shift (R := ∅) (S := ∅) (T := ∅) c v).2 hv
    obtain ⟨i, rfl⟩ := (h.mem_iff u).1 hu
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (mem_image_shift (R := ∅) (S := ∅) (T := ∅) c _).1 ⟨_, (h.mem_iff _).2 ⟨i, rfl⟩, rfl⟩
theorem ringAt_mem (h : SpokeRing S K s N w) (c : ZMod n) (i : ℕ) : ringAt w c i ∈ bicirculantCell K s c :=
  (h.mem_cell_iff _).2 ⟨i, rfl⟩
theorem exists_inl (h : SpokeRing S K s N w) (hi : Even i) : ∃ x, ∀ c, ringAt w c i = .inl (x + c) := by
  have h1 := h.isLeft i
  unfold ringAt
  rcases hw : w i with x | x
  · exact ⟨x, fun c => rfl⟩
  · simp [hw, hi] at h1
theorem exists_inr (h : SpokeRing S K s N w) (hi : Odd i) : ∃ x, ∀ c, ringAt w c i = .inr (x + c) := by
  have h1 := h.isLeft i
  unfold ringAt
  rcases hw : w i with x | x
  · simp [hw, Nat.not_even_iff_odd.2 hi] at h1
  · exact ⟨x, fun c => rfl⟩
theorem adj_left (h : SpokeRing S K s N w) (hi : Even i) (ha : a ∈ R) (ha0 : a ≠ 0) (c : ZMod n) :
    (bicirculant R S T).Adj (ringAt w c i) (ringAt w (c + a) i) := by
  obtain ⟨x, hx⟩ := h.exists_inl hi
  rw [hx, hx]
  have e : x + (c + a) - (x + c) = a := by abel
  exact ⟨fun h => ha0 (by rw [← e, ← h, sub_self]), .inl (by rwa [e])⟩
theorem adj_right (h : SpokeRing S K s N w) (hi : Odd i) (hb : b ∈ T) (hb0 : b ≠ 0) (c : ZMod n) :
    (bicirculant R S T).Adj (ringAt w c i) (ringAt w (c + b) i) := by
  obtain ⟨x, hx⟩ := h.exists_inr hi
  rw [hx, hx]
  have e : x + (c + b) - (x + c) = b := by abel
  exact ⟨fun h => hb0 (by rw [← e, ← h, sub_self]), .inl (by rwa [e])⟩
theorem exists_mem_window (h : SpokeRing S K s N w) (m i : ℕ) :
    ∃ j, m < j ∧ j ≤ m + N ∧ j % N = i % N := by
  have hN : 0 < N := by have := h.four_le; omega
  refine ⟨m + 1 + (i + N * (m + 1) - (m + 1)) % N, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (i + N * (m + 1) - (m + 1)) hN
    omega
  · have h1 : m + 1 ≤ N * (m + 1) := Nat.le_mul_of_pos_left _ hN
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m + 1 + (i + N * (m + 1) - (m + 1)) = i + N * (m + 1) by omega,
      Nat.add_mul_mod_self_left]
theorem parity (h : SpokeRing S K s N w) (hij : j % N = i % N) : Even j ↔ Even i := by
  have h1 := h.isLeft i
  rw [← (h.eq_iff j i).2 hij, h.isLeft j] at h1
  simpa using h1
theorem exists_shift (h : SpokeRing S K s N w) {k : ZMod n} (hk : k ∈ K) (hi : Odd i) (m : ℕ) :
    ∃ j, m < j ∧ j ≤ m + N ∧ Odd j ∧ ∀ c, ringAt w (c + k) i = ringAt w c j := by
  obtain ⟨x, hx⟩ := h.exists_inr hi
  have h1 : ringAt w k i ∈ bicirculantCell K s 0 := by
    have h2 := h.ringAt_mem 0 i
    rw [hx] at h2 ⊢
    have h3 : x + 0 - s - 0 ∈ K := h2
    change x + k - s - 0 ∈ K
    convert K.add_mem h3 hk using 1
    abel
  obtain ⟨j0, hj0⟩ := (h.mem_cell_iff _).1 h1
  obtain ⟨j, h2, h3, h4⟩ := h.exists_mem_window m j0
  have h5 : ringAt w 0 j = .inr (x + k) := by rw [(h.ringAt_eq_iff).2 h4, hj0, hx]
  have hj : Odd j := by
    by_contra hj
    obtain ⟨y, hy⟩ := h.exists_inl (Nat.not_odd_iff_even.1 hj)
    rw [hy] at h5
    exact Sum.inl_ne_inr h5
  refine ⟨j, h2, h3, hj, fun c => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_inr hj
  rw [hy, add_zero] at h5
  rw [hx, hy, Sum.inr_injective h5]
  congr 1
  abel
theorem arc (h : SpokeRing S K s N w) (R T : Set (ZMod n)) (c : ZMod n) (hpq : p ≤ q) (hq : q < p + N) :
    ∃ E, PathOn (bicirculant R S T) {v | ∃ i, p ≤ i ∧ i ≤ q ∧ ringAt w c i = v} E (ringAt w c p) (ringAt w c q) :=
  PathOn.ofSeq hpq (fun i _ _ => h.ringAt_adj R T c i) fun i j h1 h2 h3 h4 => by
    have h5 := (Nat.modEq_iff_dvd' h2.le).1 ((h.ringAt_eq_iff).1 h4)
    have := Nat.le_of_dvd (by omega) h5
    omega
theorem eq_of_window (h : SpokeRing S K s N w) (m : ℕ) (hi : m < i) (hi' : i ≤ m + N) (hj : m < j) (hj' : j ≤ m + N)
    (hij : ringAt w c i = ringAt w c j) : i = j := by
  have h1 := (h.ringAt_eq_iff).1 hij
  rcases Nat.lt_trichotomy i j with h2 | h2 | h2
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1)
    omega
  · exact h2
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1.symm)
    omega
theorem mem_cell_window (h : SpokeRing S K s N w) (m : ℕ) (v : ZMod n ⊕ ZMod n) :
    v ∈ bicirculantCell K s c ↔ ∃ i, m < i ∧ i ≤ m + N ∧ ringAt w c i = v := by
  rw [h.mem_cell_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h.exists_mem_window m i
    exact ⟨j, h1, h2, (h.ringAt_eq_iff).2 h3⟩
  · rintro ⟨i, -, -, h1⟩
    exact ⟨i, h1⟩
theorem ringAt_adj_place (h : SpokeRing S K s N w) (R T : Set (ZMod n)) (c : ZMod n) (hj : j = i + 1 ∨ j = i + N - 1) :
    (bicirculant R S T).Adj (ringAt w c i) (ringAt w c j) := by
  rcases hj with rfl | rfl
  · exact h.ringAt_adj R T c i
  · have h4 := h.four_le
    have h1 := (h.ringAt_adj R T c (i + N - 1)).symm
    rwa [show i + N - 1 + 1 = i + N by omega,
      show ringAt w c (i + N) = ringAt w c i from (h.ringAt_eq_iff).2 (by simp)] at h1
theorem isLeft_ringAt (h : SpokeRing S K s N w) (hi : Even i) : (ringAt w c i).isLeft := by
  obtain ⟨x, hx⟩ := h.exists_inl hi
  rw [hx]; rfl
theorem isRight_ringAt (h : SpokeRing S K s N w) (hi : Odd i) : (ringAt w c i).isRight := by
  obtain ⟨x, hx⟩ := h.exists_inr hi
  rw [hx]; rfl
end SpokeRing
theorem CycleOn.hasRichCycle {R T : Set (ZMod n)} {E : Set (Sym2 (ZMod n ⊕ ZMod n))}
    (hE : CycleOn (bicirculant R S T) (bicirculantPart K s) E) {p q p' q' r t r' t' : ZMod n ⊕ ZMod n}
    (h1 : s(p, q) ∈ E) (h2 : s(p', q') ∈ E) (h12 : s(p, q) ≠ s(p', q')) (h3 : s(r, t) ∈ E) (h4 : s(r', t') ∈ E)
    (h34 : s(r, t) ≠ s(r', t')) (hl : p.isLeft ∧ q.isLeft ∧ p'.isLeft ∧ q'.isLeft)
    (hr : r.isRight ∧ t.isRight ∧ r'.isRight ∧ t'.isRight) : HasRichCycle R S T K s := by
  obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩, ⟨p', rfl⟩, q', rfl⟩ := And.imp Sum.isLeft_iff.1
    (And.imp Sum.isLeft_iff.1 (And.imp Sum.isLeft_iff.1 Sum.isLeft_iff.1)) hl
  obtain ⟨⟨r, rfl⟩, ⟨t, rfl⟩, ⟨r', rfl⟩, t', rfl⟩ := And.imp Sum.isRight_iff.1
    (And.imp Sum.isRight_iff.1 (And.imp Sum.isRight_iff.1 Sum.isRight_iff.1)) hr
  exact ⟨E, hE, ⟨p, q, p', q', h1, h2, h12⟩, r, t, r', t', h3, h4, h34⟩
theorem iUnion_cell_eq {a : ZMod n} {l : ℕ} (hcov : ∀ x, x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ j ≤ l, x - j • a ∈ K) :
    {v | ∃ j ≤ l, v ∈ bicirculantCell K s (j • a)} = bicirculantPart (K ⊔ AddSubgroup.zmultiples a) s := by
  ext v
  rcases v with v | v
  · exact (hcov v).symm
  · exact (hcov (v - s)).symm
theorem exists_spokeRing [NeZero n] {s t : ZMod n} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) :
    ∃ N w, SpokeRing S (HaarPath.diffSpan S) s N w := by
  classical
  let K := HaarPath.diffSpan S
  let φ : ZMod (Nat.card K) ≃+ K := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic K)
  have : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  have hK2 : 2 ≤ Nat.card K := by
    have : Nontrivial K := ⟨⟨⟨s - t, HaarPath.sub_mem_diffSpan hs ht⟩, 0, fun h => hst
      (sub_eq_zero.1 (congrArg Subtype.val h))⟩⟩
    exact Finite.one_lt_card
  let S' : Set (ZMod (Nat.card K)) := {x | s + φ x ∈ S}
  have h0 : (0 : ZMod (Nat.card K)) ∈ S' := by simpa [S'] using hs
  have hcl : AddSubgroup.closure {d | ∃ x ∈ S', ∃ y ∈ S', d = x - y} = ⊤ := by
    refine top_unique fun x _ => ?_
    have key : ∀ d (hd : d ∈ HaarPath.diffSpan S),
        φ.symm ⟨d, hd⟩ ∈ AddSubgroup.closure {d | ∃ x ∈ S', ∃ y ∈ S', d = x - y} := by
      intro d hd
      induction hd using AddSubgroup.closure_induction with
      | mem d hd =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hd
        refine AddSubgroup.subset_closure ⟨φ.symm ⟨x - s, HaarPath.sub_mem_diffSpan hx hs⟩, ?_,
          φ.symm ⟨y - s, HaarPath.sub_mem_diffSpan hy hs⟩, ?_, ?_⟩
        · simpa [S'] using hx
        · simpa [S'] using hy
        · rw [← map_sub]
          congr 1
          exact Subtype.ext (by simp)
      | zero => convert AddSubgroup.zero_mem _; exact map_zero φ.symm
      | add d e hd he h1 h2 =>
        convert AddSubgroup.add_mem _ h1 h2 using 1
        rw [← map_add]; rfl
      | neg d hd h1 =>
        convert AddSubgroup.neg_mem _ h1 using 1
        rw [← map_neg]; rfl
    simpa using key (φ x) (φ x).2
  have : Nontrivial (ZMod (Nat.card K) ⊕ ZMod (Nat.card K)) :=
    ⟨.inl 0, .inr 0, by simp⟩
  obtain ⟨c, hc⟩ := (isHamiltonian_cyclicHaar_of_connected hK2
    (connected_cyclicHaar_of_closure h0 hcl)).exists_isHamiltonianCycle (.inl 0)
  let f : ZMod (Nat.card K) ⊕ ZMod (Nat.card K) → ZMod n ⊕ ZMod n :=
    Sum.map (fun x => (φ x : ZMod n)) (fun y => s + φ y)
  have hf : Function.Injective f := Function.Injective.sumMap
    (fun x y h => φ.injective (Subtype.ext h)) (fun x y h => φ.injective (Subtype.ext (add_left_cancel h)))
  have hfadj : ∀ x y, (cyclicHaar S').Adj x y → (cyclicHaar S).Adj (f x) (f y) := by
    rintro (x | x) (y | y) h
    · exact h
    · change s + (φ y : ZMod n) - φ x ∈ S
      have : s + (φ (y - x) : ZMod n) ∈ S := h
      rwa [map_sub, AddSubgroup.coe_sub, ← add_sub_assoc] at this
    · change s + (φ x : ZMod n) - φ y ∈ S
      have : s + (φ (x - y) : ZMod n) ∈ S := h
      rwa [map_sub, AddSubgroup.coe_sub, ← add_sub_assoc] at this
    · exact h
  have hlen : c.length = 2 * Nat.card K := by
    rw [hc.length_eq, Fintype.card_sum, ZMod.card]; omega
  have hside : ∀ i ≤ c.length, (c.getVert i).isLeft = decide (Even i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := c.adj_getVert_succ (i := i) (by omega)
      revert h1 h2
      rcases c.getVert i with x | x <;> rcases c.getVert (i + 1) with y | y <;> intro h1 h2
      · exact h2.elim
      · simp_all [Nat.even_add_one]
      · simp_all
      · exact h2.elim
  have hL : 0 < c.length := by omega
  have hNe : Even c.length := hlen ▸ even_two_mul _
  have hinj : ∀ i j, i < c.length → j < c.length → c.getVert i = c.getVert j → i = j := fun i j hi hj h =>
    hc.isCycle.getVert_injOn' (show i ≤ c.length - 1 by omega) (show j ≤ c.length - 1 by omega) h
  have hpar : ∀ i, Even (i % c.length) ↔ Even i := fun i => by
    rw [Nat.even_iff, Nat.even_iff, Nat.mod_mod_of_dvd _ hNe.two_dvd]
  refine ⟨c.length, fun i => f (c.getVert (i % c.length)), by omega, hNe, fun i => hfadj _ _ ?_, fun i j => ?_,
    fun v => ?_, fun i => ?_⟩
  · have h1 := c.adj_getVert_succ (Nat.mod_lt i hL)
    rcases Nat.lt_or_ge (i % c.length + 1) c.length with h | h
    · rwa [Nat.add_mod i 1, Nat.mod_eq_of_lt (show 1 < c.length by omega), Nat.mod_eq_of_lt h]
    · have h2 : i % c.length + 1 = c.length := by have := Nat.mod_lt i hL; omega
      rw [h2, c.getVert_length] at h1
      rwa [Nat.add_mod i 1, Nat.mod_eq_of_lt (show 1 < c.length by omega), h2, Nat.mod_self, c.getVert_zero]
  · exact ⟨fun h => hinj _ _ (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) (hf h), fun h => by simp only [h]⟩
  · constructor
    · intro hv
      obtain ⟨x, rfl⟩ : ∃ x, f x = v := by
        rcases v with v | v
        · exact ⟨.inl (φ.symm ⟨v, hv⟩), by simp [f]⟩
        · exact ⟨.inr (φ.symm ⟨v - s, hv⟩), by simp [f]⟩
      obtain ⟨i, hi, hil⟩ := (Walk.mem_support_iff_exists_getVert).1 (hc.mem_support x)
      refine ⟨i, congrArg f ?_⟩
      rcases Nat.lt_or_ge i c.length with h | h
      · rwa [Nat.mod_eq_of_lt h]
      · obtain rfl : i = c.length := by omega
        rw [c.getVert_length] at hi
        rw [Nat.mod_self, c.getVert_zero, hi]
    · rintro ⟨i, -, rfl⟩
      rcases c.getVert (i % c.length) with x | x
      · exact (φ x).2
      · change s + (φ x : ZMod n) - s ∈ K
        simp
  · have h1 := hside (i % c.length) (Nat.mod_lt _ hL).le
    simp only [hpar] at h1
    rw [← h1]
    rcases c.getVert (i % c.length) with x | x <;> rfl
end SimpleGraph
end
section
namespace SimpleGraph
section General
variable {V : Type*} {G : SimpleGraph V} {X : Set V} {E : Set (Sym2 V)} {x y u : V}
theorem PathOn.split (h : PathOn G X E x u) (hy : y ∈ X) (hyx : y ≠ x) :
    ∃ v X₁ X₂ E₁ E₂, PathOn G X₁ E₁ x v ∧ PathOn G X₂ E₂ y u ∧ Disjoint X₁ X₂ ∧ X = X₁ ∪ X₂ ∧
      E = E₁ ∪ E₂ ∪ {s(v, y)} ∧ s(v, y) ∉ E₁ ∪ E₂ := by
  obtain ⟨p, hp, hX, hE⟩ := h
  induction p generalizing X E with
  | nil => exact absurd (List.mem_singleton.1 ((hX y).2 hy)) hyx
  | @cons x z u hxz p ih =>
    have hp' := (Walk.cons_isPath_iff _ _).1 hp
    have hXe : X = {x} ∪ {v | v ∈ p.support} := by
      ext v; rw [← hX, Walk.support_cons, List.mem_cons]; rfl
    have hEe : E = {s(x, z)} ∪ {e | e ∈ p.edges} := by
      ext e; rw [← hE, Walk.edges_cons, List.mem_cons]; rfl
    have hxp : ∀ {t}, s(x, t) ∉ p.edges := fun h => hp'.2 (p.fst_mem_support_of_mem_edges h)
    by_cases hyz : y = z
    · subst hyz
      refine ⟨x, {x}, {v | v ∈ p.support}, ∅, {e | e ∈ p.edges}, ⟨.nil, .nil, by simp, by simp⟩,
        ⟨p, hp'.1, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, Set.disjoint_singleton_left.2 hp'.2, hXe, ?_, ?_⟩
      · rw [hEe, Set.empty_union, Set.union_comm]
      · rw [Set.empty_union]; exact hxp
    · have hyp : y ∈ {v | v ∈ p.support} := by
        rw [hXe] at hy; exact hy.resolve_left hyx
      obtain ⟨v, X₁, X₂, E₁, E₂, h1, h2, h3, h4, h5, h6⟩ :=
        ih (X := {v | v ∈ p.support}) (E := {e | e ∈ p.edges}) hyp hyz hp'.1 (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      have hx1 : x ∉ X₁ := fun h => hp'.2 (show x ∈ {v | v ∈ p.support} from h4 ▸ .inl h)
      have hx2 : x ∉ X₂ := fun h => hp'.2 (show x ∈ {v | v ∈ p.support} from h4 ▸ .inr h)
      have h7 : PathOn G {x} ∅ x x := ⟨.nil, .nil, by simp, by simp⟩
      refine ⟨v, _, X₂, _, E₂, h7.join h1 (Set.disjoint_singleton_left.2 hx1) hxz, h2,
        Set.disjoint_union_left.2 ⟨Set.disjoint_singleton_left.2 hx2, h3⟩, ?_, ?_, ?_⟩
      · rw [hXe, h4, Set.union_assoc]
      · rw [hEe, h5]
        ext e
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        tauto
      · rintro ((h | h) | h)
        · exact h.elim (fun h => h.elim) fun h => h6 (.inl h)
        · have h8 : s(v, y) ∈ p.edges := show s(v, y) ∈ {e | e ∈ p.edges} from h5 ▸ .inr rfl
          rw [Set.mem_singleton_iff.1 h] at h8
          exact hxp h8
        · exact h6 (.inr h)
theorem CycleOn.rotate (h : CycleOn G X E) (he : s(x, u) ∈ E) (hy : y ∈ X) (hxy : G.Adj x y) :
    ∃ v, s(y, v) ∈ E ∧ PathOn G X ((E \ {s(x, u)}) \ {s(y, v)} ∪ {s(x, y)}) u v := by
  obtain ⟨v, X₁, X₂, E₁, E₂, h1, h2, h3, h4, h5, h6⟩ := (h.pathOn he).split hy hxy.ne'
  have hv : s(y, v) ∈ E \ {s(x, u)} := by rw [h5, Sym2.eq_swap]; exact .inr rfl
  refine ⟨v, hv.1, ?_⟩
  have h7 := h2.symm.join h1 h3.symm hxy.symm
  rw [Set.union_comm X₂, ← h4] at h7
  convert h7 using 1
  rw [h5]
  ext e
  have h8 : e ∈ E₁ ∪ E₂ → e ≠ s(v, y) := fun h h' => h6 (h' ▸ h)
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Sym2.eq_swap (a := y)] at h8 ⊢
  tauto
end General
variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}
def ringEdges (w : ℕ → ZMod n ⊕ ZMod n) (c : ZMod n) : Set (Sym2 (ZMod n ⊕ ZMod n)) :=
  {e | ∃ p, e = s(ringAt w c p, ringAt w c (p + 1))}
def RingFree (w : ℕ → ZMod n ⊕ ZMod n) (E : Set (Sym2 (ZMod n ⊕ ZMod n))) (c : ZMod n) (p : ℕ) : Prop :=
  ∀ e, ringAt w c p ∈ e → (e ∈ E ↔ e ∈ ringEdges w c)
def IsStep (e : Sym2 (ZMod n ⊕ ZMod n)) : Prop :=
  (∃ x y, e = s(.inl x, .inl y)) ∨ ∃ x y, e = s(.inr x, .inr y)
namespace SpokeRing
variable {c d c₁ c₂ d₁ d₂ d₃ : ZMod n} {p q x u : ℕ} {U : Set (ZMod n ⊕ ZMod n)} {E : Set (Sym2 (ZMod n ⊕ ZMod n))}
theorem mem_cell_of_mem_ringEdges (h : SpokeRing S K s N w) {e : Sym2 (ZMod n ⊕ ZMod n)} (he : e ∈ ringEdges w c)
    {v : ZMod n ⊕ ZMod n} (hv : v ∈ e) : v ∈ bicirculantCell K s c := by
  obtain ⟨p, rfl⟩ := he
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact h.ringAt_mem _ _
theorem not_isStep (h : SpokeRing S K s N w) {e : Sym2 (ZMod n ⊕ ZMod n)} (he : e ∈ ringEdges w c) : ¬ IsStep e := by
  obtain ⟨p, rfl⟩ := he
  rcases Nat.even_or_odd p with hp | hp
  · obtain ⟨x, hx⟩ := h.exists_inl hp
    obtain ⟨y, hy⟩ := h.exists_inr hp.add_one
    rw [hx, hy]
    rintro (⟨z, t, h1⟩ | ⟨z, t, h1⟩) <;> simp at h1
  · obtain ⟨x, hx⟩ := h.exists_inr hp
    obtain ⟨y, hy⟩ := h.exists_inl hp.add_one
    rw [hx, hy]
    rintro (⟨z, t, h1⟩ | ⟨z, t, h1⟩) <;> simp at h1
theorem mem_ringEdges_iff (h : SpokeRing S K s N w) (z : ZMod n ⊕ ZMod n) :
    s(ringAt w c p, z) ∈ ringEdges w c ↔ z = ringAt w c (p + 1) ∨ z = ringAt w c (p + N - 1) := by
  have h4 := h.four_le
  have hper : ∀ q, ringAt w c (q + N) = ringAt w c q := fun q => (h.ringAt_eq_iff).2 (by simp)
  constructor
  · rintro ⟨q, hq⟩
    rcases Sym2.eq_iff.1 hq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · refine .inl ((h.ringAt_eq_iff).2 ?_)
      rw [Nat.add_mod, ← (h.ringAt_eq_iff).1 h1, ← Nat.add_mod]
    · refine .inr ((h.ringAt_eq_iff).2 ?_)
      have h2 := (h.ringAt_eq_iff).1 h1
      rw [show p + N - 1 = p + (N - 1) by omega, Nat.add_mod p, h2, ← Nat.add_mod,
        show q + 1 + (N - 1) = q + N by omega, Nat.add_mod_right]
  · rintro (rfl | rfl)
    · exact ⟨p, rfl⟩
    · refine ⟨p + N - 1, ?_⟩
      rw [show p + N - 1 + 1 = p + N by omega, hper]
      exact Sym2.eq_swap
theorem cycleOn_ring (h : SpokeRing S K s N w) (R T : Set (ZMod n)) (c : ZMod n) :
    CycleOn (bicirculant R S T) (bicirculantCell K s c) (ringEdges w c) := by
  have h4 := h.four_le
  have key : ∀ q, q < N → ∃ E, PathOn (bicirculant R S T) {v | ∃ i, i ≤ q ∧ ringAt w c i = v} E
      (ringAt w c 0) (ringAt w c q) ∧ ∀ e, e ∈ E ↔ ∃ i < q, e = s(ringAt w c i, ringAt w c (i + 1)) := by
    intro q hq
    induction q with
    | zero => exact ⟨∅, ⟨.nil, .nil, fun v => by simp [eq_comm], by simp⟩, by simp⟩
    | succ q ih =>
      obtain ⟨E, h1, h2⟩ := ih (by omega)
      have h3 : PathOn (bicirculant R S T) {ringAt w c (q + 1)} ∅ (ringAt w c (q + 1)) (ringAt w c (q + 1)) :=
        ⟨.nil, .nil, by simp, by simp⟩
      have h5 := h1.join h3 (Set.disjoint_singleton_right.2 fun ⟨i, hi, hi'⟩ => by
        have h6 := (h.ringAt_eq_iff).1 hi'
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hq] at h6
        omega) (h.ringAt_adj R T c q)
      refine ⟨_, h5.congr fun v => ?_, fun e => ?_⟩
      · constructor
        · rintro ⟨i, hi, hi'⟩
          rcases Nat.lt_or_ge q i with h6 | h6
          · obtain rfl : i = q + 1 := by omega
            exact .inr hi'.symm
          · exact .inl ⟨i, h6, hi'⟩
        · rintro (⟨i, hi, hi'⟩ | h6)
          · exact ⟨i, by omega, hi'⟩
          · exact ⟨q + 1, le_rfl, (Set.mem_singleton_iff.1 h6).symm⟩
      · rw [Set.union_empty, Set.mem_union, h2, Set.mem_singleton_iff]
        constructor
        · rintro (⟨i, hi, hi'⟩ | h6)
          · exact ⟨i, by omega, hi'⟩
          · exact ⟨q, by omega, h6⟩
        · rintro ⟨i, hi, hi'⟩
          rcases Nat.lt_or_ge i q with h6 | h6
          · exact .inl ⟨i, h6, hi'⟩
          · obtain rfl : i = q := by omega
            exact .inr hi'
  obtain ⟨E, h1, h2⟩ := key (N - 1) (by omega)
  have hN : ringAt w c (N - 1 + 1) = ringAt w c 0 := (h.ringAt_eq_iff).2 (by
    rw [Nat.sub_add_cancel (by omega)]; simp)
  have hadj := h.ringAt_adj R T c (N - 1)
  rw [hN] at hadj
  have hinj : ∀ {i j}, i < N → j < N → ringAt w c i = ringAt w c j → i = j := fun hi hj h3 => by
    have := (h.ringAt_eq_iff).1 h3
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  have h3 := h1.close hadj (by
    rw [h2]
    rintro ⟨i, hi, hi'⟩
    rcases Sym2.eq_iff.1 hi' with ⟨h5, -⟩ | ⟨h5, h6⟩
    · have := hinj (by omega) (by omega) h5; omega
    · have := hinj (by omega) (by omega) h5
      have := hinj (by omega) (by omega) h6
      omega)
  have hX : {v | ∃ i, i ≤ N - 1 ∧ ringAt w c i = v} = bicirculantCell K s c := by
    ext v
    rw [h.mem_cell_iff]
    constructor
    · rintro ⟨i, -, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      have := Nat.mod_lt i (show 0 < N by omega)
      exact ⟨i % N, by omega, hi ▸ (h.ringAt_eq_iff).2 (Nat.mod_mod _ _)⟩
  have hE : insert s(ringAt w c (N - 1), ringAt w c 0) E = ringEdges w c := by
    ext e
    rw [Set.mem_insert_iff, h2]
    constructor
    · rintro (rfl | ⟨i, -, hi⟩)
      · exact ⟨N - 1, by rw [hN]⟩
      · exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      have h5 := Nat.mod_lt i (show 0 < N by omega)
      have h6 : ringAt w c i = ringAt w c (i % N) := (h.ringAt_eq_iff).2 (Nat.mod_mod _ _).symm
      have h7 : ringAt w c (i + 1) = ringAt w c (i % N + 1) := (h.ringAt_eq_iff).2 (by simp)
      rw [h6, h7]
      rcases Nat.lt_or_ge (i % N) (N - 1) with h8 | h8
      · exact .inr ⟨_, h8, rfl⟩
      · have h9 : i % N = N - 1 := by omega
        rw [h9, hN]
        exact .inl rfl
  rwa [hX, hE] at h3
set_option maxHeartbeats 900000 in
theorem exists_grow (h : SpokeRing S K s N w) (hE : CycleOn (bicirculant R S T) U E)
    (hU₁ : bicirculantCell K s c₁ ⊆ U) (hU₂ : bicirculantCell K s c₂ ⊆ U)
    (hc : Disjoint (bicirculantCell K s c₁) (bicirculantCell K s c₂))
    (hd₁ : Disjoint U (bicirculantCell K s d₁)) (hd₂ : Disjoint U (bicirculantCell K s d₂))
    (hd : Disjoint (bicirculantCell K s d₁) (bicirculantCell K s d₂))
    (hf₁ : RingFree w E c₁ x) (hf₂ : RingFree w E c₂ x) (hu : u = x + 1 ∨ u = x + N - 1)
    (hx : (bicirculant R S T).Adj (ringAt w c₁ x) (ringAt w c₂ x))
    (hx' : (bicirculant R S T).Adj (ringAt w d₁ x) (ringAt w d₂ x))
    (h₁ : ∀ v, v = x + 1 ∨ v = x + N - 1 → (bicirculant R S T).Adj (ringAt w c₁ v) (ringAt w d₁ v))
    (h₂ : (bicirculant R S T).Adj (ringAt w c₂ u) (ringAt w d₂ u)) :
    ∃ E' v, (v = x + 1 ∨ v = x + N - 1) ∧
      CycleOn (bicirculant R S T) (U ∪ (bicirculantCell K s d₁ ∪ bicirculantCell K s d₂)) E' ∧
      (∀ e ∈ E, IsStep e → e ∈ E') ∧
      (∀ c p, ringAt w c p ∈ U → ringAt w c p ≠ ringAt w c₁ x → ringAt w c p ≠ ringAt w c₁ v →
        ringAt w c p ≠ ringAt w c₂ x → ringAt w c p ≠ ringAt w c₂ u → RingFree w E c p → RingFree w E' c p) ∧
      (∀ p, ringAt w d₁ p ≠ ringAt w d₁ x → ringAt w d₁ p ≠ ringAt w d₁ v → RingFree w E' d₁ p) ∧
      ∀ p, ringAt w d₂ p ≠ ringAt w d₂ x → ringAt w d₂ p ≠ ringAt w d₂ u → RingFree w E' d₂ p := by
  have hring : ∀ c v, v = x + 1 ∨ v = x + N - 1 → s(ringAt w c x, ringAt w c v) ∈ ringEdges w c :=
    fun c v hv => (h.mem_ringEdges_iff _).2 (hv.imp (congrArg _) (congrArg _))
  have hA₂ := hring c₂ u hu
  have he : s(ringAt w c₂ x, ringAt w c₂ u) ∈ E := (hf₂ _ (Sym2.mem_mk_left _ _)).2 hA₂
  obtain ⟨v', hv', hP⟩ := hE.rotate he (hU₁ (h.ringAt_mem _ _)) hx.symm
  obtain ⟨v, hv, rfl⟩ : ∃ v, (v = x + 1 ∨ v = x + N - 1) ∧ ringAt w c₁ v = v' := by
    rcases (h.mem_ringEdges_iff _).1 ((hf₁ _ (Sym2.mem_mk_left _ _)).1 hv') with rfl | rfl
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩
  have hA₁ := hring c₁ v hv
  have hB₁ := hring d₁ v hv
  have hB₂ := hring d₂ u hu
  have hQ := ((h.cycleOn_ring R T d₂).pathOn hB₂).symm.join ((h.cycleOn_ring R T d₁).pathOn hB₁) hd.symm hx'.symm
  have hUd : Disjoint U (bicirculantCell K s d₂ ∪ bicirculantCell K s d₁) := Set.disjoint_union_right.2 ⟨hd₂, hd₁⟩
  have hC := hP.cycleOn hQ hUd h₂ (h₁ v hv) (.inl fun h1 =>
    Set.disjoint_left.1 hc (h.ringAt_mem c₁ v) (h1 ▸ h.ringAt_mem c₂ u))
  rw [Set.union_comm (bicirculantCell K s d₂)] at hC
  refine ⟨_, v, hv, hC, fun e h1 h2 => ?_, fun c p hcU h1 h2 h3 h5 h6 e h7 => ?_, fun p h1 h2 e h7 => ?_,
    fun p h1 h2 e h7 => ?_⟩
  · refine .inl (.inl (.inl ⟨⟨h1, fun h3 => ?_⟩, fun h3 => ?_⟩))
    · exact h.not_isStep hA₂ (h3 ▸ h2)
    · exact h.not_isStep hA₁ (h3 ▸ h2)
  all_goals
    have hne : ∀ a b, _ ≠ a → _ ≠ b → e ≠ s(a, b) := fun a b h8 h9 h10 =>
      (Sym2.mem_iff.1 (h10 ▸ h7)).elim h8 h9
  · have k1 : ∀ i, ringAt w c p ≠ ringAt w d₁ i := fun i h8 =>
      Set.disjoint_left.1 hd₁ hcU (h8 ▸ h.ringAt_mem d₁ i)
    have k2 : ∀ i, ringAt w c p ≠ ringAt w d₂ i := fun i h8 =>
      Set.disjoint_left.1 hd₂ hcU (h8 ▸ h.ringAt_mem d₂ i)
    have k3 : e ∉ ringEdges w d₁ := fun h8 => Set.disjoint_left.1 hd₁ hcU (h.mem_cell_of_mem_ringEdges h8 h7)
    have k4 : e ∉ ringEdges w d₂ := fun h8 => Set.disjoint_left.1 hd₂ hcU (h.mem_cell_of_mem_ringEdges h8 h7)
    rw [← h6 e h7]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, k3, k4, hne _ _ h3 h5,
      hne _ _ h1 h2, hne _ _ h3 h1, hne _ _ (k2 x) (k1 x), hne _ _ h5 (k2 u), hne _ _ h2 (k1 v)]
    tauto
  · have k1 : ∀ c i, ringAt w c i ∈ U → ringAt w d₁ p ≠ ringAt w c i := fun c i h8 h9 =>
      Set.disjoint_left.1 hd₁ h8 (h9 ▸ h.ringAt_mem d₁ p)
    have k2 : ∀ i, ringAt w d₁ p ≠ ringAt w d₂ i := fun i h8 =>
      Set.disjoint_left.1 hd (h.ringAt_mem d₁ p) (h8 ▸ h.ringAt_mem d₂ i)
    have k3 : e ∉ E := fun h8 => by
      obtain ⟨_, t, -, hX, hD⟩ := hE
      exact Set.disjoint_left.1 hd₁ ((hX _).1 (t.mem_support_of_mem_edges ((hD _).2 h8) h7)) (h.ringAt_mem d₁ p)
    have k4 : e ∉ ringEdges w d₂ := fun h8 =>
      Set.disjoint_left.1 hd (h.ringAt_mem d₁ p) (h.mem_cell_of_mem_ringEdges h8 h7)
    have j1 := k1 _ _ (hU₁ (h.ringAt_mem c₁ x))
    have j2 := k1 _ _ (hU₁ (h.ringAt_mem c₁ v))
    have j3 := k1 _ _ (hU₂ (h.ringAt_mem c₂ x))
    have j4 := k1 _ _ (hU₂ (h.ringAt_mem c₂ u))
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, k3, k4, hne _ _ j3 j1,
      hne _ _ h1 h2, hne _ _ (k2 x) h1, hne _ _ j4 (k2 u), hne _ _ j2 h2]
    tauto
  · have k1 : ∀ c i, ringAt w c i ∈ U → ringAt w d₂ p ≠ ringAt w c i := fun c i h8 h9 =>
      Set.disjoint_left.1 hd₂ h8 (h9 ▸ h.ringAt_mem d₂ p)
    have k2 : ∀ i, ringAt w d₂ p ≠ ringAt w d₁ i := fun i h8 =>
      Set.disjoint_left.1 hd (h.ringAt_mem d₁ i) (h8 ▸ h.ringAt_mem d₂ p)
    have k3 : e ∉ E := fun h8 => by
      obtain ⟨_, t, -, hX, hD⟩ := hE
      exact Set.disjoint_left.1 hd₂ ((hX _).1 (t.mem_support_of_mem_edges ((hD _).2 h8) h7)) (h.ringAt_mem d₂ p)
    have k4 : e ∉ ringEdges w d₁ := fun h8 =>
      Set.disjoint_left.1 hd (h.mem_cell_of_mem_ringEdges h8 h7) (h.ringAt_mem d₂ p)
    have j1 := k1 _ _ (hU₁ (h.ringAt_mem c₁ x))
    have j2 := k1 _ _ (hU₁ (h.ringAt_mem c₁ v))
    have j3 := k1 _ _ (hU₂ (h.ringAt_mem c₂ x))
    have j4 := k1 _ _ (hU₂ (h.ringAt_mem c₂ u))
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, k3, k4, hne _ _ j3 j1,
      hne _ _ h1 h2, hne _ _ h1 (k2 x), hne _ _ j4 h2, hne _ _ j2 (k2 v)]
    tauto
theorem exists_corner (h : SpokeRing S K s N w) (hE : CycleOn (bicirculant R S T) U E)
    (hU : bicirculantCell K s d ⊆ U) (hd₁ : Disjoint U (bicirculantCell K s d₁))
    (hd₂ : Disjoint U (bicirculantCell K s d₂)) (hd₃ : Disjoint U (bicirculantCell K s d₃))
    (h₁₂ : Disjoint (bicirculantCell K s d₁) (bicirculantCell K s d₂))
    (h₁₃ : Disjoint (bicirculantCell K s d₁) (bicirculantCell K s d₃))
    (h₂₃ : Disjoint (bicirculantCell K s d₂) (bicirculantCell K s d₃))
    (hu : u = x + 1 ∨ u = x + N - 1) (he : s(ringAt w d x, ringAt w d u) ∈ E)
    (a₁ : (bicirculant R S T).Adj (ringAt w d x) (ringAt w d₁ x))
    (a₂ : (bicirculant R S T).Adj (ringAt w d₁ u) (ringAt w d₂ u))
    (a₃ : (bicirculant R S T).Adj (ringAt w d₂ x) (ringAt w d₃ x))
    (a₄ : (bicirculant R S T).Adj (ringAt w d₃ u) (ringAt w d u)) :
    ∃ E', CycleOn (bicirculant R S T) (U ∪ (bicirculantCell K s d₁ ∪ bicirculantCell K s d₂ ∪ bicirculantCell K s d₃))
      E' ∧
      (∀ e ∈ E, IsStep e → e ∈ E') ∧
      (s(ringAt w d x, ringAt w d₁ x) ∈ E' ∧ s(ringAt w d₁ u, ringAt w d₂ u) ∈ E' ∧
        s(ringAt w d₂ x, ringAt w d₃ x) ∈ E' ∧ s(ringAt w d u, ringAt w d₃ u) ∈ E') ∧
      (∀ c p, ringAt w c p ∈ U → ringAt w c p ≠ ringAt w d x → ringAt w c p ≠ ringAt w d u →
        RingFree w E c p → RingFree w E' c p) ∧
      ∀ c, c = d₁ ∨ c = d₂ ∨ c = d₃ → ∀ p, ringAt w c p ≠ ringAt w c x → ringAt w c p ≠ ringAt w c u →
        RingFree w E' c p := by
  have hring : ∀ c, s(ringAt w c x, ringAt w c u) ∈ ringEdges w c :=
    fun c => (h.mem_ringEdges_iff _).2 (hu.imp (congrArg _) (congrArg _))
  have hQ := (((h.cycleOn_ring R T d₁).pathOn (hring d₁)).join ((h.cycleOn_ring R T d₂).pathOn (hring d₂)).symm h₁₂
    a₂).join ((h.cycleOn_ring R T d₃).pathOn (hring d₃)) (Set.disjoint_union_left.2 ⟨h₁₃, h₂₃⟩) a₃
  have hC := (hE.pathOn he).cycleOn hQ
    (Set.disjoint_union_right.2 ⟨Set.disjoint_union_right.2 ⟨hd₁, hd₂⟩, hd₃⟩) a₁ a₄.symm
    (.inl (h.ringAt_adj_place R T d hu).ne)
  have hdis : ∀ {c c'}, Disjoint (bicirculantCell K s c) (bicirculantCell K s c') →
      ∀ i j, ringAt w c i ≠ ringAt w c' j := fun h1 i j h2 =>
    Set.disjoint_left.1 h1 (h.ringAt_mem _ i) (h2 ▸ h.ringAt_mem _ j)
  have hdU : ∀ {c}, Disjoint U (bicirculantCell K s c) → ∀ i j, ringAt w c i ≠ ringAt w d j := fun h1 i j h2 =>
    Set.disjoint_left.1 h1 (hU (h.ringAt_mem d j)) (h2 ▸ h.ringAt_mem _ i)
  have hEc : ∀ {c}, Disjoint U (bicirculantCell K s c) → ∀ p e, ringAt w c p ∈ e → e ∉ E := fun h1 p e h7 h8 => by
    obtain ⟨_, t, -, hX, hD⟩ := hE
    exact Set.disjoint_left.1 h1 ((hX _).1 (t.mem_support_of_mem_edges ((hD _).2 h8) h7)) (h.ringAt_mem _ p)
  have hre : ∀ {c c'}, Disjoint (bicirculantCell K s c) (bicirculantCell K s c') →
      ∀ p e, ringAt w c p ∈ e → e ∉ ringEdges w c' := fun h1 p e h7 h8 =>
    Set.disjoint_left.1 h1 (h.ringAt_mem _ p) (h.mem_cell_of_mem_ringEdges h8 h7)
  refine ⟨_, hC, fun e h1 h2 => .inl (.inl ⟨h1, fun h3 => h.not_isStep (hring d) (h3 ▸ h2)⟩), ⟨?_, ?_, ?_, ?_⟩,
    fun c p hcU h1 h2 h6 e h7 => ?_, ?_⟩
  · exact .inr (.inl rfl)
  · exact .inl (.inr (.inl (.inl (.inr rfl))))
  · exact .inl (.inr (.inr rfl))
  · exact .inr (.inr rfl)
  · have hne : ∀ a b, ringAt w c p ≠ a → ringAt w c p ≠ b → e ≠ s(a, b) := fun a b h8 h9 h10 =>
      (Sym2.mem_iff.1 (h10 ▸ h7)).elim h8 h9
    have k : ∀ {c'}, Disjoint U (bicirculantCell K s c') → ∀ i, ringAt w c p ≠ ringAt w c' i := fun h8 i h9 =>
      Set.disjoint_left.1 h8 hcU (h9 ▸ h.ringAt_mem _ i)
    have k' : ∀ {c'}, Disjoint U (bicirculantCell K s c') → e ∉ ringEdges w c' := fun h8 h9 =>
      Set.disjoint_left.1 h8 hcU (h.mem_cell_of_mem_ringEdges h9 h7)
    rw [← h6 e h7]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, k' hd₁, k' hd₂, k' hd₃,
      hne _ _ h1 h2, hne _ _ (k hd₁ u) (k hd₂ u), hne _ _ (k hd₂ x) (k hd₃ x), hne _ _ h1 (k hd₁ x),
      hne _ _ h2 (k hd₃ u)]
    tauto
  · rintro c (rfl | rfl | rfl) p h1 h2 e h7
    all_goals
      have hne : ∀ a b, _ ≠ a → _ ≠ b → e ≠ s(a, b) := fun a b h8 h9 h10 =>
        (Sym2.mem_iff.1 (h10 ▸ h7)).elim h8 h9
    · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, hEc hd₁ p e h7,
        hre h₁₂ p e h7, hre h₁₃ p e h7, hne _ _ h1 h2, hne _ _ h2 (hdis h₁₂ p u),
        hne _ _ (hdis h₁₂ p x) (hdis h₁₃ p x), hne _ _ (hdU hd₁ p x) h1, hne _ _ (hdU hd₁ p u) (hdis h₁₃ p u)]
      tauto
    · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, hEc hd₂ p e h7,
        hre h₁₂.symm p e h7, hre h₂₃ p e h7, hne _ _ h1 h2, hne _ _ (hdis h₁₂.symm p u) h2,
        hne _ _ h1 (hdis h₂₃ p x), hne _ _ (hdU hd₂ p x) (hdis h₁₂.symm p x), hne _ _ (hdU hd₂ p u) (hdis h₂₃ p u)]
      tauto
    · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, hEc hd₃ p e h7,
        hre h₁₃.symm p e h7, hre h₂₃.symm p e h7, hne _ _ h1 h2, hne _ _ (hdis h₁₃.symm p u) (hdis h₂₃.symm p u),
        hne _ _ (hdis h₂₃.symm p x) h1, hne _ _ (hdU hd₃ p x) (hdis h₁₃.symm p x), hne _ _ (hdU hd₃ p u) h2]
      tauto
end SpokeRing
end SimpleGraph
end
section
namespace SimpleGraph
variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}
def IsRich (E : Set (Sym2 (ZMod n ⊕ ZMod n))) : Prop :=
  (∃ x y z t : ZMod n, s(.inl x, .inl y) ∈ E ∧ s(.inl z, .inl t) ∈ E ∧
    (s(.inl x, .inl y) : Sym2 (ZMod n ⊕ ZMod n)) ≠ s(.inl z, .inl t)) ∧
  ∃ x y z t : ZMod n, s(.inr x, .inr y) ∈ E ∧ s(.inr z, .inr t) ∈ E ∧
    (s(.inr x, .inr y) : Sym2 (ZMod n ⊕ ZMod n)) ≠ s(.inr z, .inr t)
theorem IsRich.mono {E E' : Set (Sym2 (ZMod n ⊕ ZMod n))} (h : IsRich E) (hE : ∀ e ∈ E, IsStep e → e ∈ E') :
    IsRich E' := by
  obtain ⟨⟨x, y, z, t, h1, h2, h3⟩, x', y', z', t', h4, h5, h6⟩ := h
  exact ⟨⟨x, y, z, t, hE _ h1 (.inl ⟨_, _, rfl⟩), hE _ h2 (.inl ⟨_, _, rfl⟩), h3⟩,
    x', y', z', t', hE _ h4 (.inr ⟨_, _, rfl⟩), hE _ h5 (.inr ⟨_, _, rfl⟩), h6⟩
structure Grid (R S T : Set (ZMod n)) (K : AddSubgroup (ZMod n)) (s : ZMod n) (N : ℕ)
    (w : ℕ → ZMod n ⊕ ZMod n) (a b : ZMod n) : Prop where
  ring : SpokeRing S K s N w
  ha : a ∈ R
  ha0 : a ≠ 0
  hb : b ∈ T
  hb0 : b ≠ 0
def GridInj (K : AddSubgroup (ZMod n)) (a b : ZMod n) (B : ℕ → ℕ → Prop) : Prop :=
  ∀ i j i' j', B i j → B i' j' → i • b + j • a - (i' • b + j' • a) ∈ K → i = i' ∧ j = j'
def Grown (R S T : Set (ZMod n)) (K : AddSubgroup (ZMod n)) (s : ZMod n) (w : ℕ → ZMod n ⊕ ZMod n) (a b : ZMod n)
    (A : ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ E, CycleOn (bicirculant R S T) {v | ∃ i j, A i j ∧ v ∈ bicirculantCell K s (i • b + j • a)} E ∧ IsRich E ∧
    ∀ i j p, F i j p → p < 4 ∧ A i j ∧ RingFree w E (i • b + j • a) p
theorem Grid.right (h : Grid R S T K s N w a b) {p : ℕ} (hp : Even p) (i j : ℕ) :
    (bicirculant R S T).Adj (ringAt w (i • b + j • a) p) (ringAt w (i • b + (j + 1) • a) p) := by
  rw [succ_nsmul, ← add_assoc]
  exact h.ring.adj_left hp h.ha h.ha0 _
theorem Grid.down (h : Grid R S T K s N w a b) {p : ℕ} (hp : Odd p) (i j : ℕ) :
    (bicirculant R S T).Adj (ringAt w (i • b + j • a) p) (ringAt w ((i + 1) • b + j • a) p) := by
  rw [succ_nsmul, add_right_comm]
  exact h.ring.adj_right hp h.hb h.hb0 _
theorem GridInj.disjoint {B : ℕ → ℕ → Prop} (h : GridInj K a b B) {i j i' j' : ℕ} (h1 : B i j) (h2 : B i' j')
    (h3 : ¬ (i = i' ∧ j = j')) :
    Disjoint (bicirculantCell K s (i • b + j • a)) (bicirculantCell K s (i' • b + j' • a)) :=
  disjoint_bicirculantCell fun h4 => h3 (h i j i' j' h1 h2 h4)
theorem SpokeRing.ringAt_ne (h : SpokeRing S K s N w) {c : ZMod n} {p q : ℕ} (hp : p < 4) (hq : q < 4) (hpq : p ≠ q) :
    ringAt w c p ≠ ringAt w c q := fun h1 => by
  have h2 := (h.ringAt_eq_iff).1 h1
  have h4 := h.four_le
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact hpq h2
theorem SpokeRing.ringAt_ne_of_parity (h : SpokeRing S K s N w) {c : ZMod n} {p q : ℕ} (hpq : (p + q) % 2 = 1) :
    ringAt w c p ≠ ringAt w c q := fun h1 => by
  have h2 := h.parity ((h.ringAt_eq_iff).1 h1)
  rw [Nat.even_iff, Nat.even_iff] at h2
  omega
theorem SpokeRing.exists_side (h : SpokeRing S K s N w) {x u₀ : ℕ} (hx : x < 4) (hu : u₀ < 4)
    (hxu : (x + u₀) % 2 = 1) : ∃ u, (u = x + 1 ∨ u = x + N - 1) ∧ (u + u₀) % 2 = 0 ∧
      ∀ c p, p < 4 → p ≠ u₀ → ringAt w c p ≠ ringAt w c u := by
  have h4 := h.four_le
  obtain ⟨k, hk⟩ := h.even
  have key : ∀ c p u, p < 4 → u < N → p ≠ u → ringAt w c p ≠ ringAt w c u := fun c p u hp hu hpu h1 => by
    have h2 := (h.ringAt_eq_iff).1 h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hu] at h2
    exact hpu h2
  have hper : ∀ c q, ringAt w c (q + N) = ringAt w c q := fun c q => (h.ringAt_eq_iff).2 (by simp)
  by_cases h1 : u₀ = x + 1
  · exact ⟨x + 1, .inl rfl, by omega, fun c p hp hpu => key c p _ hp (by omega) (by omega)⟩
  by_cases h2 : x = 0
  · subst h2
    exact ⟨0 + N - 1, .inr rfl, by omega, fun c p hp hpu => key c p _ hp (by omega) (by omega)⟩
  by_cases h3 : u₀ = x - 1
  · refine ⟨x + N - 1, .inr rfl, by omega, fun c p hp hpu => ?_⟩
    rw [show x + N - 1 = x - 1 + N by omega, hper]
    exact key c p _ hp (by omega) (by omega)
  · obtain rfl : x = 3 := by omega
    obtain rfl : u₀ = 0 := by omega
    refine ⟨3 + 1, .inl rfl, by omega, fun c p hp hpu => ?_⟩
    rcases Nat.lt_or_ge 4 N with h5 | h5
    · exact key c p _ hp h5 (by omega)
    · obtain rfl : N = 4 := by omega
      rw [show 3 + 1 = 0 + 4 by rfl, hper]
      exact key c p _ hp (by omega) hpu
namespace Grown
variable {A A' B : ℕ → ℕ → Prop} {F F' : ℕ → ℕ → ℕ → Prop}
theorem mono (g : Grown R S T K s w a b A F) (hA : ∀ i j, A i j ↔ A' i j) (hF : ∀ i j p, F' i j p → F i j p) :
    Grown R S T K s w a b A' F' := by
  obtain rfl : A = A' := by funext i j; exact propext (hA i j)
  obtain ⟨E, h1, h2, h3⟩ := g
  exact ⟨E, h1, h2, fun i j p h => h3 i j p (hF i j p h)⟩
theorem mem (g : Grown R S T K s w a b A F) {i j p : ℕ} (h : F i j p) : A i j := by
  obtain ⟨E, -, -, h3⟩ := g
  exact (h3 i j p h).2.1
theorem dom (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i₁ j₁ i₂ j₂ k₁ l₁ k₂ l₂ x u₀ : ℕ} (hx : x < 4) (hu : u₀ < 4) (hxu : (x + u₀) % 2 = 1)
    (hF₁ : F i₁ j₁ x) (hF₂ : F i₂ j₂ x) (h₁ : B k₁ l₁ ∧ ¬ A k₁ l₁) (h₂ : B k₂ l₂ ∧ ¬ A k₂ l₂)
    (hij : ¬ (i₁ = i₂ ∧ j₁ = j₂)) (hkl : ¬ (k₁ = k₂ ∧ l₁ = l₂))
    (e : (bicirculant R S T).Adj (ringAt w (i₁ • b + j₁ • a) x) (ringAt w (i₂ • b + j₂ • a) x))
    (e' : (bicirculant R S T).Adj (ringAt w (k₁ • b + l₁ • a) x) (ringAt w (k₂ • b + l₂ • a) x))
    (e₁ : ∀ v, (x + v) % 2 = 1 →
      (bicirculant R S T).Adj (ringAt w (i₁ • b + j₁ • a) v) (ringAt w (k₁ • b + l₁ • a) v))
    (e₂ : ∀ v, (x + v) % 2 = 1 →
      (bicirculant R S T).Adj (ringAt w (i₂ • b + j₂ • a) v) (ringAt w (k₂ • b + l₂ • a) v)) :
    Grown R S T K s w a b (fun i j => A i j ∨ (i = k₁ ∧ j = l₁) ∨ (i = k₂ ∧ j = l₂))
      (fun i j p => (F i j p ∧ (i = i₁ ∧ j = j₁ → p = (x + 2) % 4) ∧ (i = i₂ ∧ j = j₂ → p ≠ x ∧ p ≠ u₀)) ∨
        (i = k₁ ∧ j = l₁ ∧ p = (x + 2) % 4) ∨ (i = k₂ ∧ j = l₂ ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) := by
  obtain ⟨E, hE, hrich, hfree⟩ := g
  obtain ⟨-, hA₁, hf₁⟩ := hfree _ _ _ hF₁
  obtain ⟨-, hA₂, hf₂⟩ := hfree _ _ _ hF₂
  obtain ⟨u, hu1, hu2, hu3⟩ := h.ring.exists_side hx hu hxu
  have h4 := h.ring.four_le
  obtain ⟨m, hm⟩ := h.ring.even
  have hdis : ∀ {k l}, B k l ∧ ¬ A k l → Disjoint
      {v | ∃ i j, A i j ∧ v ∈ bicirculantCell K s (i • b + j • a)} (bicirculantCell K s (k • b + l • a)) :=
    fun {k l} hkl => Set.disjoint_left.2 fun v ⟨i, j, hij, hv⟩ hv' =>
      Set.disjoint_left.1 (hB.disjoint (hAB _ _ hij) hkl.1 fun h5 => hkl.2 (h5.1 ▸ h5.2 ▸ hij)) hv hv'
  obtain ⟨E', v, hv, hC, hstep, hold, hnew₁, hnew₂⟩ := h.ring.exists_grow hE
    (fun v hv => ⟨_, _, hA₁, hv⟩) (fun v hv => ⟨_, _, hA₂, hv⟩) (hB.disjoint (hAB _ _ hA₁) (hAB _ _ hA₂) hij)
    (hdis h₁) (hdis h₂) (hB.disjoint h₁.1 h₂.1 hkl) hf₁ hf₂ hu1 e e' (fun v hv => e₁ v (by omega)) (e₂ u (by omega))
  refine ⟨E', ?_, hrich.mono hstep, ?_⟩
  · convert hC using 1
    ext v
    constructor
    · rintro ⟨i, j, h5 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hv⟩
      · exact .inl ⟨i, j, h5, hv⟩
      · exact .inr (.inl hv)
      · exact .inr (.inr hv)
    · rintro (⟨i, j, h5, hv⟩ | hv | hv)
      · exact ⟨i, j, .inl h5, hv⟩
      · exact ⟨_, _, .inr (.inl ⟨rfl, rfl⟩), hv⟩
      · exact ⟨_, _, .inr (.inr ⟨rfl, rfl⟩), hv⟩
  · rintro i j p (⟨h5, h6, h7⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h5, h6, h7⟩)
    · obtain ⟨hp, hij', hf⟩ := hfree _ _ _ h5
      have hsep : ∀ {k l q}, A k l → (i = k ∧ j = l → ringAt w (i • b + j • a) p ≠ ringAt w (i • b + j • a) q) →
          ringAt w (i • b + j • a) p ≠ ringAt w (k • b + l • a) q := by
        intro k l q hkl h8
        by_cases h9 : i = k ∧ j = l
        · obtain ⟨rfl, rfl⟩ := h9; exact h8 ⟨rfl, rfl⟩
        · intro h10
          exact Set.disjoint_left.1 (hB.disjoint (hAB _ _ hij') (hAB _ _ hkl) h9) (h.ring.ringAt_mem _ p)
            (h10 ▸ h.ring.ringAt_mem _ q)
      refine ⟨hp, .inl hij', hold _ _ ⟨i, j, hij', h.ring.ringAt_mem _ _⟩ (hsep hA₁ fun h8 => ?_)
        (hsep hA₁ fun h8 => ?_) (hsep hA₂ fun h8 => ?_) (hsep hA₂ fun h8 => ?_) hf⟩
      · have := h6 h8; exact h.ring.ringAt_ne hp hx (by omega)
      · have := h6 h8; exact h.ring.ringAt_ne_of_parity (by omega)
      · exact h.ring.ringAt_ne hp hx (h7 h8).1
      · exact hu3 _ _ hp (h7 h8).2
    · exact ⟨by omega, .inr (.inl ⟨rfl, rfl⟩), hnew₁ _ (h.ring.ringAt_ne (by omega) hx (by omega))
        (h.ring.ringAt_ne_of_parity (by omega))⟩
    · exact ⟨h5, .inr (.inr ⟨rfl, rfl⟩), hnew₂ _ (h.ring.ringAt_ne h5 hx h6) (hu3 _ _ h5 h7)⟩
theorem below (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j x u₀ : ℕ} (hx : x = 0 ∨ x = 2) (hu : u₀ = 1 ∨ u₀ = 3)
    (hF₁ : F i j x) (hF₂ : F i (j + 1) x) (h₁ : B (i + 1) j ∧ ¬ A (i + 1) j)
    (h₂ : B (i + 1) (j + 1) ∧ ¬ A (i + 1) (j + 1)) :
    Grown R S T K s w a b (fun i' j' => A i' j' ∨ (i' = i + 1 ∧ j' = j) ∨ (i' = i + 1 ∧ j' = j + 1))
      (fun i' j' p => (F i' j' p ∧ (i' = i ∧ j' = j → p = (x + 2) % 4) ∧
          (i' = i ∧ j' = j + 1 → p ≠ x ∧ p ≠ u₀)) ∨
        (i' = i + 1 ∧ j' = j ∧ p = (x + 2) % 4) ∨ (i' = i + 1 ∧ j' = j + 1 ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) :=
  g.dom h hB hAB (by omega) (by omega) (by omega) hF₁ hF₂ h₁ h₂ (by omega) (by omega)
    (h.right (Nat.even_iff.2 (by omega)) _ _) (h.right (Nat.even_iff.2 (by omega)) _ _)
    (fun v hv => h.down (Nat.odd_iff.2 (by omega)) _ _) (fun v hv => h.down (Nat.odd_iff.2 (by omega)) _ _)
theorem below' (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j x u₀ : ℕ} (hx : x = 0 ∨ x = 2) (hu : u₀ = 1 ∨ u₀ = 3)
    (hF₁ : F i j x) (hF₂ : F i (j + 1) x) (h₁ : B (i + 1) j ∧ ¬ A (i + 1) j)
    (h₂ : B (i + 1) (j + 1) ∧ ¬ A (i + 1) (j + 1)) :
    Grown R S T K s w a b (fun i' j' => A i' j' ∨ (i' = i + 1 ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j))
      (fun i' j' p => (F i' j' p ∧ (i' = i ∧ j' = j + 1 → p = (x + 2) % 4) ∧
          (i' = i ∧ j' = j → p ≠ x ∧ p ≠ u₀)) ∨
        (i' = i + 1 ∧ j' = j + 1 ∧ p = (x + 2) % 4) ∨ (i' = i + 1 ∧ j' = j ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) :=
  g.dom h hB hAB (by omega) (by omega) (by omega) hF₂ hF₁ h₂ h₁ (by omega) (by omega)
    (h.right (Nat.even_iff.2 (by omega)) _ _).symm (h.right (Nat.even_iff.2 (by omega)) _ _).symm
    (fun v hv => h.down (Nat.odd_iff.2 (by omega)) _ _) (fun v hv => h.down (Nat.odd_iff.2 (by omega)) _ _)
theorem beside (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j x u₀ : ℕ} (hx : x = 1 ∨ x = 3) (hu : u₀ = 0 ∨ u₀ = 2)
    (hF₁ : F i j x) (hF₂ : F (i + 1) j x) (h₁ : B i (j + 1) ∧ ¬ A i (j + 1))
    (h₂ : B (i + 1) (j + 1) ∧ ¬ A (i + 1) (j + 1)) :
    Grown R S T K s w a b (fun i' j' => A i' j' ∨ (i' = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j + 1))
      (fun i' j' p => (F i' j' p ∧ (i' = i ∧ j' = j → p = (x + 2) % 4) ∧
          (i' = i + 1 ∧ j' = j → p ≠ x ∧ p ≠ u₀)) ∨
        (i' = i ∧ j' = j + 1 ∧ p = (x + 2) % 4) ∨ (i' = i + 1 ∧ j' = j + 1 ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) :=
  g.dom h hB hAB (by omega) (by omega) (by omega) hF₁ hF₂ h₁ h₂ (by omega) (by omega)
    (h.down (Nat.odd_iff.2 (by omega)) _ _) (h.down (Nat.odd_iff.2 (by omega)) _ _)
    (fun v hv => h.right (Nat.even_iff.2 (by omega)) _ _) (fun v hv => h.right (Nat.even_iff.2 (by omega)) _ _)
theorem beside' (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j x u₀ : ℕ} (hx : x = 1 ∨ x = 3) (hu : u₀ = 0 ∨ u₀ = 2)
    (hF₁ : F i (j + 1) x) (hF₂ : F (i + 1) (j + 1) x) (h₁ : B i j ∧ ¬ A i j)
    (h₂ : B (i + 1) j ∧ ¬ A (i + 1) j) :
    Grown R S T K s w a b (fun i' j' => A i' j' ∨ (i' = i ∧ j' = j) ∨ (i' = i + 1 ∧ j' = j))
      (fun i' j' p => (F i' j' p ∧ (i' = i ∧ j' = j + 1 → p = (x + 2) % 4) ∧
          (i' = i + 1 ∧ j' = j + 1 → p ≠ x ∧ p ≠ u₀)) ∨
        (i' = i ∧ j' = j ∧ p = (x + 2) % 4) ∨ (i' = i + 1 ∧ j' = j ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) :=
  g.dom h hB hAB (by omega) (by omega) (by omega) hF₁ hF₂ h₁ h₂ (by omega) (by omega)
    (h.down (Nat.odd_iff.2 (by omega)) _ _) (h.down (Nat.odd_iff.2 (by omega)) _ _)
    (fun v hv => (h.right (Nat.even_iff.2 (by omega)) _ _).symm)
    (fun v hv => (h.right (Nat.even_iff.2 (by omega)) _ _).symm)
theorem square (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (h₀ : ∀ i j, i < 2 → j < 2 → B i j) :
    Grown R S T K s w a b (fun i j => i < 2 ∧ j < 2) (fun i j p => i < 2 ∧ j < 2 ∧ (p = 2 ∨ p = 3)) := by
  have hd : ∀ {i j i' j'}, i < 2 → j < 2 → i' < 2 → j' < 2 → ¬ (i = i' ∧ j = j') →
      Disjoint (bicirculantCell K s (i • b + j • a)) (bicirculantCell K s (i' • b + j' • a)) :=
    fun h1 h2 h3 h4 h5 => hB.disjoint (h₀ _ _ h1 h2) (h₀ _ _ h3 h4) h5
  obtain ⟨E, hE, -, ⟨l1, l2, l3, l4⟩, hold, hnew⟩ := h.ring.exists_corner (x := 0) (u := 1)
    (d := 0 • b + 0 • a) (d₁ := 0 • b + 1 • a) (d₂ := 1 • b + 1 • a) (d₃ := 1 • b + 0 • a)
    (h.ring.cycleOn_ring R T (0 • b + 0 • a)) subset_rfl
    (hd (by omega) (by omega) (by omega) (by omega) (by omega)) (hd (by omega) (by omega) (by omega) (by omega) (by
      omega))
    (hd (by omega) (by omega) (by omega) (by omega) (by omega)) (hd (by omega) (by omega) (by omega) (by omega) (by
      omega))
    (hd (by omega) (by omega) (by omega) (by omega) (by omega)) (hd (by omega) (by omega) (by omega) (by omega) (by
      omega))
    (.inl rfl) ⟨0, rfl⟩ (h.right Even.zero 0 0) (h.down odd_one 0 1) (h.right Even.zero 1 0).symm (h.down odd_one 0
      0).symm
  refine ⟨E, ?_, ?_, ?_⟩
  · convert hE using 1
    ext v
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, hv⟩
      interval_cases i <;> interval_cases j
      · exact .inl hv
      · exact .inr (.inl (.inl hv))
      · exact .inr (.inr hv)
      · exact .inr (.inl (.inr hv))
    · rintro (hv | (hv | hv) | hv)
      · exact ⟨0, 0, by omega, hv⟩
      · exact ⟨0, 1, by omega, hv⟩
      · exact ⟨1, 1, by omega, hv⟩
      · exact ⟨1, 0, by omega, hv⟩
  · have hsep : ∀ {i j i' j' p q}, i < 2 → j < 2 → i' < 2 → j' < 2 → ¬ (i = i' ∧ j = j') →
        ringAt w (i • b + j • a) p ≠ ringAt w (i' • b + j' • a) q := fun h1 h2 h3 h4 h5 h6 =>
      Set.disjoint_left.1 (hd h1 h2 h3 h4 h5) (h.ring.ringAt_mem _ _) (by rw [h6]; exact h.ring.ringAt_mem _ _)
    have n1 : s(ringAt w (0 • b + 0 • a) 0, ringAt w (0 • b + 1 • a) 0) ≠
        s(ringAt w (1 • b + 1 • a) 0, ringAt w (1 • b + 0 • a) 0) := fun h1 =>
      (Sym2.eq_iff.1 h1).elim (fun h2 => hsep (by omega) (by omega) (by omega) (by omega) (by omega) h2.1)
        fun h2 => hsep (by omega) (by omega) (by omega) (by omega) (by omega) h2.1
    have n2 : s(ringAt w (0 • b + 1 • a) 1, ringAt w (1 • b + 1 • a) 1) ≠
        s(ringAt w (0 • b + 0 • a) 1, ringAt w (1 • b + 0 • a) 1) := fun h1 =>
      (Sym2.eq_iff.1 h1).elim (fun h2 => hsep (by omega) (by omega) (by omega) (by omega) (by omega) h2.1)
        fun h2 => hsep (by omega) (by omega) (by omega) (by omega) (by omega) h2.1
    obtain ⟨x, hx⟩ := h.ring.exists_inl (i := 0) Even.zero
    obtain ⟨y, hy⟩ := h.ring.exists_inr (i := 1) odd_one
    simp only [hx] at l1 l3 n1
    simp only [hy] at l2 l4 n2
    exact ⟨⟨_, _, _, _, l1, l3, n1⟩, _, _, _, _, l2, l4, n2⟩
  · rintro i j p ⟨hi, hj, hp⟩
    have hp0 : ∀ c, ringAt w c p ≠ ringAt w c 0 := fun c => h.ring.ringAt_ne (by omega) (by omega) (by omega)
    have hp1 : ∀ c, ringAt w c p ≠ ringAt w c 1 := fun c => h.ring.ringAt_ne (by omega) (by omega) (by omega)
    refine ⟨by omega, ⟨hi, hj⟩, ?_⟩
    interval_cases i <;> interval_cases j
    · exact hold _ _ (h.ring.ringAt_mem _ _) (hp0 _) (hp1 _) fun _ _ => Iff.rfl
    · exact hnew _ (.inl rfl) _ (hp0 _) (hp1 _)
    · exact hnew _ (.inr (.inr rfl)) _ (hp0 _) (hp1 _)
    · exact hnew _ (.inr (.inl rfl)) _ (hp0 _) (hp1 _)
theorem corner (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j : ℕ} (hF : F i j 2) (h₁ : B i (j + 1) ∧ ¬ A i (j + 1))
    (h₂ : B (i + 1) (j + 1) ∧ ¬ A (i + 1) (j + 1)) (h₃ : B (i + 1) j ∧ ¬ A (i + 1) j) :
    Grown R S T K s w a b
      (fun i' j' => A i' j' ∨ (i' = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j))
      (fun i' j' p => (F i' j' p ∧ ¬ (i' = i ∧ j' = j)) ∨
        (((i' = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j)) ∧ (p = 0 ∨ p = 3))) := by
  obtain ⟨E, hE, hrich, hfree⟩ := g
  obtain ⟨-, hA, hf⟩ := hfree _ _ _ hF
  have h4 := h.ring.four_le
  have hdis : ∀ {k l}, B k l ∧ ¬ A k l → Disjoint
      {v | ∃ i j, A i j ∧ v ∈ bicirculantCell K s (i • b + j • a)} (bicirculantCell K s (k • b + l • a)) :=
    fun {k l} hkl => Set.disjoint_left.2 fun v ⟨i, j, hij, hv⟩ hv' =>
      Set.disjoint_left.1 (hB.disjoint (hAB _ _ hij) hkl.1 fun h5 => hkl.2 (h5.1 ▸ h5.2 ▸ hij)) hv hv'
  have hside : ∀ c, ringAt w c (2 + N - 1) = ringAt w c 1 := fun c =>
    (h.ring.ringAt_eq_iff).2 (by rw [show 2 + N - 1 = 1 + N by omega, Nat.add_mod_right])
  have hodd : Odd (2 + N - 1) := by obtain ⟨m, hm⟩ := h.ring.even; exact ⟨m, by omega⟩
  obtain ⟨E', hC, hstep, -, hold, hnew⟩ := h.ring.exists_corner (x := 2) (u := 2 + N - 1)
    (d := i • b + j • a) (d₁ := i • b + (j + 1) • a) (d₂ := (i + 1) • b + (j + 1) • a) (d₃ := (i + 1) • b + j • a)
    hE (fun v hv => ⟨_, _, hA, hv⟩) (hdis h₁) (hdis h₂) (hdis h₃) (hB.disjoint h₁.1 h₂.1 (by omega))
    (hB.disjoint h₁.1 h₃.1 (by omega)) (hB.disjoint h₂.1 h₃.1 (by omega)) (.inr rfl)
    ((hf _ (Sym2.mem_mk_left _ _)).2 ((h.ring.mem_ringEdges_iff _).2 (.inr rfl)))
    (h.right even_two i j) (h.down hodd i (j + 1)) (h.right even_two (i + 1) j).symm (h.down hodd i j).symm
  refine ⟨E', ?_, hrich.mono hstep, ?_⟩
  · convert hC using 1
    ext v
    constructor
    · rintro ⟨i', j', h5 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hv⟩
      · exact .inl ⟨_, _, h5, hv⟩
      · exact .inr (.inl (.inl hv))
      · exact .inr (.inl (.inr hv))
      · exact .inr (.inr hv)
    · rintro (⟨i', j', h5, hv⟩ | (hv | hv) | hv)
      · exact ⟨_, _, .inl h5, hv⟩
      · exact ⟨_, _, .inr (.inl ⟨rfl, rfl⟩), hv⟩
      · exact ⟨_, _, .inr (.inr (.inl ⟨rfl, rfl⟩)), hv⟩
      · exact ⟨_, _, .inr (.inr (.inr ⟨rfl, rfl⟩)), hv⟩
  · rintro i' j' p (⟨h5, h6⟩ | ⟨h5, h6⟩)
    · obtain ⟨hp, hij', hf'⟩ := hfree _ _ _ h5
      have hsep : ∀ q, ringAt w (i' • b + j' • a) p ≠ ringAt w (i • b + j • a) q := fun q h7 =>
        Set.disjoint_left.1 (hB.disjoint (hAB _ _ hij') (hAB _ _ hA) h6) (h.ring.ringAt_mem _ p)
          (h7 ▸ h.ring.ringAt_mem _ q)
      exact ⟨hp, .inl hij', hold _ _ ⟨_, _, hij', h.ring.ringAt_mem _ _⟩ (hsep _) (hsep _) hf'⟩
    · have hp2 : ∀ c, ringAt w c p ≠ ringAt w c 2 := fun c => h.ring.ringAt_ne (by omega) (by omega) (by omega)
      have hp1 : ∀ c, ringAt w c p ≠ ringAt w c (2 + N - 1) := fun c => by
        rw [hside]; exact h.ring.ringAt_ne (by omega) (by omega) (by omega)
      refine ⟨by omega, .inr h5, ?_⟩
      rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnew _ (.inl rfl) _ (hp2 _) (hp1 _)
      · exact hnew _ (.inr (.inl rfl)) _ (hp2 _) (hp1 _)
      · exact hnew _ (.inr (.inr rfl)) _ (hp2 _) (hp1 _)
set_option maxHeartbeats 900000 in
theorem pairs (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {r t x u₀ ε : ℕ} (hx : x = 0 ∨ x = 2) (hu : u₀ = 1 ∨ u₀ = 3) (hε : ε = 0 ∨ ε = 1)
    (m : ℕ) (hF : ∀ c, t ≤ c → c < t + 2 * m → F r c x ∧ B (r + 1) c ∧ ¬ A (r + 1) c) :
    Grown R S T K s w a b (fun i j => A i j ∨ (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * m))
      (fun i j p => (F i j p ∧ (i = r ∧ t ≤ j ∧ j < t + 2 * m →
          p = (x + 2) % 4 ∨ ((j + t) % 2 = ε ∧ p = 4 - u₀))) ∨
        (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * m ∧ (p = (x + 2) % 4 ∨ ((j + t) % 2 = ε ∧ p = 4 - u₀)))) := by
  induction m with
  | zero =>
    exact g.mono (fun i j => by by_cases h1 : A i j <;> simp only [h1, true_or, false_or, false_iff]; omega)
      fun i j p h1 => h1.elim (fun h2 => h2.1) fun h2 => by omega
  | succ m ih =>
    have g' := ih fun c h1 h2 => hF c h1 (by omega)
    obtain ⟨f1, b1, c1⟩ := hF (t + 2 * m) (by omega) (by omega)
    obtain ⟨f2, b2, c2⟩ := hF (t + 2 * m + 1) (by omega) (by omega)
    have hAB' : ∀ i j, (A i j ∨ (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * m)) → B i j := by
      rintro i j (h1 | ⟨rfl, h1, h2⟩)
      · exact hAB _ _ h1
      · exact (hF j h1 (by omega)).2.1
    rcases hε with rfl | rfl
    · refine (g'.below' h hB hAB' hx hu (.inl ⟨f1, by omega⟩) (.inl ⟨f2, by omega⟩) ⟨b1, ?_⟩ ⟨b2, ?_⟩).mono
        (fun i j => ?_) fun i j p h1 => ?_
      · rintro (h1 | h1)
        exacts [c1 h1, by omega]
      · rintro (h1 | h1)
        exacts [c2 h1, by omega]
      · by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
      · by_cases h2 : F i j p <;> simp only [h2, true_and, false_and, false_or] at h1 ⊢ <;> omega
    · refine (g'.below h hB hAB' hx hu (.inl ⟨f1, by omega⟩) (.inl ⟨f2, by omega⟩) ⟨b1, ?_⟩ ⟨b2, ?_⟩).mono
        (fun i j => ?_) fun i j p h1 => ?_
      · rintro (h1 | h1)
        exacts [c1 h1, by omega]
      · rintro (h1 | h1)
        exacts [c2 h1, by omega]
      · by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
      · by_cases h2 : F i j p <;> simp only [h2, true_and, false_and, false_or] at h1 ⊢ <;> omega
theorem widen (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {c q : ℕ} (hq : q = 1 ∨ q = 3) (hF : ∀ i, i < 2 → F i c q) (m : ℕ)
    (hm : ∀ i j, i < 2 → c < j → j ≤ c + m → B i j ∧ ¬ A i j) :
    ∃ q', (q' = 1 ∨ q' = 3) ∧ (q' + q + 2 * m) % 4 = 2 ∧
      Grown R S T K s w a b (fun i j => A i j ∨ (i < 2 ∧ c < j ∧ j ≤ c + m))
        (fun i j p => (F i j p ∧ (i < 2 ∧ j = c → i = 1 ∧ p = 2)) ∨ (i = 1 ∧ c < j ∧ j ≤ c + m ∧ p = 2) ∨
          (i < 2 ∧ j = c + m ∧ p = q')) := by
  induction m with
  | zero =>
    refine ⟨q, hq, by omega,
      g.mono (fun i j => by by_cases h1 : A i j <;> simp only [h1, true_or, false_or, false_iff]; omega) ?_⟩
    rintro i j p (h1 | h1 | ⟨h1, h2, h3⟩)
    · exact h1.1
    · omega
    · rw [h2, h3]; exact hF i h1
  | succ m ih =>
    obtain ⟨q', hq', hqm, g'⟩ := ih fun i j h1 h2 h3 => hm i j h1 h2 (by omega)
    have hAB' : ∀ i j, (A i j ∨ (i < 2 ∧ c < j ∧ j ≤ c + m)) → B i j := by
      rintro i j (h1 | ⟨h1, h2, h3⟩)
      · exact hAB _ _ h1
      · exact (hm i j h1 h2 (by omega)).1
    have h0 := hm 0 (c + m + 1) (by omega) (by omega) (by omega)
    have h1 := hm 1 (c + m + 1) (by omega) (by omega) (by omega)
    refine ⟨4 - q', by omega, by omega, (g'.beside h hB hAB' (i := 0) (j := c + m) (u₀ := 0) hq' (.inl rfl)
      (.inr (.inr (by omega))) (.inr (.inr (by omega))) ⟨h0.1, ?_⟩ ⟨h1.1, ?_⟩).mono (fun i j => ?_)
      fun i j p h2 => ?_⟩
    · rintro (h2 | h2)
      exacts [h0.2 h2, by omega]
    · rintro (h2 | h2)
      exacts [h1.2 h2, by omega]
    · by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
    · have h4 : F i j p → ¬ (i < 2 ∧ c < j ∧ j ≤ c + (m + 1)) := fun h3 h4 =>
        (hm i j h4.1 h4.2.1 h4.2.2).2 (g.mem h3)
      by_cases h3 : F i j p <;> simp only [h3, true_and, false_and, false_or, true_implies] at h2 h4 ⊢ <;> omega
theorem rows (h : Grid R S T K s N w a b) (hB : GridInj K a b B) {t l : ℕ} (hl : 2 ≤ l) (k : ℕ)
    (hk : l % 2 = 0 ∨ k % 2 = 0) : ∀ {A : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℕ → Prop} {x : ℕ} {r : ℕ},
    Grown R S T K s w a b A F → (∀ i j, A i j → B i j) → (x = 0 ∨ x = 2) → (∀ j, t ≤ j → j < t + l → F r j x) →
    (∀ i j, r < i → i ≤ r + k → t ≤ j → j < t + l → B i j ∧ ¬ A i j) →
    ∃ x', (x' = 0 ∨ x' = 2) ∧ Grown R S T K s w a b
      (fun i j => A i j ∨ (r < i ∧ i ≤ r + k ∧ t ≤ j ∧ j < t + l))
      (fun i j p => i = r + k ∧ t ≤ j ∧ j < t + l ∧ p = x') := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A F x r g hAB hx hF hk'
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨x, hx,
        g.mono (fun i j => by by_cases h1 : A i j <;> simp only [h1, true_or, false_or, false_iff]; omega) ?_⟩
      rintro i j p ⟨rfl, h1, h2, rfl⟩
      exact hF j h1 h2
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · have g1 := (g.pairs h hB hAB (r := r) (t := t) hx (.inl rfl) (.inr rfl) m fun c h1 h2 =>
        ⟨hF c h1 h2, hk' _ _ (by omega) (by omega) h1 h2⟩)
      obtain ⟨x', hx', g2⟩ := ih (k - 1) (by omega) (by omega) (x := (x + 2) % 4) (r := r + 1) g1
        (by
          rintro i j (h1 | ⟨rfl, h1, h2⟩)
          · exact hAB _ _ h1
          · exact (hk' _ _ (by omega) (by omega) h1 h2).1)
        (by omega) (fun j h1 h2 => .inr ⟨rfl, h1, h2, .inl rfl⟩)
        (fun i j h1 h2 h3 h4 => by
          have := hk' i j (by omega) (by omega) h3 h4
          refine ⟨this.1, ?_⟩
          rintro (h5 | h5)
          exacts [this.2 h5, by omega])
      refine ⟨x', hx', g2.mono (fun i j => ?_) fun i j p h1 => by omega⟩
      by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have g1 := (g.pairs h hB hAB (r := r) (t := t) hx (.inl rfl) (.inr rfl) (m + 1) fun c h1 h2 =>
        ⟨hF c h1 (by omega), hk' _ _ (by omega) (by omega) h1 (by omega)⟩)
      have hAB1 : ∀ i j, (A i j ∨ (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * (m + 1))) → B i j := by
        rintro i j (h1 | ⟨rfl, h1, h2⟩)
        · exact hAB _ _ h1
        · exact (hk' _ _ (by omega) (by omega) h1 (by omega)).1
      have g2 := (g1.pairs h hB hAB1 (r := r + 1) (t := t) (x := (x + 2) % 4) (by omega) (.inl rfl) (.inr rfl) (m + 1)
        fun c h1 h2 => ⟨.inr ⟨rfl, h1, h2, .inl rfl⟩, (hk' _ _ (by omega) (by omega) h1 (by omega)).1, by
          rintro (h5 | h5)
          exacts [(hk' (r + 1 + 1) c (by omega) (by omega) h1 (by omega)).2 h5, by omega]⟩)
      have hAB2 : ∀ i j, ((A i j ∨ (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * (m + 1))) ∨
          (i = r + 1 + 1 ∧ t ≤ j ∧ j < t + 2 * (m + 1))) → B i j := by
        rintro i j (h1 | ⟨rfl, h1, h2⟩)
        · exact hAB1 _ _ h1
        · exact (hk' _ _ (by omega) (by omega) h1 (by omega)).1
      have e1 := hk' (r + 1) (t + 2 * m + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      have e2 := hk' (r + 1 + 1) (t + 2 * m + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      have g3 := g2.beside h hB hAB2 (i := r + 1) (j := t + 2 * m + 1) (x := 3) (u₀ := (x + 2) % 4) (.inr rfl) (by
        omega)
        (.inl ⟨.inr (by omega), by omega⟩) (.inr (by omega))
        ⟨e1.1, by rintro ((h5 | h5) | h5); exacts [e1.2 h5, by omega, by omega]⟩
        ⟨e2.1, by rintro ((h5 | h5) | h5); exacts [e2.2 h5, by omega, by omega]⟩
      have g4 := g3.mono (A' := fun i j => A i j ∨ (r < i ∧ i ≤ r + 2 ∧ t ≤ j ∧ j < t + (2 * (m + 1) + 1)))
        (F' := fun i j p => i = r + 2 ∧ t ≤ j ∧ j < t + (2 * (m + 1) + 1) ∧ p = x)
        (fun i j => by by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega)
        (fun i j p h1 => by
          rcases Nat.lt_or_ge j (t + 2 * (m + 1)) with h2 | h2
          · exact .inl ⟨.inr (by omega), by omega, by omega⟩
          · exact .inr (.inr (by omega)))
      obtain ⟨x', hx', g5⟩ := ih k (by omega) (by omega) (r := r + 2) g4
        (by
          rintro i j (h1 | h1)
          · exact hAB _ _ h1
          · exact (hk' _ _ (by omega) (by omega) h1.2.2.1 h1.2.2.2).1)
        hx (fun j h1 h2 => ⟨rfl, h1, h2, rfl⟩)
        (fun i j h1 h2 h3 h4 => by
          have := hk' i j (by omega) (by omega) h3 h4
          refine ⟨this.1, ?_⟩
          rintro (h5 | h5)
          exacts [this.2 h5, by omega])
      refine ⟨x', hx', g5.mono (fun i j => ?_) fun i j p h1 => by omega⟩
      by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
end Grown
end SimpleGraph
end
section
namespace SimpleGraph
theorem CycleOn.eq_or_eq {V : Type*} {G : SimpleGraph V} {X : Set V} {E : Set (Sym2 V)} (h : CycleOn G X E)
    {x y z t : V} (hy : s(x, y) ∈ E) (hz : s(x, z) ∈ E) (hyz : y ≠ z) (ht : s(x, t) ∈ E) : t = y ∨ t = z := by
  obtain ⟨u, p, hp, -, hE⟩ := h
  have hx : x ∈ p.support := p.fst_mem_support_of_mem_edges ((hE _).2 hy)
  have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hx
  have key : ∀ {v}, s(x, v) ∈ E → v ∈ p.toSubgraph.neighborSet x := fun h => by
    rw [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
    exact (hE _).2 h
  obtain ⟨a, b, -, hab⟩ := Set.ncard_eq_two.1 h2
  have h3 := key hy
  have h4 := key hz
  have h5 := key ht
  rw [hab] at h3 h4 h5
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3 h4 h5
  rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> simp_all
variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}
namespace SpokeRing
theorem eq_of_lt (h : SpokeRing S K s N w) {c : ZMod n} {m i j : ℕ} (hi : m ≤ i) (hi' : i < m + N) (hj : m ≤ j)
    (hj' : j < m + N) (hij : ringAt w c i = ringAt w c j) : i = j := by
  have h1 := (h.ringAt_eq_iff).1 hij
  rcases Nat.lt_trichotomy i j with h2 | h2 | h2
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1)
    omega
  · exact h2
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1.symm)
    omega
theorem exists_cycleOn_arcs (h : SpokeRing S K s N w) {l : ℕ} (hl : 2 ≤ l) {c : ℕ → ZMod n} {p q : ℕ → ℕ} {f : ℕ → Bool}
    (hpq : ∀ t ≤ l, p t ≤ q t ∧ q t < p t + N)
    (hdis : ∀ t t', t < t' → t' ≤ l → Disjoint (bicirculantCell K s (c t)) (bicirculantCell K s (c t')) ∨
      (c t = c t' ∧ ∃ m, m ≤ p t ∧ q t < m + N ∧ m ≤ p t' ∧ q t' < m + N ∧ (q t < p t' ∨ q t' < p t)))
    (hadj : ∀ t < l, (bicirculant R S T).Adj (ringAt w (c t) (bif f t then p t else q t))
      (ringAt w (c (t + 1)) (bif f (t + 1) then q (t + 1) else p (t + 1))))
    (hclose : (bicirculant R S T).Adj (ringAt w (c l) (bif f l then p l else q l))
      (ringAt w (c 0) (bif f 0 then q 0 else p 0))) :
    ∃ E, CycleOn (bicirculant R S T) {v | ∃ t ≤ l, ∃ i, p t ≤ i ∧ i ≤ q t ∧ ringAt w (c t) i = v} E ∧
      (∀ t < l, s(ringAt w (c t) (bif f t then p t else q t),
        ringAt w (c (t + 1)) (bif f (t + 1) then q (t + 1) else p (t + 1))) ∈ E) ∧
      s(ringAt w (c l) (bif f l then p l else q l), ringAt w (c 0) (bif f 0 then q 0 else p 0)) ∈ E := by
  set Z : ℕ → Set (ZMod n ⊕ ZMod n) := fun t => {v | ∃ i, p t ≤ i ∧ i ≤ q t ∧ ringAt w (c t) i = v} with hZ
  set y : ℕ → ZMod n ⊕ ZMod n := fun t => ringAt w (c t) (bif f t then p t else q t) with hy
  set x : ℕ → ZMod n ⊕ ZMod n := fun t => ringAt w (c t) (bif f t then q t else p t) with hx
  have hP : ∀ t, ∃ D, t ≤ l → PathOn (bicirculant R S T) (Z t) D (x t) (y t) := fun t => by
    by_cases ht : t ≤ l
    · obtain ⟨D, hD⟩ := h.arc R T (c t) (hpq t ht).1 (hpq t ht).2
      refine ⟨D, fun _ => ?_⟩
      cases hf : f t
      · simpa [hx, hy, hf] using hD
      · simpa [hx, hy, hf] using hD.symm
    · exact ⟨∅, fun h => absurd h ht⟩
  choose D hD using hP
  have hxZ : ∀ t ≤ l, x t ∈ Z t := fun t ht => by
    obtain ⟨r, -, hr, -⟩ := hD t ht; exact (hr _).1 r.start_mem_support
  have hyZ : ∀ t ≤ l, y t ∈ Z t := fun t ht => by
    obtain ⟨r, -, hr, -⟩ := hD t ht; exact (hr _).1 r.end_mem_support
  have hdZ : ∀ t t', t < t' → t' ≤ l → Disjoint (Z t) (Z t') := by
    intro t t' h1 h2
    refine Set.disjoint_left.2 fun v ⟨i, h3, h4, h5⟩ ⟨j, h6, h7, h8⟩ => ?_
    rcases hdis t t' h1 h2 with h9 | ⟨h9, m, m1, m2, m3, m4, m5⟩
    · exact Set.disjoint_left.1 h9 (h5 ▸ h.ringAt_mem _ i) (h8 ▸ h.ringAt_mem _ j)
    · rw [← h9] at h8
      have := h.eq_of_lt (m := m) (by omega) (by omega) (by omega) (by omega) (h5.trans h8.symm)
      omega
  have huniq : ∀ {t t' v}, t ≤ l → t' ≤ l → v ∈ Z t → v ∈ Z t' → t = t' := fun {t t' v} h1 h2 h3 h4 => by
    rcases Nat.lt_trichotomy t t' with h5 | h5 | h5
    · exact absurd h4 (Set.disjoint_left.1 (hdZ _ _ h5 h2) h3)
    · exact h5
    · exact absurd h3 (Set.disjoint_left.1 (hdZ _ _ h5 h1) h4)
  obtain ⟨E, hE, -, h2, h3⟩ := PathOn.chain hD hdZ hadj
  refine ⟨_, hE.close hclose fun h4 => ?_, fun t ht => .inr (h2 t ht), .inl rfl⟩
  rcases h3 _ h4 with ⟨j, hj, h5⟩ | ⟨j, hj, h5⟩
  · obtain ⟨r, -, hr, hr'⟩ := hD j hj
    have h6 := (hr _).1 (r.fst_mem_support_of_mem_edges ((hr' _).2 h5))
    have h7 := (hr _).1 (r.snd_mem_support_of_mem_edges ((hr' _).2 h5))
    have := huniq le_rfl hj (hyZ l le_rfl) h6
    have := huniq (Nat.zero_le _) hj (hxZ 0 (Nat.zero_le _)) h7
    omega
  · rcases Sym2.eq_iff.1 h5 with ⟨h6, -⟩ | ⟨h6, h7⟩
    · have := huniq le_rfl hj.le (hyZ l le_rfl) (h6 ▸ hyZ j hj.le)
      omega
    · have := huniq le_rfl hj (hyZ l le_rfl) (h6 ▸ hxZ (j + 1) hj)
      have := huniq (Nat.zero_le _) hj.le (hxZ 0 (Nat.zero_le _)) (h7 ▸ hyZ j hj.le)
      omega
end SpokeRing
def nine₄ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (0, 0, 4, 3), (0, 0, 2, 2), (0, 0, 1, 1), (1, 0, 1, 1), (1, 0, 2, 2), (1, 1, 2, 2), (1, 2, 2, 2),
   (1, 2, 3, 4), (1, 2, 0, 0), (1, 1, 0, 0), (1, 0, 0, 0), (1, 0, 4, 3), (2, 0, 3, 4), (2, 0, 0, 0), (2, 0, 1, 1),
   (2, 0, 2, 2), (2, 1, 2, 2), (2, 2, 2, 2), (2, 2, 3, 4), (2, 2, 0, 0), (2, 2, 1, 1), (1, 2, 1, 1), (0, 2, 1, 1),
   (0, 2, 0, 0), (0, 2, 4, 3), (0, 2, 2, 2), (0, 1, 2, 2), (0, 1, 3, 3), (1, 1, 3, 3), (2, 1, 3, 4), (2, 1, 0, 0),
   (2, 1, 1, 1), (1, 1, 1, 1), (0, 1, 1, 1), (0, 1, 0, 0)]
def nine₆ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 0, 2, 2), (0, 0, 3, 3), (0, 0, 4, 4), (0, 1, 4, 4), (0, 1, 3, 3), (0, 1, 2, 2),
   (0, 1, 1, 1), (1, 1, 1, 1), (2, 1, 1, 1), (2, 1, 0, 0), (2, 1, 6, 5), (2, 1, 4, 4), (2, 0, 4, 4), (2, 0, 5, 6),
   (2, 0, 0, 0), (2, 0, 1, 1), (2, 0, 2, 2), (2, 0, 3, 3), (1, 0, 3, 3), (1, 0, 4, 4), (1, 1, 4, 4), (1, 1, 3, 3),
   (2, 1, 3, 3), (2, 1, 2, 2), (2, 2, 2, 2), (2, 2, 3, 3), (2, 2, 4, 4), (2, 2, 5, 6), (2, 2, 0, 0), (2, 2, 1, 1),
   (1, 2, 1, 1), (0, 2, 1, 1), (0, 2, 2, 2), (0, 2, 3, 3), (0, 2, 4, 4), (0, 2, 5, 6), (0, 2, 0, 0), (0, 1, 0, 0),
   (0, 1, 6, 5), (1, 1, 5, 6), (1, 1, 0, 0), (1, 2, 0, 0), (1, 2, 6, 5), (1, 2, 4, 4), (1, 2, 3, 3), (1, 2, 2, 2),
   (1, 1, 2, 2), (1, 0, 2, 2), (1, 0, 1, 1), (1, 0, 0, 0), (1, 0, 6, 5), (0, 0, 5, 6)]
def arcOf (L : List (ℕ × ℕ × ℕ × ℕ)) (t : ℕ) : ℕ × ℕ × ℕ × ℕ := L.getD t (0, 0, 0, 0)
def ArcOk (M : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  e.1 < 3 ∧ e.2.1 < 3 ∧ ((e.2.2.1 = e.2.2.2 ∧ e.2.2.1 < M) ∨ (e.2.2.1 + 1 = M ∧ e.2.2.2 = M) ∨
    (e.2.2.1 = M ∧ e.2.2.2 + 1 = M))
def StepOk (M : ℕ) (e e' : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (e.1 = e'.1 ∧ e.2.1 = e'.2.1 ∧ ((e.2.2.2 + 1 = e'.2.2.1 ∧ e'.2.2.1 < M) ∨ (e'.2.2.1 + 1 = e.2.2.2 ∧ e.2.2.2 < M) ∨
    (e.2.2.2 = M ∧ e'.2.2.1 = 0) ∨ (e.2.2.2 = 0 ∧ e'.2.2.1 = M))) ∨
  (e.1 = e'.1 ∧ (e'.2.1 = e.2.1 + 1 ∨ e.2.1 = e'.2.1 + 1) ∧ e.2.2.2 = e'.2.2.1 ∧ e.2.2.2 % 2 = 0 ∧ e.2.2.2 < M) ∨
  (e.2.1 = e'.2.1 ∧ (e'.1 = e.1 + 1 ∨ e.1 = e'.1 + 1) ∧ e.2.2.2 = e'.2.2.1 ∧ e.2.2.2 % 2 = 1 ∧ e.2.2.2 < M)
instance (M : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Decidable (ArcOk M e) := by unfold ArcOk; infer_instance
instance (M : ℕ) (e e' : ℕ × ℕ × ℕ × ℕ) : Decidable (StepOk M e e') := by unfold StepOk; infer_instance
structure Pattern (M l : ℕ) (e : ℕ → ℕ × ℕ × ℕ × ℕ) : Prop where
  arc : ∀ t < l + 1, ArcOk M (e t)
  step : ∀ t < l, StepOk M (e t) (e (t + 1))
  close : StepOk M (e l) (e 0)
  inj : ∀ t < l + 1, ∀ t' < t, ¬ ((e t).1 = (e t').1 ∧ (e t).2.1 = (e t').2.1 ∧
    min (e t).2.2.1 (e t).2.2.2 = min (e t').2.2.1 (e t').2.2.2)
  cover : ∀ i < 3, ∀ j < 3, ∀ p < M, ∃ t < l + 1, (e t).1 = i ∧ (e t).2.1 = j ∧ min (e t).2.2.1 (e t).2.2.2 = p
def Links (l : ℕ) (e : ℕ → ℕ × ℕ × ℕ × ℕ) (i j p i' j' q : ℕ) : Prop :=
  ∃ t < l, ((e t).1 = i ∧ (e t).2.1 = j ∧ (e t).2.2.2 = p ∧ (e (t + 1)).1 = i' ∧ (e (t + 1)).2.1 = j' ∧
    (e (t + 1)).2.2.1 = q) ∨ ((e t).1 = i' ∧ (e t).2.1 = j' ∧ (e t).2.2.2 = q ∧ (e (t + 1)).1 = i ∧
    (e (t + 1)).2.1 = j ∧ (e (t + 1)).2.2.1 = p)
def placeOf (M N p : ℕ) : ℕ := if p = M then N - 1 else p
theorem Pattern.exists_cycleOn {M l : ℕ} {e : ℕ → ℕ × ℕ × ℕ × ℕ} {B : ℕ → ℕ → Prop} (P : Pattern M l e) (hl : 2 ≤ l)
    (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (h₀ : ∀ i j, i < 3 → j < 3 → B i j) (hM : M % 2 = 0) (hM4 : 4
      ≤ M)
    (hMN : M ≤ N) (hlong : N = M ∨ ∀ t < l + 1, (e t).2.2.1 = (e t).2.2.2 → (e t).2.2.1 + 1 < M) :
    ∃ E, CycleOn (bicirculant R S T) {v | ∃ i j, (i < 3 ∧ j < 3) ∧ v ∈ bicirculantCell K s (i • b + j • a)} E ∧
      ∀ i j p i' j' q, Links l e i j p i' j' q →
        s(ringAt w (i • b + j • a) (placeOf M N p), ringAt w (i' • b + j' • a) (placeOf M N q)) ∈ E := by
  obtain ⟨m, hm⟩ := h.ring.even
  have hper : ∀ c q, ringAt w c (q + N) = ringAt w c q := fun c q => (h.ring.ringAt_eq_iff).2 (by simp)
  set c : ℕ → ZMod n := fun t => (e t).1 • b + (e t).2.1 • a with hc
  set p : ℕ → ℕ := fun t => min (e t).2.2.1 (e t).2.2.2 with hp
  set q : ℕ → ℕ := fun t => if (e t).2.2.1 = (e t).2.2.2 then (e t).2.2.1 else N - 1 with hq
  set f : ℕ → Bool := fun t => decide ((e t).2.2.2 < (e t).2.2.1) with hf
  have hex : ∀ t < l + 1, (bif f t then p t else q t) = placeOf M N (e t).2.2.2 := fun t ht => by
    have h1 := (P.arc t ht).2.2
    simp only [hf, hp, hq, placeOf, Bool.cond_decide]
    split_ifs <;> omega
  have hen : ∀ t < l + 1, (bif f t then q t else p t) = placeOf M N (e t).2.2.1 := fun t ht => by
    have h1 := (P.arc t ht).2.2
    simp only [hf, hp, hq, placeOf, Bool.cond_decide]
    split_ifs <;> omega
  have hstep : ∀ t t', t < l + 1 → t' < l + 1 → StepOk M (e t) (e t') → (bicirculant R S T).Adj
      (ringAt w (c t) (placeOf M N (e t).2.2.2)) (ringAt w (c t') (placeOf M N (e t').2.2.1)) := by
    rintro t t' - - (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · simp only [hc, h1, h2]
      have h6 : ringAt w ((e t').1 • b + (e t').2.1 • a) (N - 1 + 1) = ringAt w ((e t').1 • b + (e t').2.1 • a) 0 := by
        rw [Nat.sub_add_cancel (by omega), ← hper _ 0, Nat.zero_add]
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [placeOf, placeOf, if_neg (by omega), if_neg (by omega), ← h3]
        exact h.ring.ringAt_adj R T _ _
      · rw [placeOf, placeOf, if_neg (by omega), if_neg (by omega), ← h3]
        exact (h.ring.ringAt_adj R T _ _).symm
      · rw [placeOf, placeOf, if_pos h3, if_neg (by omega), h4, ← h6]
        exact h.ring.ringAt_adj R T _ _
      · rw [placeOf, placeOf, if_pos h4, if_neg (by omega), h3, ← h6]
        exact (h.ring.ringAt_adj R T _ _).symm
    · simp only [hc, ← h3, h1, placeOf, if_neg (show ¬ (e t).2.2.2 = M by omega)]
      rcases h2 with h2 | h2
      · rw [h2]; exact h.right (Nat.even_iff.2 h4) _ _
      · rw [h2]; exact (h.right (Nat.even_iff.2 h4) _ _).symm
    · simp only [hc, ← h3, h1, placeOf, if_neg (show ¬ (e t).2.2.2 = M by omega)]
      rcases h2 with h2 | h2
      · rw [h2]; exact h.down (Nat.odd_iff.2 h4) _ _
      · rw [h2]; exact (h.down (Nat.odd_iff.2 h4) _ _).symm
  obtain ⟨E, hE, h1, -⟩ := h.ring.exists_cycleOn_arcs (R := R) (T := T) hl (c := c) (p := p) (q := q) (f := f)
    (fun t ht => by
      have h1 := (P.arc t (by omega)).2.2
      simp only [hp, hq]
      split_ifs <;> omega)
    (fun t t' h1 h2 => by
      by_cases h3 : (e t).1 = (e t').1 ∧ (e t).2.1 = (e t').2.1
      · refine .inr ⟨by simp only [hc, h3.1, h3.2], 0, ?_⟩
        have h4 := P.inj t' (by omega) t h1
        have h5 := (P.arc t (by omega)).2.2
        have h6 := (P.arc t' (by omega)).2.2
        simp only [hp, hq]
        split_ifs <;> omega
      · have h5 := P.arc t (by omega)
        have h6 := P.arc t' (by omega)
        exact .inl (hB.disjoint (h₀ _ _ h5.1 h5.2.1) (h₀ _ _ h6.1 h6.2.1) h3))
    (fun t ht => by
      rw [hex t (by omega), hen (t + 1) (by omega)]
      exact hstep _ _ (by omega) (by omega) (P.step t ht))
    (by
      rw [hex l (by omega), hen 0 (by omega)]
      exact hstep _ _ (by omega) (by omega) P.close)
  refine ⟨E, ?_, ?_⟩
  · convert hE using 1
    ext v
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, hv⟩
      obtain ⟨k, rfl⟩ := (h.ring.mem_cell_iff _).1 hv
      have hk := Nat.mod_lt k (show 0 < N by omega)
      obtain ⟨t, ht, rfl, rfl, h4⟩ := P.cover i hi j hj (min (k % N) (M - 1)) (by omega)
      refine ⟨t, by omega, k % N, ?_, ?_, (h.ring.ringAt_eq_iff).2 (Nat.mod_mod _ _)⟩
      · simp only [hp, h4]; omega
      · have h5 := (P.arc t ht).2.2
        simp only [hq]
        split_ifs with h6
        · rcases hlong with h7 | h7
          · omega
          · have := h7 t ht h6; omega
        · omega
    · rintro ⟨t, ht, i, -, -, rfl⟩
      have h5 := P.arc t (by omega)
      exact ⟨_, _, ⟨h5.1, h5.2.1⟩, h.ring.ringAt_mem _ _⟩
  · rintro i j k i' j' k' ⟨t, ht, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have := h1 t ht
      rwa [hex t (by omega), hen (t + 1) (by omega)] at this
    · have := h1 t ht
      rw [hex t (by omega), hen (t + 1) (by omega)] at this
      rwa [Sym2.eq_swap]
theorem pattern_nine₄ : Pattern 4 35 (arcOf nine₄) := by constructor <;> decide +kernel
theorem pattern_nine₆ : Pattern 6 53 (arcOf nine₆) := by constructor <;> decide +kernel
instance (l : ℕ) (e : ℕ → ℕ × ℕ × ℕ × ℕ) (i j p i' j' q : ℕ) : Decidable (Links l e i j p i' j' q) := by
  unfold Links; infer_instance
theorem SpokeRing.ringFree (h : SpokeRing S K s N w) {X : Set (ZMod n ⊕ ZMod n)} {E : Set (Sym2 (ZMod n ⊕ ZMod n))}
    (hE : CycleOn (bicirculant R S T) X E) {c : ZMod n} {p : ℕ} (h1 : s(ringAt w c p, ringAt w c (p + 1)) ∈ E)
    (h2 : s(ringAt w c p, ringAt w c (p + N - 1)) ∈ E) : RingFree w E c p := by
  have h4 := h.four_le
  intro e he
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 he
  rw [h.mem_ringEdges_iff]
  refine ⟨fun h3 => hE.eq_or_eq h1 h2 (fun h5 => ?_) h3, ?_⟩
  · have := h.eq_of_lt (m := p) (by omega) (by omega) (by omega) (by omega) h5
    omega
  · rintro (rfl | rfl)
    exacts [h1, h2]
theorem Grid.isRich {B : ℕ → ℕ → Prop} (h : Grid R S T K s N w a b) (hB : GridInj K a b B)
    {E : Set (Sym2 (ZMod n ⊕ ZMod n))} {i₁ j₁ p₁ i₂ j₂ p₂ i₃ j₃ p₃ i₄ j₄ p₄ : ℕ} (h12 : i₁ ≠ i₂) (h34 : j₃ ≠ j₄)
    (e₁ : Even p₁) (e₂ : Even p₂) (e₃ : Odd p₃) (e₄ : Odd p₄)
    (b₁ : B i₁ j₁) (b₂ : B i₂ j₂ ∧ B i₂ (j₂ + 1)) (b₃ : B i₃ j₃) (b₄ : B i₄ j₄ ∧ B (i₄ + 1) j₄)
    (l₁ : s(ringAt w (i₁ • b + j₁ • a) p₁, ringAt w (i₁ • b + (j₁ + 1) • a) p₁) ∈ E)
    (l₂ : s(ringAt w (i₂ • b + j₂ • a) p₂, ringAt w (i₂ • b + (j₂ + 1) • a) p₂) ∈ E)
    (l₃ : s(ringAt w (i₃ • b + j₃ • a) p₃, ringAt w ((i₃ + 1) • b + j₃ • a) p₃) ∈ E)
    (l₄ : s(ringAt w (i₄ • b + j₄ • a) p₄, ringAt w ((i₄ + 1) • b + j₄ • a) p₄) ∈ E) : IsRich E := by
  have hne : ∀ {i j i' j' p q}, B i j → B i' j' → ¬ (i = i' ∧ j = j') →
      ringAt w (i • b + j • a) p ≠ ringAt w (i' • b + j' • a) q := fun h1 h2 h3 h4 =>
    Set.disjoint_left.1 (hB.disjoint h1 h2 h3) (h.ring.ringAt_mem _ _) (by rw [h4]; exact h.ring.ringAt_mem _ _)
  have n1 : s(ringAt w (i₁ • b + j₁ • a) p₁, ringAt w (i₁ • b + (j₁ + 1) • a) p₁) ≠
      s(ringAt w (i₂ • b + j₂ • a) p₂, ringAt w (i₂ • b + (j₂ + 1) • a) p₂) := fun h1 =>
    (Sym2.eq_iff.1 h1).elim (fun h2 => hne b₁ b₂.1 (by omega) h2.1) fun h2 => hne b₁ b₂.2 (by omega) h2.1
  have n2 : s(ringAt w (i₃ • b + j₃ • a) p₃, ringAt w ((i₃ + 1) • b + j₃ • a) p₃) ≠
      s(ringAt w (i₄ • b + j₄ • a) p₄, ringAt w ((i₄ + 1) • b + j₄ • a) p₄) := fun h1 =>
    (Sym2.eq_iff.1 h1).elim (fun h2 => hne b₃ b₄.1 (by omega) h2.1) fun h2 => hne b₃ b₄.2 (by omega) h2.1
  obtain ⟨x₁, x₁'⟩ := h.ring.exists_inl e₁
  obtain ⟨x₂, x₂'⟩ := h.ring.exists_inl e₂
  obtain ⟨x₃, x₃'⟩ := h.ring.exists_inr e₃
  obtain ⟨x₄, x₄'⟩ := h.ring.exists_inr e₄
  simp only [x₁', x₂'] at l₁ l₂ n1
  simp only [x₃', x₄'] at l₃ l₄ n2
  exact ⟨⟨_, _, _, _, l₁, l₂, n1⟩, _, _, _, _, l₃, l₄, n2⟩
theorem Grown.nine {B : ℕ → ℕ → Prop} (h : Grid R S T K s N w a b) (hB : GridInj K a b B)
    (h₀ : ∀ i j, i < 3 → j < 3 → B i j) :
    Grown R S T K s w a b (fun i j => i < 3 ∧ j < 3)
      (fun i j p => (i < 2 ∧ j = 2 ∧ p = 3) ∨ (i = 2 ∧ j < 3 ∧ p = 0)) := by
  have h4 := h.ring.four_le
  obtain ⟨m, hm⟩ := h.ring.even
  have hper : ∀ c q, ringAt w c (q + N) = ringAt w c q := fun c q => (h.ring.ringAt_eq_iff).2 (by simp)
  have h3 : ∀ c, ringAt w c (3 + N - 1) = ringAt w c 2 := fun c => by rw [show 3 + N - 1 = 2 + N by omega, hper]
  rcases Nat.lt_or_ge 4 N with h5 | h5
  · obtain ⟨E, hE, hl⟩ := pattern_nine₆.exists_cycleOn (by omega) h hB h₀ (by omega) (by omega) (by omega)
      (.inr (by decide +kernel))
    refine ⟨E, hE, h.isRich hB (i₁ := 0) (j₁ := 0) (p₁ := 4) (i₂ := 1) (j₂ := 0) (p₂ := 4) (i₃ := 0) (j₃ := 1) (p₃ := 1)
      (i₄ := 1) (j₄ := 2) (p₄ := 1) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (h₀ _ _ (by omega) (by omega)) ⟨h₀ _ _ (by omega) (by omega), h₀ _ _ (by omega) (by omega)⟩
      (h₀ _ _ (by omega) (by omega)) ⟨h₀ _ _ (by omega) (by omega), h₀ _ _ (by omega) (by omega)⟩
      (hl 0 0 4 0 1 4 (by decide +kernel)) (hl 1 0 4 1 1 4 (by decide +kernel)) (hl 0 1 1 1 1 1 (by decide +kernel))
      (hl 1 2 1 2 2 1 (by decide +kernel)), ?_⟩
    have k1 : ∀ i < 2, Links 53 (arcOf nine₆) i 2 3 i 2 4 ∧ Links 53 (arcOf nine₆) i 2 3 i 2 2 := by decide +kernel
    have k2 : ∀ j < 3, Links 53 (arcOf nine₆) 2 j 0 2 j 1 ∧ Links 53 (arcOf nine₆) 2 j 0 2 j 6 := by decide +kernel
    rintro i j p (⟨hi, rfl, rfl⟩ | ⟨rfl, hj, rfl⟩)
    · refine ⟨by omega, by omega, h.ring.ringFree hE (hl _ _ _ _ _ _ (k1 i hi).1) ?_⟩
      rw [h3]; exact hl _ _ _ _ _ _ (k1 i hi).2
    · refine ⟨by omega, by omega, h.ring.ringFree hE (hl _ _ _ _ _ _ (k2 j hj).1) ?_⟩
      rw [Nat.zero_add]; exact hl _ _ _ _ _ _ (k2 j hj).2
  · obtain rfl : N = 4 := by omega
    obtain ⟨E, hE, hl⟩ := pattern_nine₄.exists_cycleOn (by omega) h hB h₀ (by omega) (by omega) (by omega) (.inl rfl)
    refine ⟨E, hE, h.isRich hB (i₁ := 1) (j₁ := 0) (p₁ := 2) (i₂ := 2) (j₂ := 0) (p₂ := 2) (i₃ := 0) (j₃ := 0) (p₃ := 1)
      (i₄ := 1) (j₄ := 2) (p₄ := 1) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (h₀ _ _ (by omega) (by omega)) ⟨h₀ _ _ (by omega) (by omega), h₀ _ _ (by omega) (by omega)⟩
      (h₀ _ _ (by omega) (by omega)) ⟨h₀ _ _ (by omega) (by omega), h₀ _ _ (by omega) (by omega)⟩
      (hl 1 0 2 1 1 2 (by decide +kernel)) (hl 2 0 2 2 1 2 (by decide +kernel)) (hl 0 0 1 1 0 1 (by decide +kernel))
      (hl 1 2 1 2 2 1 (by decide +kernel)), ?_⟩
    have k1 : ∀ i < 2, Links 35 (arcOf nine₄) i 2 4 i 2 0 ∧
        (Links 35 (arcOf nine₄) i 2 3 i 2 2 ∨ Links 35 (arcOf nine₄) i 2 4 i 2 2) := by decide +kernel
    have k2 : ∀ j < 3, Links 35 (arcOf nine₄) 2 j 0 2 j 1 ∧ Links 35 (arcOf nine₄) 2 j 0 2 j 4 := by decide +kernel
    rintro i j p (⟨hi, rfl, rfl⟩ | ⟨rfl, hj, rfl⟩)
    · refine ⟨by omega, by omega, h.ring.ringFree hE ?_ ?_⟩
      · rw [show 3 + 1 = 0 + 4 by rfl, hper]; exact hl _ _ _ _ _ _ (k1 i hi).1
      · rw [h3]; exact (k1 i hi).2.elim (hl _ _ _ _ _ _) (hl _ _ _ _ _ _)
    · refine ⟨by omega, by omega, h.ring.ringFree hE (hl _ _ _ _ _ _ (k2 j hj).1) ?_⟩
      rw [Nat.zero_add]; exact hl _ _ _ _ _ _ (k2 j hj).2
end SimpleGraph
end
section
namespace SimpleGraph.SpokeRing
variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}
private theorem exists_chords (h : SpokeRing S K s N w) (hb : b ∈ T) (hbK : b ∈ K) (hb2 : b ≠ -b) :
    ∃ u v, 1 < u ∧ u < v ∧ v < N + 1 ∧ Odd u ∧ Odd v ∧
      (∀ c, (bicirculant R S T).Adj (ringAt w c 1) (ringAt w c u)) ∧
      ∀ c, (bicirculant R S T).Adj (ringAt w c 1) (ringAt w c v) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb2
  obtain ⟨i, h1, h2, h3, h4⟩ := h.exists_shift hbK odd_one 1
  obtain ⟨j, h5, h6, h7, h8⟩ := h.exists_shift (K.neg_mem hbK) odd_one 1
  obtain ⟨x, hx⟩ := h.exists_inr odd_one
  have hi : ∀ c, (bicirculant R S T).Adj (ringAt w c 1) (ringAt w c i) := fun c => by
    rw [← h4]; exact h.adj_right odd_one hb hb0 c
  have hj : ∀ c, (bicirculant R S T).Adj (ringAt w c 1) (ringAt w c j) := fun c => by
    rw [← h8]
    have := (h.adj_right (R := R) odd_one hb hb0 (c + -b)).symm
    rwa [neg_add_cancel_right] at this
  have hN : ringAt w 0 (1 + N) = ringAt w 0 1 := (h.ringAt_eq_iff).2 (by simp)
  have hi' : i ≠ 1 + N := by rintro rfl; exact (hi 0).ne hN.symm
  have hj' : j ≠ 1 + N := by rintro rfl; exact (hj 0).ne hN.symm
  have hij : i ≠ j := by
    rintro rfl
    have h9 := (h4 0).trans (h8 0).symm
    rw [hx, hx] at h9
    exact hb2 (by simpa using Sum.inr_injective h9)
  rcases Nat.lt_or_gt_of_ne hij with h9 | h9
  · exact ⟨i, j, h1, h9, by omega, h3, h7, hi, hj⟩
  · exact ⟨j, i, h5, h9, by omega, h7, h3, hj, hi⟩
theorem hasRichCycle_of_chord [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (haK : a ∉ K) (hb : b ∈ T)
    (hbK : b ∈ K) (hb2 : b ≠ -b) : HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have ha0 : a ≠ 0 := fun h => haK (h ▸ K.zero_mem)
  have h4 := h.four_le
  obtain ⟨u, v, hu, huv, hv, hu', hv', hcu, hcv⟩ := h.exists_chords (R := R) hb hbK hb2
  obtain ⟨u', rfl⟩ := hu'
  obtain ⟨v', rfl⟩ := hv'
  have hN := h.even
  obtain ⟨l, hdis, hcov⟩ := exists_translates K a
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hl => haK ?_
    obtain ⟨j, hj, h⟩ := (hcov a).1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a))
    obtain rfl : j = 0 := by omega
    simpa using h
  have hZ : ∀ i j, i < j → j ≤ m + 1 → Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) :=
    fun i j hij hj => disjoint_bicirculantCell fun h => hdis i j hij hj (i • a) (by simp) h
  have hA : ∀ c, ∃ E, PathOn (bicirculant R S T) (bicirculantCell K s c) E (ringAt w c 2)
      (ringAt w c (2 * u' + 1 + 1)) ∧ s(ringAt w c (N + 1), ringAt w c (2 * u' + 1)) ∈ E := by
    intro c
    obtain ⟨E1, h1⟩ := h.arc R T c (p := 2 * u' + 1 + 1) (q := N + 1) (by omega) (by omega)
    obtain ⟨E2, h2⟩ := h.arc R T c (p := 2) (q := 2 * u' + 1) (by omega) (by omega)
    have e : ringAt w c (N + 1) = ringAt w c 1 := (h.ringAt_eq_iff).2 (by simp)
    have h3 := h1.join h2.symm (Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => by
      have := h.eq_of_window 1 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
      omega) (e ▸ hcu c)
    refine ⟨_, h3.symm.congr fun x => ?_, .inr rfl⟩
    rw [h.mem_cell_window 1]
    constructor
    · rintro ⟨i, hi, hi', hx⟩
      rcases Nat.lt_or_ge (2 * u' + 1) i with h5 | h5
      · exact .inl ⟨i, by omega, by omega, hx⟩
      · exact .inr ⟨i, by omega, by omega, hx⟩
    · rintro (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) <;> exact ⟨i, by omega, by omega, hx⟩
  have hB : ∀ c, ∃ E, PathOn (bicirculant R S T) (bicirculantCell K s c) E (ringAt w c N)
      (ringAt w c (2 * v')) ∧ s(ringAt w c 1, ringAt w c (2 * v' + 1)) ∈ E := by
    intro c
    obtain ⟨E1, h1⟩ := h.arc R T c (p := 1) (q := 2 * v') (by omega) (by omega)
    obtain ⟨E2, h2⟩ := h.arc R T c (p := 2 * v' + 1) (q := N) (by omega) (by omega)
    have h3 := h1.symm.join h2 (Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => by
      have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
      omega) (hcv c)
    refine ⟨_, h3.symm.congr fun x => ?_, .inr rfl⟩
    rw [h.mem_cell_window 0]
    constructor
    · rintro ⟨i, hi, hi', hx⟩
      rcases Nat.lt_or_ge (2 * v') i with h5 | h5
      · exact .inr ⟨i, by omega, by omega, hx⟩
      · exact .inl ⟨i, by omega, by omega, hx⟩
    · rintro (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) <;> exact ⟨i, by omega, by omega, hx⟩
  have hC : ∀ c, ∃ X Y E F, X ∪ Y = bicirculantCell K s c ∧ Disjoint X Y ∧
      PathOn (bicirculant R S T) X E (ringAt w c 2) (ringAt w c N) ∧
      PathOn (bicirculant R S T) Y F (ringAt w c (2 * u' + 1 + 1)) (ringAt w c (2 * v')) := by
    intro c
    obtain ⟨E1, h1⟩ := h.arc R T c (p := 2) (q := 2 * u' + 1) (by omega) (by omega)
    obtain ⟨E2, h2⟩ := h.arc R T c (p := 1) (q := 1) le_rfl (by omega)
    obtain ⟨E3, h3⟩ := h.arc R T c (p := 2 * v' + 1) (q := N) (by omega) (by omega)
    obtain ⟨E4, h4⟩ := h.arc R T c (p := 2 * u' + 1 + 1) (q := 2 * v') (by omega) (by omega)
    have h5 := h1.join h2 (Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => by
      have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
      omega) (hcu c).symm
    have h6 := h5.join h3 (Set.disjoint_left.2 fun x hxx ⟨j, hj, hj', hx'⟩ => by
      rcases hxx with ⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩ <;>
      · have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
        omega) (hcv c)
    refine ⟨_, _, _, _, ?_, ?_, h6, h4⟩
    · ext x
      rw [h.mem_cell_window 0]
      constructor
      · rintro (((⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) | ⟨i, hi, hi', hx⟩) | ⟨i, hi, hi', hx⟩) <;>
          exact ⟨i, by omega, by omega, hx⟩
      · rintro ⟨i, hi, hi', hx⟩
        rcases Nat.lt_or_ge 1 i with h7 | h7
        · rcases Nat.lt_or_ge (2 * u' + 1) i with h8 | h8
          · rcases Nat.lt_or_ge (2 * v') i with h9 | h9
            · exact .inl (.inr ⟨i, by omega, by omega, hx⟩)
            · exact .inr ⟨i, by omega, by omega, hx⟩
          · exact .inl (.inl (.inl ⟨i, by omega, by omega, hx⟩))
        · exact .inl (.inl (.inr ⟨i, by omega, by omega, hx⟩))
    · refine Set.disjoint_left.2 fun x hxx ⟨j, hj, hj', hx'⟩ => ?_
      rcases hxx with (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) | ⟨i, hi, hi', hx⟩ <;>
      · have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
        omega
  let f : ℕ → ℕ := fun j => if Even j then 2 else N
  let g : ℕ → ℕ := fun j => if Even j then 2 * u' + 1 + 1 else 2 * v'
  have hf : ∀ j, Even (f j) := fun j => by unfold f; split_ifs <;> [exact even_two; exact hN]
  have hg : ∀ j, Even (g j) := fun j => by unfold g; split_ifs <;> [exact ⟨u' + 1, by omega⟩; exact even_two_mul _]
  have hfg : ∀ j c, ringAt w c (f j) ≠ ringAt w c (g j) := fun j c h7 => by
    unfold f g at h7
    split_ifs at h7 <;>
    · have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) h7
      omega
  obtain ⟨E0, h0, h0'⟩ := hA ((0 : ℕ) • a)
  have hlast : ∃ F r t, PathOn (bicirculant R S T) (bicirculantCell K s ((m + 1) • a)) F
      (ringAt w ((m + 1) • a) (f m)) (ringAt w ((m + 1) • a) (g m)) ∧ Odd r ∧ Odd t ∧
      s(ringAt w ((m + 1) • a) r, ringAt w ((m + 1) • a) t) ∈ F := by
    by_cases hm : Even m
    · obtain ⟨F, h1, h2⟩ := hA ((m + 1) • a)
      exact ⟨F, _, _, by simpa only [f, g, if_pos hm] using h1, hN.add_one, odd_two_mul_add_one _, h2⟩
    · obtain ⟨F, h1, h2⟩ := hB ((m + 1) • a)
      exact ⟨F, _, _, by simpa only [f, g, if_neg hm] using h1, odd_one, odd_two_mul_add_one _, h2⟩
  obtain ⟨F, r, t, hF, hr, ht, hrt⟩ := hlast
  obtain ⟨E, hE, hE0, hEF, hEj⟩ := exists_cycleOn_strands (G := bicirculant R S T) (l := m)
    (Z := fun j => bicirculantCell K s (j • a))
    (a := fun j => ringAt w (j • a) (f j)) (b := fun j => ringAt w (j • a) (g j))
    (a' := fun j => ringAt w (j • a) (f (j - 1))) (b' := fun j => ringAt w (j • a) (g (j - 1)))
    hZ (by simpa [f, g] using h0)
    (fun j hj _ => by
      obtain ⟨X, Y, E1, E2, h1, h2, h3, h5⟩ := hC (j • a)
      by_cases hj' : Even j
      · have h6 : ¬ Even (j - 1) := by
          rw [Nat.not_even_iff_odd]; exact Nat.Even.sub_odd hj hj' odd_one
        refine ⟨X, Y, E1, E2, h1, h2, ?_, ?_⟩
        · simpa only [f, if_pos hj', if_neg h6] using h3.symm
        · simpa only [g, if_pos hj', if_neg h6] using h5.symm
      · have h6 : Even (j - 1) := Nat.Odd.sub_odd (Nat.not_even_iff_odd.1 hj') odd_one
        refine ⟨X, Y, E1, E2, h1, h2, ?_, ?_⟩
        · simpa only [f, if_neg hj', if_pos h6] using h3
        · simpa only [g, if_neg hj', if_pos h6] using h5)
    (by simpa using hF)
    (fun j _ => by simpa only [Nat.add_sub_cancel, succ_nsmul] using h.adj_left (hf j) ha ha0 (j • a))
    (fun j _ => by simpa only [Nat.add_sub_cancel, succ_nsmul] using h.adj_left (hg j) ha ha0 (j • a))
    (by simpa using hfg m _)
  rw [iUnion_cell_eq hcov] at hE
  obtain ⟨h1, h2⟩ := hEj m le_rfl
  have hD := hZ 0 (m + 1) (by omega) le_rfl
  have hD' := hZ m (m + 1) (by omega) le_rfl
  refine hE.hasRichCycle h1 h2 (fun h3 => ?_) (hE0 h0') (hEF hrt) (fun h3 => ?_)
    ⟨h.isLeft_ringAt (hf _), h.isLeft_ringAt (hf _), h.isLeft_ringAt (hg _), h.isLeft_ringAt (hg _)⟩
    ⟨h.isRight_ringAt hN.add_one, h.isRight_ringAt (odd_two_mul_add_one _), h.isRight_ringAt hr,
      h.isRight_ringAt ht⟩
  · rcases Sym2.eq_iff.1 h3 with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact hfg m _ h5
    · exact Set.disjoint_left.1 hD' (h.ringAt_mem _ _) (by rw [h5]; exact h.ringAt_mem _ _)
  · rcases Sym2.eq_iff.1 h3 with ⟨h5, -⟩ | ⟨h5, -⟩ <;>
      exact Set.disjoint_left.1 hD (h.ringAt_mem _ _) (by rw [h5]; exact h.ringAt_mem _ _)
theorem hasRichCycle_of_odd [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (haK : a ∉ K) (hb : b ∈ T)
    (hab : b - a ∈ K) (hodd : ∃ l : ℕ, Odd l ∧ l • a ∈ K) : HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have ha0 : a ≠ 0 := fun h => haK (h ▸ K.zero_mem)
  have hb0 : b ≠ 0 := by rintro rfl; exact haK (by simpa using hab)
  have h4 := h.four_le
  have hN := h.even
  obtain ⟨l, hdis, hcov⟩ := exists_translates K a
  obtain ⟨m, rfl, hm⟩ : ∃ m, l = m + 1 ∧ Odd m := by
    obtain ⟨j, hj, hj'⟩ := (hcov ((l + 1) • a)).1
      (AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem_zmultiples a _))
    have hl : (l + 1) • a ∈ K := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · simpa using hj'
      · exact absurd (by simp) (hdis 0 (l + 1 - j) (by omega) (by omega) ((l + 1 - j) • a)
          (by rw [sub_nsmul a (by omega)]; simpa [sub_eq_add_neg] using hj'))
    obtain ⟨k, hk, hk'⟩ := hodd
    have hmod : (k % (l + 1)) • a ∈ K := by
      have h1 : k • a = (k / (l + 1)) • ((l + 1) • a) + (k % (l + 1)) • a := by
        rw [← mul_nsmul', ← add_nsmul, Nat.div_add_mod']
      rw [h1] at hk'
      exact (K.add_mem_cancel_left (K.nsmul_mem hl _)).1 hk'
    have h0 : k % (l + 1) = 0 := by
      by_contra h0
      have := Nat.mod_lt k (show 0 < l + 1 by omega)
      exact hdis 0 (k % (l + 1)) (by omega) (by omega) ((k % (l + 1)) • a) (by simpa using hmod) (by simp)
    have h1 : Odd (l + 1) := Odd.of_dvd_nat hk (Nat.dvd_of_mod_eq_zero h0)
    have hl0 : l ≠ 0 := by rintro rfl; exact haK (by simpa using hl)
    exact ⟨l - 1, by omega, by obtain ⟨k, hk⟩ := h1; exact ⟨k - 1, by omega⟩⟩
  have hZ : ∀ i j, i < j → j ≤ m + 1 → Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) :=
    fun i j hij hj => disjoint_bicirculantCell fun h => hdis i j hij hj (i • a) (by simp) h
  choose! φ hφ1 hφ2 hφ3 hφ4 using fun i (hi : Odd i) => h.exists_shift hab hi i
  let z : ℕ → ℕ := fun t => φ^[t] 1
  have hz : ∀ t, Odd (z t) := fun t => by
    induction t with
    | zero => exact odd_one
    | succ t ih => simpa only [z, Function.iterate_succ_apply'] using hφ3 _ ih
  have hzs : ∀ t, z (t + 1) = φ (z t) := fun t => Function.iterate_succ_apply' φ t 1
  have hz1 : ∀ t, z t < z (t + 1) := fun t => by rw [hzs]; exact hφ1 _ (hz t)
  have hz2 : ∀ t, z (t + 1) ≤ z t + N := fun t => by rw [hzs]; exact hφ2 _ (hz t)
  have hzadj : ∀ t c, (bicirculant R S T).Adj (ringAt w c (z t)) (ringAt w (c + a) (z (t + 1))) := fun t c => by
    have h1 := h.adj_right (R := R) (hz t) hb hb0 c
    rwa [show c + b = c + a + (b - a) by abel, hφ4 _ (hz t), ← hzs] at h1
  let f : ℕ → ℕ := fun j => if Even j then z (j / 2) + 1 else z (j / 2 + 1) - 1
  have hf : ∀ j, Even (f j) := fun j => by
    unfold f
    split_ifs
    · exact (hz _).add_one
    · exact Nat.Odd.sub_odd (hz _) odd_one
  have hmid : ∀ j, 0 < j → j ≤ m → ∃ X Y E F, X ∪ Y = bicirculantCell K s (j • a) ∧ Disjoint X Y ∧
      PathOn (bicirculant R S T) X E (ringAt w (j • a) (f (j - 1))) (ringAt w (j • a) (f j)) ∧
      PathOn (bicirculant R S T) Y F (ringAt w (j • a) (z ((j + 1) / 2))) (ringAt w (j • a) (z (j / 2))) := by
    intro j hj _
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · have e1 : f (2 * t - 1) = z t - 1 := by
        have h1 : ¬ Even (2 * t - 1) := by rw [Nat.not_even_iff_odd]; exact ⟨t - 1, by omega⟩
        simp only [f, if_neg h1]
        congr 2
        omega
      have e2 : f (2 * t) = z t + 1 := by simp [f]
      have e3 : (2 * t + 1) / 2 = t := by omega
      have e4 : 2 * t / 2 = t := by omega
      have h0 : 0 < z t := (hz t).pos
      obtain ⟨E1, h1⟩ := h.arc R T ((2 * t) • a) (p := z t + 1) (q := z t + N - 1) (by omega) (by omega)
      obtain ⟨E2, h2⟩ := h.arc R T ((2 * t) • a) (p := z t + N) (q := z t + N) (by omega) (by omega)
      have e5 : ringAt w ((2 * t) • a) (z t + N) = ringAt w ((2 * t) • a) (z t) := (h.ringAt_eq_iff).2 (by simp)
      have e6 : ringAt w ((2 * t) • a) (z t + N - 1) = ringAt w ((2 * t) • a) (z t - 1) :=
        (h.ringAt_eq_iff).2 (by rw [Nat.sub_add_comm h0, Nat.add_mod_right])
      rw [e5] at h2
      rw [e1, e2, e3, e4, ← e6]
      refine ⟨_, _, E1, E2, ?_, ?_, h1.symm, h2⟩
      · ext x
        rw [h.mem_cell_window (z t)]
        constructor
        · rintro (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) <;> exact ⟨i, by omega, by omega, hx⟩
        · rintro ⟨i, hi, hi', hx⟩
          rcases Nat.lt_or_ge i (z t + N) with h7 | h7
          · exact .inl ⟨i, by omega, by omega, hx⟩
          · exact .inr ⟨i, by omega, by omega, hx⟩
      · refine Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => ?_
        have := h.eq_of_window (z t) (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
        omega
    · have e1 : f (2 * t + 1 - 1) = z t + 1 := by simp [f]
      have e4 : (2 * t + 1) / 2 = t := by omega
      have e2 : f (2 * t + 1) = z (t + 1) - 1 := by
        have h1 : ¬ Even (2 * t + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one t
        simp only [f, if_neg h1, e4]
      have e3 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      have h1 := hz1 t
      have h2 := hz2 t
      have h3 : z t + 2 ≤ z (t + 1) := by
        obtain ⟨i, hi⟩ := hz t
        obtain ⟨j, hj⟩ := hz (t + 1)
        omega
      obtain ⟨E1, h5⟩ := h.arc R T ((2 * t + 1) • a) (p := z t + 1) (q := z (t + 1) - 1) (by omega) (by omega)
      obtain ⟨E2, h6⟩ := h.arc R T ((2 * t + 1) • a) (p := z (t + 1)) (q := z t + N) (by omega) (by omega)
      have e5 : ringAt w ((2 * t + 1) • a) (z t + N) = ringAt w ((2 * t + 1) • a) (z t) :=
        (h.ringAt_eq_iff).2 (by simp)
      rw [e5] at h6
      rw [e1, e2, e3, e4]
      refine ⟨_, _, E1, E2, ?_, ?_, h5, h6⟩
      · ext x
        rw [h.mem_cell_window (z t)]
        constructor
        · rintro (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) <;> exact ⟨i, by omega, by omega, hx⟩
        · rintro ⟨i, hi, hi', hx⟩
          rcases Nat.lt_or_ge i (z (t + 1)) with h7 | h7
          · exact .inl ⟨i, by omega, by omega, hx⟩
          · exact .inr ⟨i, by omega, by omega, hx⟩
      · refine Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => ?_
        have := h.eq_of_window (z t) (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
        omega
  have hz0 : z 0 = 1 := rfl
  obtain ⟨E0, h0⟩ := h.arc R T ((0 : ℕ) • a) (p := z 0 + 1) (q := z 0 + N) (by omega) (by omega)
  have hc0 : {v | ∃ i, z 0 + 1 ≤ i ∧ i ≤ z 0 + N ∧ ringAt w ((0 : ℕ) • a) i = v} =
      bicirculantCell K s ((0 : ℕ) • a) := by
    ext x; exact (h.mem_cell_window (z 0) x).symm
  rw [hc0, show ringAt w ((0 : ℕ) • a) (z 0 + N) = ringAt w ((0 : ℕ) • a) (z 0) from
    (h.ringAt_eq_iff).2 (by simp)] at h0
  obtain ⟨t, rfl⟩ := hm
  have ht0 : 0 < z (t + 1) := (hz _).pos
  obtain ⟨F, hF⟩ := h.arc R T ((2 * t + 1 + 1) • a) (p := z (t + 1)) (q := z (t + 1) + N - 1) (by omega) (by omega)
  have hcl : {v | ∃ i, z (t + 1) ≤ i ∧ i ≤ z (t + 1) + N - 1 ∧ ringAt w ((2 * t + 1 + 1) • a) i = v} =
      bicirculantCell K s ((2 * t + 1 + 1) • a) := by
    ext x
    rw [h.mem_cell_window (z (t + 1) - 1)]
    constructor <;> rintro ⟨i, hi, hi', hx⟩ <;> exact ⟨i, by omega, by omega, hx⟩
  rw [hcl, show ringAt w ((2 * t + 1 + 1) • a) (z (t + 1) + N - 1) = ringAt w ((2 * t + 1 + 1) • a) (z (t + 1) - 1) from
    (h.ringAt_eq_iff).2 (by rw [Nat.sub_add_comm ht0, Nat.add_mod_right])] at hF
  have e1 : f (2 * t + 1) = z (t + 1) - 1 := by
    have h1 : ¬ Even (2 * t + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one t
    simp only [f, if_neg h1]
    congr 2
    omega
  have hne : ∀ c i j, Even i → Odd j → ringAt w c i ≠ ringAt w c j := fun c i j hi hj h1 => by
    obtain ⟨x, hx⟩ := h.exists_inl hi
    obtain ⟨y, hy⟩ := h.exists_inr hj
    rw [hx, hy] at h1
    exact Sum.inl_ne_inr h1
  obtain ⟨E, hE, -, -, hEj⟩ := exists_cycleOn_strands (G := bicirculant R S T) (l := 2 * t + 1)
    (Z := fun j => bicirculantCell K s (j • a))
    (a := fun j => ringAt w (j • a) (f j)) (b := fun j => ringAt w (j • a) (z (j / 2)))
    (a' := fun j => ringAt w (j • a) (f (j - 1))) (b' := fun j => ringAt w (j • a) (z ((j + 1) / 2)))
    hZ (by simpa [f] using h0) hmid
    (by simpa [e1, show (2 * t + 1 + 1 + 1) / 2 = t + 1 by omega] using hF.symm)
    (fun j _ => by simpa only [Nat.add_sub_cancel, succ_nsmul] using h.adj_left (hf j) ha ha0 (j • a))
    (fun j _ => by
      simpa only [show (j + 1 + 1) / 2 = j / 2 + 1 by omega, succ_nsmul] using hzadj (j / 2) (j • a))
    (hne _ _ _ (hf _) (hz _))
  rw [iUnion_cell_eq hcov] at hE
  obtain ⟨h1, h2⟩ := hEj 0 (by omega)
  obtain ⟨h3, h5⟩ := hEj 1 (by omega)
  have hD := hZ 0 1 (by omega) (by omega)
  have hD' := hZ 0 2 (by omega) (by omega)
  have key : ∀ i i' i'' i₃ : ℕ, s(ringAt w ((0 : ℕ) • a) i, ringAt w ((0 + 1 : ℕ) • a) i') ≠
      s(ringAt w ((1 : ℕ) • a) i'', ringAt w ((1 + 1 : ℕ) • a) i₃) := fun i i' i'' i₃ h6 => by
    rcases Sym2.eq_iff.1 h6 with ⟨h7, -⟩ | ⟨h7, -⟩
    · exact Set.disjoint_left.1 hD (h.ringAt_mem _ _) (by rw [h7]; exact h.ringAt_mem _ _)
    · exact Set.disjoint_left.1 hD' (h.ringAt_mem _ _) (by rw [h7]; exact h.ringAt_mem _ _)
  exact hE.hasRichCycle h1 h3 (key _ _ _ _) h2 h5 (key _ _ _ _)
    ⟨h.isLeft_ringAt (hf _), h.isLeft_ringAt (hf _), h.isLeft_ringAt (hf _), h.isLeft_ringAt (hf _)⟩
    ⟨h.isRight_ringAt (hz _), h.isRight_ringAt (hz _), h.isRight_ringAt (hz _), h.isRight_ringAt (hz _)⟩
end SimpleGraph.SpokeRing
end
section
namespace SimpleGraph.SpokeRing
variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}
private theorem exists_arcs [NeZero n] (h : SpokeRing S K s N w) {k : ZMod n} (hk : k ∈ K) :
    ∃ (P : ℕ) (p q : ℕ → ℕ), 0 < P ∧ (P = 1 → k = 0) ∧ (∀ i, p i ≤ q i ∧ q i < p i + N ∧ Even (p i) ∧ Odd (q i)) ∧
      (∀ i c, ringAt w (c + k) (q i) = ringAt w c (q (i + 1))) ∧
      (∀ c, ringAt w c (q P) = ringAt w c (q 0)) ∧
      (∀ c i j x y, i < P → j < P → p i ≤ x → x ≤ q i → p j ≤ y → y ≤ q j → ringAt w c x = ringAt w c y → i = j) ∧
      ∀ c x, ∃ i < P, ∃ y, p i ≤ y ∧ y ≤ q i ∧ ringAt w c y = ringAt w c x := by
  classical
  have h4 := h.four_le
  choose! φ hφ1 hφ2 hφ3 hφ4 using fun i (hi : Odd i) => h.exists_shift hk hi N
  let q : ℕ → ℕ := fun t => φ^[t] (N + 1)
  have hqs : ∀ t, q (t + 1) = φ (q t) := fun t => Function.iterate_succ_apply' φ t _
  have hq : ∀ t, Odd (q t) := fun t => by
    induction t with
    | zero => exact h.even.add_one
    | succ t ih => rw [hqs]; exact hφ3 _ ih
  have hqN : ∀ t, N < q t := fun t => by
    cases t with
    | zero => exact Nat.lt_succ_self N
    | succ t => rw [hqs]; exact hφ1 _ (hq t)
  have hstep : ∀ i c, ringAt w (c + k) (q i) = ringAt w c (q (i + 1)) := fun i c => by
    rw [hqs]; exact hφ4 _ (hq i) c
  have hmul : ∀ i c, ringAt w (c + i • k) (q 0) = ringAt w c (q i) := fun i => by
    induction i with
    | zero => intro c; simp
    | succ i ih => intro c; rw [← hstep, ← ih, succ_nsmul]; congr 1; abel
  obtain ⟨x0, hx0⟩ := h.exists_inr (hq 0)
  have hqx : ∀ i c, ringAt w c (q i) = .inr (x0 + (c + i • k)) := fun i c => by rw [← hmul, hx0]
  let O : ℕ → Prop := fun m => ∃ i, m % N = q i % N
  have hO : ∀ {m m'}, m % N = m' % N → O m → O m' := fun h1 ⟨i, hi⟩ => ⟨i, h1.symm.trans hi⟩
  have hOodd : ∀ {m}, O m → Odd m := fun {m} ⟨i, hi⟩ => by
    rw [← Nat.not_even_iff_odd, h.parity hi, Nat.not_even_iff_odd]; exact hq i
  let g : ℕ → ℕ := fun i => Nat.findGreatest O (q i - 1)
  have hOsub : ∀ i, O (q i - N) := fun i => ⟨i, by
    conv_rhs => rw [← Nat.sub_add_cancel (hqN i).le, Nat.add_mod_right]⟩
  have hg1 : ∀ i, q i - N ≤ g i := fun i => Nat.le_findGreatest (by omega) (hOsub i)
  have hg2 : ∀ i, O (g i) := fun i => Nat.findGreatest_spec (P := O) (by omega) (hOsub i)
  have hg3 : ∀ i, g i < q i := fun i => by
    have : g i ≤ q i - 1 := Nat.findGreatest_le _
    have := hqN i
    omega
  have hg4 : ∀ i m, g i < m → O m → q i ≤ m := fun i m h1 h2 => by
    by_contra h3
    exact Nat.findGreatest_is_greatest h1 (by omega) h2
  refine ⟨addOrderOf k, fun i => g i + 1, q, addOrderOf_pos k, fun h1 => AddMonoid.addOrderOf_eq_one_iff.1 h1,
    fun i => ⟨hg3 i, ?_, (hOodd (hg2 i)).add_one, hq i⟩, hstep, fun c => ?_, ?_, ?_⟩
  · have := hg1 i
    change q i < g i + 1 + N
    omega
  · rw [hqx, hqx, addOrderOf_nsmul_eq_zero, zero_nsmul]
  ·
    have key : ∀ i j x y, g i + 1 ≤ x → x ≤ q i → g j + 1 ≤ y → y ≤ q j → x % N = y % N →
        q i - x ≤ q j - y → q i % N = q j % N := by
      intro i j x y h1 h2 h3 h5 h6 h7
      have h8 : (y + (q i - x)) % N = q i % N := by
        rw [Nat.add_mod, ← h6, ← Nat.add_mod]
        congr 1
        omega
      have h9 := hg4 j (y + (q i - x)) (by omega) ⟨i, h8⟩
      rw [← h8]
      congr 1
      omega
    intro c i j x y hi hj h1 h2 h3 h5 h6
    have h7 := (h.ringAt_eq_iff).1 h6
    have h8 : q i % N = q j % N := by
      rcases Nat.le_total (q i - x) (q j - y) with h9 | h9
      · exact key i j x y h1 h2 h3 h5 h7 h9
      · exact (key j i y x h3 h5 h1 h2 h7.symm h9).symm
    have h9 : ringAt w 0 (q i) = ringAt w 0 (q j) := (h.ringAt_eq_iff).2 h8
    rw [hqx, hqx] at h9
    have h10 : i • k = j • k := by simpa using Sum.inr_injective h9
    exact nsmul_injOn_Iio_addOrderOf hi hj h10
  · intro c x
    have hex : ∃ m, x ≤ m ∧ O m := by
      obtain ⟨m, h1, -, h3⟩ := h.exists_mem_window x (q 0)
      exact ⟨m, h1.le, 0, h3⟩
    have hm1 := (Nat.find_spec hex).1
    have hm2 := (Nat.find_spec hex).2
    have hm3 : Nat.find hex ≤ x + N := by
      obtain ⟨m, h1, h2, h3⟩ := h.exists_mem_window x (q 0)
      exact (Nat.find_min' hex ⟨h1.le, 0, h3⟩).trans h2
    have hm4 : ∀ m, x ≤ m → O m → Nat.find hex ≤ m := fun m h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
    generalize Nat.find hex = m at hm1 hm2 hm3 hm4
    obtain ⟨i, hi⟩ := hm2
    have hi' : q (i % addOrderOf k) % N = m % N := by
      rw [hi, ← h.ringAt_eq_iff (c := 0), hqx, hqx, mod_addOrderOf_nsmul]
    have h1 := hqN (i % addOrderOf k)
    generalize hj : i % addOrderOf k = j at hi' h1
    have hjP : j < addOrderOf k := hj ▸ Nat.mod_lt _ (addOrderOf_pos k)
    have h2 : (q j - (m - x)) % N = x % N := by
      have h3 : q j - (m - x) + (m - x) ≡ x + (m - x) [MOD N] := by
        rw [Nat.sub_add_cancel (by omega), Nat.add_sub_cancel' hm1]; exact hi'
      exact Nat.ModEq.add_right_cancel' _ h3
    refine ⟨j, hjP, q j - (m - x), ?_, by omega, (h.ringAt_eq_iff).2 h2⟩
    by_contra h3
    change ¬ g j + 1 ≤ q j - (m - x) at h3
    have h5 : (x + (g j - (q j - (m - x)))) % N = g j % N := by
      rw [Nat.add_mod, ← h2, ← Nat.add_mod]
      congr 1
      omega
    have h6 := hm4 _ (Nat.le_add_right _ _) (hO h5.symm (hg2 j))
    have := hg3 j
    omega
theorem hasRichCycle_of_even [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (haK : a ∉ K) (hb : b ∈ T)
    (hab : b - a ∈ K) (hab0 : a + b ≠ 0) (heven : ∀ l : ℕ, l • a ∈ K → Even l) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have ha0 : a ≠ 0 := fun h => haK (h ▸ K.zero_mem)
  have hb0 : b ≠ 0 := by rintro rfl; exact haK (by simpa using hab)
  obtain ⟨l, hdis, hcov⟩ := exists_translates K a
  have hl : (l + 1) • a ∈ K := by
    obtain ⟨j, hj, hj'⟩ := (hcov ((l + 1) • a)).1
      (AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem_zmultiples a _))
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simpa using hj'
    · exact absurd (by simp) (hdis 0 (l + 1 - j) (by omega) (by omega) ((l + 1 - j) • a)
        (by rw [sub_nsmul a (by omega)]; simpa [sub_eq_add_neg] using hj'))
  obtain ⟨r, hr⟩ := heven _ hl
  have hr0 : 0 < r := by omega
  have hZ : ∀ i j : ℕ, i ≤ l → j ≤ l → i ≠ j →
      Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) := by
    have key : ∀ i j : ℕ, i < j → j ≤ l →
        Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) :=
      fun i j hij hj => disjoint_bicirculantCell fun h => hdis i j hij hj (i • a) (by simp) h
    intro i j hi hj hij
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1 hj
    · exact (key j i h1 hi).symm
  have hcell : ∀ t : ℕ, bicirculantCell K s (t • (a + b)) = bicirculantCell K s ((2 * t) • a) := fun t =>
    bicirculantCell_congr (by
      convert K.nsmul_mem hab t using 1
      rw [mul_comm, mul_nsmul', two_nsmul, ← nsmul_sub]
      congr 1; abel)
  have hcell' : ∀ t : ℕ, bicirculantCell K s (t • (a + b) + a) = bicirculantCell K s ((2 * t + 1) • a) := fun t =>
    bicirculantCell_congr (by
      convert K.nsmul_mem hab t using 1
      rw [succ_nsmul, add_sub_add_right_eq_sub, mul_comm, mul_nsmul', two_nsmul, ← nsmul_sub]
      congr 1; abel)
  have hk : r • (a + b) ∈ K := by
    have h1 : r • (a + b) = (l + 1) • a + r • (b - a) := by
      rw [hr, add_nsmul, ← nsmul_add, ← nsmul_add]; congr 1; abel
    rw [h1]
    exact K.add_mem hl (K.nsmul_mem hab r)
  obtain ⟨P, p, q, hP, hP1, hpq, hshift, hper, hinj, hsurj⟩ := h.exists_arcs hk
  let A : ZMod n → ℕ → Set (ZMod n ⊕ ZMod n) := fun c i => {v | ∃ x, p i ≤ x ∧ x ≤ q i ∧ ringAt w c x = v}
  have hA : ∀ c i, A c i ⊆ bicirculantCell K s c := fun c i v ⟨x, _, _, hx⟩ => hx ▸ h.ringAt_mem c x
  have hunit : ∀ t i : ℕ, ∃ E, PathOn (bicirculant R S T) (A (t • (a + b)) i ∪ A (t • (a + b) + a) i) E
      (ringAt w (t • (a + b)) (q i)) (ringAt w (t • (a + b) + a) (q i)) ∧
      s(ringAt w (t • (a + b)) (p i), ringAt w (t • (a + b) + a) (p i)) ∈ E := by
    intro t i
    obtain ⟨h1, h2, h3, -⟩ := hpq i
    obtain ⟨E1, hE1⟩ := h.arc R T (t • (a + b)) h1 h2
    obtain ⟨E2, hE2⟩ := h.arc R T (t • (a + b) + a) h1 h2
    refine ⟨_, hE1.symm.join hE2 (Set.disjoint_of_subset (hA _ i) (hA _ i) (disjoint_bicirculantCell ?_))
      (h.adj_left h3 ha ha0 _), .inr rfl⟩
    rw [sub_add_cancel_left]
    exact fun h5 => haK (K.neg_mem_iff.1 h5)
  choose D hD hDmem using hunit
  have hdisj : ∀ t i t' i' : ℕ, t < r → t' < r → i < P → i' < P → (t ≠ t' ∨ i ≠ i') →
      Disjoint (A (t • (a + b)) i ∪ A (t • (a + b) + a) i) (A (t' • (a + b)) i' ∪ A (t' • (a + b) + a) i') := by
    intro t i t' i' ht ht' hi hi' hne
    have harc : ∀ c, i ≠ i' → Disjoint (A c i) (A c i') := fun c h1 =>
      Set.disjoint_left.2 fun v ⟨x, hx, hx', hxv⟩ ⟨y, hy, hy', hyv⟩ =>
        h1 (hinj c i i' x y hi hi' hx hx' hy hy' (hxv.trans hyv.symm))
    have h1 : t ≠ t' → Disjoint (A (t • (a + b)) i) (A (t' • (a + b)) i') := fun h5 =>
      Set.disjoint_of_subset (hA _ i) (hA _ i') (by rw [hcell, hcell]; exact hZ _ _ (by omega) (by omega) (by omega))
    have h2 : Disjoint (A (t • (a + b)) i) (A (t' • (a + b) + a) i') :=
      Set.disjoint_of_subset (hA _ i) (hA _ i') (by rw [hcell, hcell']; exact hZ _ _ (by omega) (by omega) (by omega))
    have h3 : Disjoint (A (t • (a + b) + a) i) (A (t' • (a + b)) i') :=
      Set.disjoint_of_subset (hA _ i) (hA _ i') (by rw [hcell, hcell']; exact hZ _ _ (by omega) (by omega) (by omega))
    have h4 : t ≠ t' → Disjoint (A (t • (a + b) + a) i) (A (t' • (a + b) + a) i') := fun h5 =>
      Set.disjoint_of_subset (hA _ i) (hA _ i')
        (by rw [hcell', hcell']; exact hZ _ _ (by omega) (by omega) (by omega))
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    by_cases h5 : t = t'
    · subst h5
      have h6 := hne.resolve_left (by simp)
      exact ⟨⟨harc _ h6, h2⟩, h3, harc _ h6⟩
    · exact ⟨⟨h1 h5, h2⟩, h3, h4 h5⟩
  let x : ℕ → ZMod n ⊕ ZMod n := fun m => ringAt w ((m % r) • (a + b)) (q (m / r))
  let y : ℕ → ZMod n ⊕ ZMod n := fun m => ringAt w ((m % r) • (a + b) + a) (q (m / r))
  let Z : ℕ → Set (ZMod n ⊕ ZMod n) := fun m =>
    A ((m % r) • (a + b)) (m / r) ∪ A ((m % r) • (a + b) + a) (m / r)
  have hrP : 2 ≤ r * P := by
    rcases Nat.lt_or_ge 1 r with h1 | h1
    · exact Nat.mul_le_mul h1 hP
    · obtain rfl : r = 1 := by omega
      have : P ≠ 1 := fun h1 => hab0 (by simpa using hP1 h1)
      omega
  obtain ⟨L, hL⟩ : ∃ L, r * P = L + 2 := ⟨r * P - 2, by omega⟩
  have hdiv : ∀ m ≤ L + 1, m / r < P := fun m hm => Nat.div_lt_of_lt_mul (by omega)
  have hx : ∀ m, x m ∈ Z m := fun m => .inl ⟨_, (hpq _).1, le_rfl, rfl⟩
  have hy : ∀ m, y m ∈ Z m := fun m => .inr ⟨_, (hpq _).1, le_rfl, rfl⟩
  have hZd : ∀ i j, i < j → j ≤ L + 1 → Disjoint (Z i) (Z j) := fun i j hij hj =>
    hdisj _ _ _ _ (Nat.mod_lt _ hr0) (Nat.mod_lt _ hr0) (hdiv i (by omega)) (hdiv j hj) (by
      by_contra h1
      push Not at h1
      have h2 := Nat.div_add_mod i r
      have h3 := Nat.div_add_mod j r
      rw [h1.1, h1.2] at h2
      omega)
  have hlink : ∀ m, (bicirculant R S T).Adj (y m) (x (m + 1)) := by
    intro m
    have h1 := h.adj_right (R := R) (hpq (m / r)).2.2.2 hb hb0 ((m % r) • (a + b) + a)
    rw [add_assoc, ← succ_nsmul] at h1
    have h2 := Nat.div_add_mod m r
    have h3 := Nat.mod_lt m hr0
    rcases Nat.lt_or_ge (m % r + 1) r with h5 | h5
    · have h6 : (m + 1) % r = m % r + 1 := by
        rw [← h2, add_assoc, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_eq_of_lt h5]
      have h7 : (m + 1) / r = m / r := by
        rw [← h2, add_assoc, Nat.mul_add_div hr0, Nat.div_eq_of_lt h5, Nat.mul_add_div hr0, Nat.div_eq_of_lt h3]
      simpa only [x, h6, h7] using h1
    · have h8 : m + 1 = r * (m / r + 1) := by rw [Nat.mul_succ]; omega
      have h6 : (m + 1) % r = 0 := by rw [h8, Nat.mul_mod_right]
      have h7 : (m + 1) / r = m / r + 1 := by rw [h8, Nat.mul_div_cancel_left _ hr0]
      have h9 : m % r + 1 = r := by omega
      have h10 := hshift (m / r) 0
      rw [zero_add] at h10
      rw [h9, h10] at h1
      simpa only [x, h6, h7, zero_nsmul] using h1
  have hclose : (bicirculant R S T).Adj (y (L + 1)) (x 0) := by
    have h1 := hlink (L + 1)
    have h2 : x (L + 1 + 1) = x 0 := by
      have h3 : (L + 1 + 1) % r = 0 := by rw [show L + 1 + 1 = r * P by omega, Nat.mul_mod_right]
      have h4 : (L + 1 + 1) / r = P := by rw [show L + 1 + 1 = r * P by omega, Nat.mul_div_cancel_left _ hr0]
      simp only [x, h3, h4, hper, Nat.zero_mod, Nat.zero_div]
    rwa [h2] at h1
  obtain ⟨E, hE, hDE, hjoin, hEsub⟩ := PathOn.chain (G := bicirculant R S T) (l := L + 1) (Z := Z)
    (D := fun m => D (m % r) (m / r)) (x := x) (y := y) (fun m _ => hD _ _) hZd (fun m _ => hlink m)
  have hxy : x 0 ≠ y 0 := fun h1 => by
    have h2 : Disjoint (bicirculantCell K s ((0 % r) • (a + b))) (bicirculantCell K s ((0 % r) • (a + b) + a)) := by
      rw [hcell, hcell']; exact hZ _ _ (by simp) (by rw [Nat.zero_mod]; omega) (by omega)
    have h3 : x 0 ∈ bicirculantCell K s ((0 % r) • (a + b)) := h.ringAt_mem _ _
    have h5 : y 0 ∈ bicirculantCell K s ((0 % r) • (a + b) + a) := h.ringAt_mem _ _
    exact Set.disjoint_left.1 h2 h3 (h1 ▸ h5)
  have hne : ∀ i j, i < j → j ≤ L + 1 → ∀ v ∈ Z i, v ∉ Z j := fun i j h1 h2 v h3 =>
    Set.disjoint_left.1 (hZd i j h1 h2) h3
  have hnew : s(y (L + 1), x 0) ∉ E := by
    intro h1
    rcases hEsub _ h1 with ⟨j, hj, h2⟩ | ⟨j, hj, h2⟩
    · obtain ⟨c, -, hcX, hcE⟩ := hD (j % r) (j / r)
      have h3 : y (L + 1) ∈ Z j := (hcX _).1 (c.fst_mem_support_of_mem_edges ((hcE _).2 h2))
      have h5 : x 0 ∈ Z j := (hcX _).1 (c.snd_mem_support_of_mem_edges ((hcE _).2 h2))
      rcases Nat.lt_or_ge 0 j with h6 | h6
      · exact hne 0 j h6 hj _ (hx 0) h5
      · exact hne j (L + 1) (by omega) le_rfl _ h3 (hy _)
    · rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact hne j (L + 1) hj le_rfl _ (hy j) (h3 ▸ hy _)
      · rcases Nat.lt_or_ge 0 j with h6 | h6
        · exact hne 0 j h6 (by omega) _ (hx 0) (h3 ▸ hy j)
        · obtain rfl : j = 0 := by omega
          exact hxy h3
  have hcyc := hE.close hclose hnew
  have hset : {v | ∃ j ≤ L + 1, v ∈ Z j} = {v | ∃ j ≤ l, v ∈ bicirculantCell K s (j • a)} := by
    ext v
    constructor
    · rintro ⟨m, -, h1 | h1⟩
      · exact ⟨2 * (m % r), by have := Nat.mod_lt m hr0; omega, hcell _ ▸ hA _ _ h1⟩
      · exact ⟨2 * (m % r) + 1, by have := Nat.mod_lt m hr0; omega, hcell' _ ▸ hA _ _ h1⟩
    · rintro ⟨j, hj, h1⟩
      have key : ∀ t i, t < r → i < P → ∃ m ≤ L + 1, m % r = t ∧ m / r = i := fun t i ht hi =>
        ⟨r * i + t, by
          have : r * (i + 1) ≤ r * P := Nat.mul_le_mul_left r hi
          rw [Nat.mul_succ] at this
          omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht],
          by rw [Nat.mul_add_div hr0, Nat.div_eq_of_lt ht, add_zero]⟩
      rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
      · rw [← hcell] at h1
        obtain ⟨z, rfl⟩ := (h.mem_cell_iff _).1 h1
        obtain ⟨i, hi, z', h2, h3, h5⟩ := hsurj (t • (a + b)) z
        obtain ⟨m, hm, rfl, rfl⟩ := key t i (by omega) hi
        exact ⟨m, hm, .inl ⟨z', h2, h3, h5⟩⟩
      · rw [← hcell'] at h1
        obtain ⟨z, rfl⟩ := (h.mem_cell_iff _).1 h1
        obtain ⟨i, hi, z', h2, h3, h5⟩ := hsurj (t • (a + b) + a) z
        obtain ⟨m, hm, rfl, rfl⟩ := key t i (by omega) hi
        exact ⟨m, hm, .inr ⟨z', h2, h3, h5⟩⟩
  rw [hset, iUnion_cell_eq hcov] at hcyc
  have h1 := hDE 0 (by omega) (hDmem _ _)
  have h2 := hDE 1 (by omega) (hDmem _ _)
  have h3 := hjoin 0 (by omega)
  have hpZ : ∀ m, ringAt w ((m % r) • (a + b)) (p (m / r)) ∈ Z m := fun m => .inl ⟨_, le_rfl, (hpq _).1, rfl⟩
  have hpZ' : ∀ m, ringAt w ((m % r) • (a + b) + a) (p (m / r)) ∈ Z m := fun m => .inr ⟨_, le_rfl, (hpq _).1, rfl⟩
  refine hcyc.hasRichCycle (.inr h1) (.inr h2) (fun h5 => ?_) (.inl rfl) (.inr h3) (fun h5 => ?_)
    ⟨h.isLeft_ringAt (hpq _).2.2.1, h.isLeft_ringAt (hpq _).2.2.1, h.isLeft_ringAt (hpq _).2.2.1,
      h.isLeft_ringAt (hpq _).2.2.1⟩
    ⟨h.isRight_ringAt (hpq _).2.2.2, h.isRight_ringAt (hpq _).2.2.2, h.isRight_ringAt (hpq _).2.2.2,
      h.isRight_ringAt (hpq _).2.2.2⟩
  · rcases Sym2.eq_iff.1 h5 with ⟨h6, -⟩ | ⟨h6, -⟩
    · exact hne 0 1 (by omega) (by omega) _ (hpZ 0) (h6 ▸ hpZ 1)
    · exact hne 0 1 (by omega) (by omega) _ (hpZ 0) (h6 ▸ hpZ' 1)
  · rcases Sym2.eq_iff.1 h5 with ⟨h6, -⟩ | ⟨-, h6⟩
    · exact hne 0 (L + 1) (by omega) le_rfl _ (hy 0) (h6 ▸ hy _)
    · exact hxy h6
theorem hasRichCycle_of_next [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (haK : a ∉ K) (ha2 : a ≠ -a)
    (hb : b ∈ T) (hb' : -b ∈ T) (hab : b - a ∈ K) : HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  by_cases h1 : ∀ l : ℕ, l • a ∈ K → Even l
  · by_cases h2 : a + b = 0
    · have h3 : -b = a := neg_eq_of_add_eq_zero_left h2
      exact h.hasRichCycle_of_even ha haK (b := a) (h3 ▸ hb') (by simp) (fun h4 => ha2 (eq_neg_of_add_eq_zero_left h4))
        h1
    · exact h.hasRichCycle_of_even ha haK hb hab h2 h1
  · push Not at h1
    obtain ⟨l, h2, h3⟩ := h1
    exact h.hasRichCycle_of_odd ha haK hb hab ⟨l, Nat.not_even_iff_odd.mp h3, h2⟩
end SimpleGraph.SpokeRing
end
section
namespace SimpleGraph.SpokeRing
variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}
theorem hasRichCycle_of_five (h : SpokeRing S K s N w) (ha : a ∈ R) (hb : b ∈ T) (hb0 : b ≠ 0) (hab : b - 2 • a ∈ K)
    (hdis : ∀ i j : ℕ, i < j → j ≤ 4 → ∀ x, x - i • a ∈ K → x - j • a ∉ K)
    (hcov : ∀ x, x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ j ≤ 4, x - j • a ∈ K) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have h4 := h.four_le
  obtain ⟨m, hm⟩ := h.even
  have ha0 : a ≠ 0 := by rintro rfl; exact hdis 0 1 (by omega) (by omega) 0 (by simp) (by simp)
  have hper : ∀ c q, ringAt w c (q + N) = ringAt w c q := fun c q => (h.ringAt_eq_iff).2 (by simp)
  have hd : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
      Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) := by
    intro i j hi hj hij
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact disjoint_bicirculantCell (hdis i j h1 (by omega) (i • a) (by simp))
    · exact (disjoint_bicirculantCell (hdis j i h1 (by omega) (j • a) (by simp))).symm
  have hne : ∀ {i j : ℕ} {p q}, i < 5 → j < 5 → i ≠ j → ringAt w (i • a) p ≠ ringAt w (j • a) q := fun h1 h2 h3 h5 =>
    Set.disjoint_left.1 (hd _ _ h1 h2 h3) (h.ringAt_mem _ _) (by rw [h5]; exact h.ringAt_mem _ _)
  have hA : ∀ (i : ℕ) {p}, Even p → (bicirculant R S T).Adj (ringAt w (i • a) p) (ringAt w ((i + 1) • a) p) :=
    fun i p hp => by rw [succ_nsmul]; exact h.adj_left hp ha ha0 _
  have hBs : ∀ (i : ℕ) {p q}, Odd p → (∀ c, ringAt w (c + (b - 2 • a)) p = ringAt w c q) →
      (bicirculant R S T).Adj (ringAt w (i • a) p) (ringAt w ((i + 2) • a) q) := fun i p q hp hq => by
    rw [← hq, add_nsmul, add_assoc, add_sub_cancel]; exact h.adj_right hp hb hb0 _
  have hcell : ∀ {J : ℕ → ℕ} {p q : ℕ → ℕ}, (∀ t ≤ 7, J t ≤ 4) →
      (∀ j ≤ 4, ∀ k, ∃ t ≤ 7, J t = j ∧ ∃ i, p t ≤ i ∧ i ≤ q t ∧ i % N = k % N) →
      {v | ∃ t ≤ 7, ∃ i, p t ≤ i ∧ i ≤ q t ∧ ringAt w (J t • a) i = v} =
        bicirculantPart (K ⊔ AddSubgroup.zmultiples a) s := fun {J p q} h1 h2 => by
    rw [← iUnion_cell_eq hcov]
    ext v
    constructor
    · rintro ⟨t, ht, i, -, -, rfl⟩
      exact ⟨_, h1 t ht, h.ringAt_mem _ _⟩
    · rintro ⟨j, hj, hv⟩
      obtain ⟨k, rfl⟩ := (h.mem_cell_iff _).1 hv
      obtain ⟨t, ht, rfl, i, h3, h5, h6⟩ := h2 j hj k
      exact ⟨t, ht, i, h3, h5, (h.ringAt_eq_iff).2 h6⟩
  have hsym : ∀ {i j i' j' : ℕ} {p p' q q'}, i < 5 → i' < 5 → j' < 5 → i ≠ i' → i ≠ j' →
      s(ringAt w (i • a) p, ringAt w (j • a) q) ≠ s(ringAt w (i' • a) p', ringAt w (j' • a) q') :=
    fun h1 h2 h3 h5 h6 h7 => (Sym2.eq_iff.1 h7).elim (fun h8 => hne h1 h2 h5 h8.1) fun h8 => hne h1 h3 h6 h8.1
  by_cases hk : b - 2 • a = 0
  · have hB : ∀ (i : ℕ) {p}, Odd p → (bicirculant R S T).Adj (ringAt w (i • a) p) (ringAt w ((i + 2) • a) p) :=
      fun i p hp => hBs i hp fun c => by rw [hk, add_zero]
    have o1 : Odd (1 + N) := ⟨m, by omega⟩
    have d2 : Even 2 := even_two
    have d3 : Odd 3 := by decide
    have d4 : Even 4 := by decide
    obtain ⟨E, hE, hl, -⟩ := h.exists_cycleOn_arcs (R := R) (T := T) (l := 7) (by omega)
      (c := fun t => ([0, 2, 1, 3, 4, 2, 3, 1].getD t 0 : ℕ) • a)
      (p := fun t => [2, 4, 4, 4, 4, 2, 2, 2].getD t 0)
      (q := fun t => [1 + N, 1 + N, 1 + N, 1 + N, 3 + N, 3, 3, 3].getD t 0)
      (f := fun t => [false, true, false, true, false, true, false, true].getD t false)
      (fun t ht => by interval_cases t <;> simp <;> omega)
      (fun t t' h1 h2 => by
        interval_cases t' <;> interval_cases t <;>
          first
          | exact .inl (hd _ _ (by decide) (by decide) (by decide))
          | exact .inr ⟨rfl, 2, by simp; omega⟩)
      (fun t ht => by
        interval_cases t
        · exact hB 0 o1
        · exact (hA 1 d4).symm
        · exact hB 1 o1
        · exact hA 3 d4
        · change (bicirculant R S T).Adj (ringAt w (4 • a) (3 + N)) (ringAt w (2 • a) 3)
          rw [hper]; exact (hB 2 d3).symm
        · exact hA 2 d2
        · exact (hB 1 d3).symm)
      (hA 0 even_two).symm
    rw [hcell (J := fun t => [0, 2, 1, 3, 4, 2, 3, 1].getD t 0) (fun t ht => by interval_cases t <;> simp) (by
      intro j hj k
      obtain ⟨i, h1, h2, h3⟩ := h.exists_mem_window 1 k
      obtain ⟨i', h1', h2', h3'⟩ := h.exists_mem_window 3 k
      interval_cases j
      · exact ⟨0, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i ≤ 3
        · exact ⟨7, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
        · exact ⟨2, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i ≤ 3
        · exact ⟨5, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
        · exact ⟨1, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i ≤ 3
        · exact ⟨6, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
        · exact ⟨3, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · exact ⟨4, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩)] at hE
    exact hE.hasRichCycle (hl 1 (by omega)) (hl 3 (by omega))
      (hsym (i := 2) (j := 1) (i' := 3) (j' := 4) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hl 0 (by omega)) (hl 2 (by omega))
      (hsym (i := 0) (j := 2) (i' := 1) (j' := 3) (by omega) (by omega) (by omega) (by omega) (by omega))
      ⟨h.isLeft_ringAt d4, h.isLeft_ringAt d4, h.isLeft_ringAt d4,
        h.isLeft_ringAt d4⟩
      ⟨h.isRight_ringAt o1, h.isRight_ringAt o1, h.isRight_ringAt o1, h.isRight_ringAt o1⟩
  · obtain ⟨β, b1, b2, b3, b4⟩ := h.exists_shift hab odd_one 1
    obtain ⟨γ, c1, c2, c3, c4⟩ := h.exists_shift hab b3 β
    have hfix : ∀ p, Odd p → (∀ c, ringAt w (c + (b - 2 • a)) p = ringAt w c p) → False := fun p hp h1 => by
      obtain ⟨x, hx⟩ := h.exists_inr hp
      have h2 := h1 0
      rw [hx, hx] at h2
      exact hk (by simpa using Sum.inr_injective h2)
    have b5 : β ≠ 1 + N := fun h1 => hfix 1 odd_one fun c => by rw [b4, h1, hper]
    have c5 : γ ≠ β + N := fun h1 => hfix β b3 fun c => by rw [c4, h1, hper]
    have hB1 : ∀ i : ℕ, (bicirculant R S T).Adj (ringAt w (i • a) (1 + N)) (ringAt w ((i + 2) • a) β) := fun i => by
      rw [hper]; exact hBs i odd_one b4
    have hB2 : ∀ i : ℕ, (bicirculant R S T).Adj (ringAt w (i • a) β) (ringAt w ((i + 2) • a) γ) := fun i => hBs i b3 c4
    obtain ⟨β', hβ'⟩ := b3
    obtain ⟨γ', hγ'⟩ := c3
    have e1 : Even (β + 1) := ⟨β' + 1, by omega⟩
    have e2 : Even (γ - 1) := ⟨γ', by omega⟩
    have e3 : Even (β + N - 1) := ⟨β' + m, by omega⟩
    have o1 : Odd (1 + N) := ⟨m, by omega⟩
    have oβ : Odd β := ⟨β', hβ'⟩
    have oγ : Odd γ := ⟨γ', hγ'⟩
    obtain ⟨E, hE, hl, -⟩ := h.exists_cycleOn_arcs (R := R) (T := T) (l := 7) (by omega)
      (c := fun t => ([0, 2, 4, 3, 1, 2, 3, 1].getD t 0 : ℕ) • a)
      (p := fun t => [2, β, γ, β, β + 1, β + 1, γ, 2].getD t 0)
      (q := fun t => [1 + N, β, γ - 1 + N, γ - 1, 1 + N, β + N - 1, β + N - 1, β].getD t 0)
      (f := fun t => [false, false, false, true, true, false, true, true].getD t false)
      (fun t ht => by interval_cases t <;> simp <;> omega)
      (fun t t' h1 h2 => by
        interval_cases t' <;> interval_cases t <;>
          first
          | exact .inl (hd _ _ (by decide) (by decide) (by decide))
          | exact .inr ⟨rfl, 2, by simp; omega⟩
          | exact .inr ⟨rfl, β, by simp; omega⟩)
      (fun t ht => by
        interval_cases t
        · exact hB1 0
        · exact hB2 2
        · change (bicirculant R S T).Adj (ringAt w (4 • a) (γ - 1 + N)) (ringAt w (3 • a) (γ - 1))
          rw [hper]; exact (hA 3 e2).symm
        · exact (hB1 1).symm
        · exact hA 1 e1
        · exact hA 2 e3
        · exact (hB2 1).symm)
      (hA 0 even_two).symm
    rw [hcell (J := fun t => [0, 2, 4, 3, 1, 2, 3, 1].getD t 0) (fun t ht => by interval_cases t <;> simp) (by
      intro j hj k
      obtain ⟨i, h1, h2, h3⟩ := h.exists_mem_window 1 k
      obtain ⟨i', h1', h2', h3'⟩ := h.exists_mem_window (β - 1) k
      obtain ⟨i'', h1'', h2'', h3''⟩ := h.exists_mem_window (γ - 1) k
      interval_cases j
      · exact ⟨0, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i ≤ β
        · exact ⟨7, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
        · exact ⟨4, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i' ≤ β
        · exact ⟨1, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩
        · exact ⟨5, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩
      · by_cases h5 : i' ≤ γ - 1
        · exact ⟨3, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩
        · exact ⟨6, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩
      · exact ⟨2, by omega, rfl, i'', by simp; omega, by simp; omega, h3''⟩)] at hE
    have e2' : Even (γ - 1 + N) := e2.add ⟨m, hm⟩
    exact hE.hasRichCycle (hl 2 (by omega)) (hl 4 (by omega))
      (hsym (i := 4) (j := 3) (i' := 1) (j' := 2) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hl 0 (by omega)) (hl 6 (by omega))
      (hsym (i := 0) (j := 2) (i' := 3) (j' := 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      ⟨h.isLeft_ringAt e2', h.isLeft_ringAt e2, h.isLeft_ringAt e1, h.isLeft_ringAt e1⟩
      ⟨h.isRight_ringAt o1, h.isRight_ringAt oβ, h.isRight_ringAt oγ, h.isRight_ringAt oβ⟩
end SimpleGraph.SpokeRing
end
section
namespace SimpleGraph
open scoped Pointwise
variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n} {B : ℕ → ℕ → Prop} {l μ ρ : ℕ}
namespace Grown
theorem finish {A : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℕ → Prop} {x r t k m : ℕ} (h : Grid R S T K s N w a b)
    (hB : GridInj K a b B) (g : Grown R S T K s w a b A F) (hAB : ∀ i j, A i j → B i j) (hl : 2 ≤ l)
    (hk : l % 2 = 0 ∨ k % 2 = 0) (hx : x = 0 ∨ x = 2) (hF : ∀ j, t ≤ j → j < t + l → F r j x) (hm : 2 * m ≤ l)
    (h₁ : ∀ i j, r < i → i ≤ r + k → t ≤ j → j < t + l → B i j ∧ ¬ A i j)
    (h₂ : ∀ j, t ≤ j → j < t + 2 * m → B (r + k + 1) j ∧ ¬ A (r + k + 1) j) :
    ∃ F', Grown R S T K s w a b (fun i j => A i j ∨ (r < i ∧ i ≤ r + k ∧ t ≤ j ∧ j < t + l) ∨
      (i = r + k + 1 ∧ t ≤ j ∧ j < t + 2 * m)) F' := by
  obtain ⟨x', hx', g1⟩ := rows h hB hl k hk g hAB hx hF h₁
  refine ⟨_, (g1.pairs h hB (fun i j h1 => ?_) (r := r + k) (t := t) hx' (.inl rfl) (.inr rfl) m
    fun c h1 h2 => ⟨⟨rfl, h1, by omega, rfl⟩, (h₂ c h1 h2).1, ?_⟩).mono (fun i j => or_assoc) fun _ _ _ h1 => h1⟩
  · rcases h1 with h1 | ⟨h1, h2, h3, h4⟩
    exacts [hAB _ _ h1, (h₁ _ _ h1 h2 h3 h4).1]
  · rintro (h3 | h3)
    exacts [(h₂ c h1 h2).2 h3, by omega]
theorem wide (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (hl : 3 ≤ l) {m : ℕ} (hm : 3 + 2 * m ≤ l)
    (h₀ : ∀ i j, (i < 2 ∧ j < l) ∨ (i = 2 ∧ j < 3 + 2 * m) → B i j) :
    Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 2 ∧ j < 3 + 2 * m))
      (fun i j p => i = 2 ∧ j < 3 + 2 * m ∧ p = 0) := by
  have g := Grown.nine h hB fun i j hi hj => h₀ i j (by omega)
  obtain ⟨q, -, -, g1⟩ := g.widen h hB (fun i j h1 => h₀ i j (by omega)) (c := 2) (q := 3) (.inr rfl)
    (fun i hi => .inl ⟨hi, rfl, rfl⟩) (l - 3) fun i j h1 h2 h3 => ⟨h₀ i j (by omega), by omega⟩
  exact (g1.pairs h hB (fun i j h1 => h₀ i j (by omega)) (r := 1) (t := 3) (x := 2) (.inr rfl) (.inl rfl) (.inr rfl) m
    fun c h1 h2 => ⟨.inr (.inl ⟨rfl, by omega, by omega, rfl⟩), h₀ _ _ (by omega), by omega⟩).mono
    (fun i j => by omega) fun i j p h1 => by
      rcases Nat.lt_or_ge j 3 with h2 | h2
      · exact .inl ⟨.inl ⟨.inr ⟨h1.1, h2, h1.2.2⟩, by omega⟩, by omega⟩
      · exact .inr ⟨h1.1, h2, by omega, .inl (by omega)⟩
theorem two (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (hl : 2 ≤ l) (h₀ : ∀ i j, i < 2 → j < l → B i j) :
    ∃ q, (q = 1 ∨ q = 3) ∧ (q + 2 * l) % 4 = 3 ∧ Grown R S T K s w a b (fun i j => i < 2 ∧ j < l)
      (fun i j p => (i = 1 ∧ j < l ∧ p = 2) ∨ (i < 2 ∧ j + 1 = l ∧ p = q)) := by
  have g := Grown.square h hB fun i j hi hj => h₀ i j hi (by omega)
  obtain ⟨q, h1, h2, g1⟩ := g.widen h hB (fun i j h1 => h₀ i j (by omega) (by omega)) (c := 1) (q := 3) (.inr rfl)
    (fun i hi => ⟨hi, by omega, .inr rfl⟩) (l - 2) fun i j h1 h2 h3 => ⟨h₀ i j h1 (by omega), by omega⟩
  refine ⟨q, h1, by omega, g1.mono (fun i j => by omega) fun i j p h1 => by omega⟩
theorem full (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 2 ≤ μ) (hρ : ρ < l)
    (hB : GridInj K a b fun i j => (i < μ ∧ j < l) ∨ (i = μ ∧ j < ρ)) (hp : ρ % 2 = 0 ∨ (μ = 2 ∧ ρ ≠ 1)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < μ ∧ j < l) ∨ (i = μ ∧ j < ρ)) F := by
  rcases Nat.mod_two_eq_zero_or_one ρ with h1 | h1
  · by_cases h2 : l % 2 = 0 ∨ μ % 2 = 0
    · obtain ⟨q, -, -, g⟩ := two h hB hl fun i j hi hj => .inl (by omega)
      obtain ⟨F, g1⟩ := g.finish h hB (fun i j h1 => .inl (by omega)) (r := 1) (t := 0) (k := μ - 2) (m := ρ / 2) hl
        (by omega) (x := 2) (.inr rfl) (fun j _ h2 => .inl ⟨rfl, by omega, rfl⟩) (by omega)
        (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
      exact ⟨_, g1.mono (fun i j => by omega) fun _ _ _ h => h⟩
    · have g := wide h hB (l := l) (m := (l - 3) / 2) (by omega) (by omega) fun i j h1 => .inl (by omega)
      obtain ⟨F, g1⟩ := g.finish h hB (fun i j h1 => .inl (by omega)) (r := 2) (t := 0) (k := μ - 3) (m := ρ / 2) hl
        (by omega) (x := 0) (.inl rfl) (fun j _ h2 => ⟨rfl, by omega, rfl⟩) (by omega)
        (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
      exact ⟨_, g1.mono (fun i j => by omega) fun _ _ _ h => h⟩
  · have g := wide h hB (l := l) (m := (ρ - 3) / 2) (by omega) (by omega) fun i j h1 => by omega
    exact ⟨_, g.mono (fun i j => by omega) fun _ _ _ h => h⟩
private theorem shifted₁ (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 3 ≤ μ) (hρ : ρ < l) (hp : ρ % 2 = 1)
    (hlo : l % 2 = 1) (hμo : μ % 2 = 1)
    (hB : GridInj K a b fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨
      (i = μ ∧ 1 ≤ j ∧ j < ρ)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨
      (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ)) F := by
  obtain ⟨q, hq, hql, g⟩ := two h hB hl fun i j hi hj => .inl ⟨hi, hj⟩
  obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
  have g1 := g.pairs h hB (fun i j h1 => by omega) (r := 1) (t := 1) (x := 2) (.inr rfl) (.inr rfl) (.inr rfl) (c / 2)
    fun j h1 h2 => ⟨.inl ⟨rfl, by omega, rfl⟩, by omega, by omega⟩
  have g2 := g1.beside h hB (fun i j h1 => by omega) (i := 1) (j := c) (x := 1) (u₀ := 2) (.inl rfl) (.inr rfl)
    (.inl ⟨.inr (by omega), by omega⟩) (.inr (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  obtain ⟨F, g3⟩ := g2.finish h hB (fun i j h1 => by omega) (r := 2) (t := 1) (k := μ - 3) (m := ρ / 2) hl
    (by omega) (x := 0) (.inl rfl) (fun j h1 h2 => by
      rcases Nat.lt_or_ge c j with h3 | h3
      · exact .inr (.inr (by omega))
      · exact .inl ⟨.inr (by omega), by omega, by omega⟩) (by omega)
    (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
  exact ⟨_, g3.mono (fun i j => by omega) fun _ _ _ h => h⟩
private theorem shifted₂ (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 3 ≤ μ) (hρ : ρ < l) (hp : ρ % 2 = 1)
    (hlo : l % 2 = 1) (hμo : μ % 2 = 0)
    (hB : GridInj K a b fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨
      (i = μ ∧ 1 ≤ j ∧ j < ρ)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨
      (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ)) F := by
  obtain ⟨q, hq, hql, g⟩ := two h hB hl fun i j hi hj => .inl ⟨hi, hj⟩
  obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
  have g1 := g.corner h hB (fun i j h1 => by omega) (i := 1) (j := c) (.inl ⟨rfl, by omega, rfl⟩)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have g2 := g1.pairs h hB (fun i j h1 => by omega) (r := 1) (t := 2) (x := 2) (u₀ := 1) (ε := 0) (.inr rfl) (.inl rfl)
    (.inl rfl) (c / 2 - 1) fun j h1 h2 => ⟨.inl ⟨.inl ⟨rfl, by omega, rfl⟩, by omega⟩, by omega, by omega⟩
  have g3 := g2.pairs h hB (fun i j h1 => by omega) (r := 2) (t := 2) (x := 0) (u₀ := 1) (ε := 0) (.inl rfl) (.inl rfl)
    (.inl rfl) (c / 2) fun j h1 h2 => ⟨by
      rcases Nat.lt_or_ge j c with h3 | h3
      · exact .inr (by omega)
      · exact .inl ⟨.inr (by omega), by omega⟩, by omega, by omega⟩
  have g4 := g3.beside' h hB (fun i j h1 => by omega) (i := 2) (j := 1) (x := 3) (u₀ := 0) (.inr rfl) (.inl rfl)
    (.inl ⟨by
      rcases Nat.lt_or_ge 2 c with h3 | h3
      · exact .inr (by omega)
      · exact .inl ⟨.inr (by omega), by omega⟩, by omega⟩)
    (.inr (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  obtain ⟨F, g5⟩ := g4.finish h hB (fun i j h1 => by omega) (r := 3) (t := 1) (k := μ - 4) (m := ρ / 2) hl
    (by omega) (x := 2) (.inr rfl) (fun j h1 h2 => by
      rcases Nat.lt_or_ge 1 j with h3 | h3
      · exact .inl ⟨.inr (by omega), by omega, by omega⟩
      · exact .inr (.inr (by omega))) (by omega)
    (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
  exact ⟨_, g5.mono (fun i j => by omega) fun _ _ _ h => h⟩
private theorem shifted₃ (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 3 ≤ μ) (hρ : ρ < l) (hp : ρ % 2 = 1)
    (hlo : l % 2 = 0)
    (hB : GridInj K a b fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨
      (i = μ ∧ 1 ≤ j ∧ j < ρ)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨
      (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ)) F := by
  obtain ⟨q, hq, hql, g⟩ := two h hB hl fun i j hi hj => .inl ⟨hi, hj⟩
  obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
  have g1 := g.corner h hB (fun i j h1 => by omega) (i := 1) (j := c) (.inl ⟨rfl, by omega, rfl⟩)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have g2 := g1.pairs h hB (fun i j h1 => by omega) (r := 1) (t := 1) (x := 2) (.inr rfl) (.inl rfl)
    (.inr rfl) (c / 2) fun j h1 h2 => ⟨.inl ⟨.inl ⟨rfl, by omega, rfl⟩, by omega⟩, by omega, by omega⟩
  obtain ⟨F, g3⟩ := g2.finish h hB (fun i j h1 => by omega) (r := 2) (t := 1) (k := μ - 3) (m := ρ / 2) hl
    (by omega) (x := 0) (.inl rfl) (fun j h1 h2 => by
      rcases Nat.lt_or_ge j c with h3 | h3
      · exact .inr (by omega)
      · exact .inl ⟨.inr (by omega), by omega⟩) (by omega)
    (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
  exact ⟨_, g3.mono (fun i j => by omega) fun _ _ _ h => h⟩
theorem shifted (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 3 ≤ μ) (hρ : ρ < l) (hp : ρ % 2 = 1)
    (hB : GridInj K a b fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨
      (i = μ ∧ 1 ≤ j ∧ j < ρ)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨
      (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ)) F := by
  rcases Nat.mod_two_eq_zero_or_one l with h1 | h1
  · exact shifted₃ h hl hμ hρ hp h1 hB
  rcases Nat.mod_two_eq_zero_or_one μ with h2 | h2
  · exact shifted₂ h hl hμ hρ hp h1 h2 hB
  · exact shifted₁ h hl hμ hρ hp h1 h2 hB
theorem hasRichCycle {A : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℕ → Prop} {L : AddSubgroup (ZMod n)}
    (g : Grown R S T K s w a b A F) (hL : ∀ x, x ∈ L ↔ ∃ i j, A i j ∧ x - (i • b + j • a) ∈ K) :
    HasRichCycle R S T L s := by
  obtain ⟨E, hE, hr, -⟩ := g
  refine ⟨E, ?_, hr⟩
  convert hE using 1
  ext v
  rcases v with v | v
  · exact hL v
  · exact (hL (v - s)).trans (by simp only [bicirculantCell, Set.mem_ofPred_eq]; rfl)
end Grown
namespace SpokeRing
private theorem nsmul_mem_iff (k : ℕ) : k • a ∈ K ↔ addOrderOf (a : ZMod n ⧸ K) ∣ k :=
  (QuotientAddGroup.addOrderOf_mk_dvd_iff_nsmul_mem K a k).symm
private theorem sub_mem_iff {i j : ℕ} (hij : i ≤ j) : j • a - i • a ∈ K ↔ addOrderOf (a : ZMod n ⧸ K) ∣ j - i := by
  rw [← nsmul_mem_iff, sub_nsmul _ hij, sub_eq_add_neg]
private theorem mem_sup_iff [NeZero n] (x : ZMod n) :
    x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ k < addOrderOf (a : ZMod n ⧸ K), x - k • a ∈ K := by
  have hg : 0 < addOrderOf (a : ZMod n ⧸ K) := addOrderOf_pos _
  obtain ⟨l, -, hcov⟩ := exists_translates K a
  rw [hcov]
  constructor
  · rintro ⟨j, -, hj⟩
    refine ⟨j % addOrderOf (a : ZMod n ⧸ K), Nat.mod_lt _ hg, ?_⟩
    have h1 := (sub_mem_iff (K := K) (a := a) (Nat.mod_le j (addOrderOf (a : ZMod n ⧸ K)))).2 (Nat.dvd_sub_mod j)
    have h2 := K.add_mem hj h1
    rwa [sub_add_sub_cancel] at h2
  · rintro ⟨k, -, hk⟩
    refine (hcov x).1 ?_
    have h1 := AddSubgroup.add_mem_sup hk (AddSubgroup.nsmul_mem_zmultiples a k)
    rwa [sub_add_cancel] at h1
private theorem multiRich [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (hb : b ∈ T) (hbK : b ∉ K)
    (hl : 2 ≤ l) (hab : b - l • a ∈ K) (hg : 2 * l ≤ addOrderOf (a : ZMod n ⧸ K))
    (hne : addOrderOf (a : ZMod n ⧸ K) ≠ 2 * l + 1) : HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  set g := addOrderOf (a : ZMod n ⧸ K) with hgdef
  have hG : Grid R S T K s N w a b := ⟨h, ha, by
    rintro rfl
    have := (nsmul_mem_iff (K := K) (a := (0 : ZMod n)) 1).1 (by simp)
    have := Nat.le_of_dvd one_pos this
    omega, hb, by rintro rfl; exact hbK K.zero_mem⟩
  have hcell : ∀ i j : ℕ, i • b + j • a - (i * l + j) • a ∈ K := fun i j => by
    have h1 := K.nsmul_mem hab i
    rwa [nsmul_sub, smul_smul, ← add_sub_add_right_eq_sub _ _ (j • a), ← add_nsmul] at h1
  have hinj : ∀ {A : ℕ → ℕ → Prop}, (∀ i j, A i j → i * l + j < g) →
      (∀ i j i' j', A i j → A i' j' → i * l + j = i' * l + j' → i = i' ∧ j = j') → GridInj K a b A := by
    intro A h1 h2 i j i' j' h3 h4 h5
    refine h2 i j i' j' h3 h4 ?_
    have h6 : (i * l + j) • a - (i' * l + j') • a ∈ K := by
      have := K.add_mem (K.sub_mem h5 (hcell i j)) (hcell i' j')
      convert this using 1
      abel
    have h7 := h1 _ _ h3
    have h8 := h1 _ _ h4
    rcases Nat.le_total (i * l + j) (i' * l + j') with h9 | h9
    · have h10 := (sub_mem_iff (K := K) (a := a) h9).1 (by rw [← neg_sub]; exact K.neg_mem h6)
      have := Nat.eq_zero_of_dvd_of_lt h10 (by omega)
      omega
    · have h10 := (sub_mem_iff h9).1 h6
      have := Nat.eq_zero_of_dvd_of_lt h10 (by omega)
      omega
  have hcov : ∀ {A : ℕ → ℕ → Prop}, (∀ i j, A i j → i * l + j < g) → (∀ k < g, ∃ i j, A i j ∧ i * l + j = k) →
      ∀ x, x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ i j, A i j ∧ x - (i • b + j • a) ∈ K := by
    intro A h1 h2 x
    rw [mem_sup_iff]
    constructor
    · rintro ⟨k, hk, hx⟩
      obtain ⟨i, j, h3, rfl⟩ := h2 k hk
      refine ⟨i, j, h3, ?_⟩
      have := K.sub_mem hx (hcell i j)
      rwa [sub_sub_sub_cancel_right] at this
    · rintro ⟨i, j, h3, hx⟩
      refine ⟨_, h1 i j h3, ?_⟩
      have := K.add_mem hx (hcell i j)
      rwa [sub_add_sub_cancel] at this
  have hdiv := Nat.div_add_mod' g l
  have hmod := Nat.mod_lt g (show 0 < l by omega)
  have hμ : 2 ≤ g / l := (Nat.le_div_iff_mul_le (by omega)).2 hg
  set μ := g / l with hμdef
  set ρ := g % l with hρdef
  have hrow : ∀ {i i' : ℕ}, i < i' → i * l + l ≤ i' * l := fun {i i'} h1 => by
    have := Nat.mul_le_mul_right l h1
    rwa [Nat.succ_mul] at this
  by_cases hp : ρ % 2 = 0 ∨ (μ = 2 ∧ ρ ≠ 1)
  · have h1 : ∀ i j, (i < μ ∧ j < l) ∨ (i = μ ∧ j < ρ) → i * l + j < g := by
      rintro i j (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · have := hrow h1; omega
      · omega
    obtain ⟨F, g1⟩ := Grown.full hG hl hμ hmod (hinj h1 fun i j i' j' h2 h3 h4 => by
      rcases Nat.lt_trichotomy i i' with h5 | rfl | h5
      · have := hrow h5; omega
      · omega
      · have := hrow h5; omega) hp
    refine g1.hasRichCycle (hcov h1 fun k hk => ⟨k / l, k % l, ?_, Nat.div_add_mod' k l⟩)
    have h2 := Nat.div_add_mod' k l
    have h3 := Nat.mod_lt k (show 0 < l by omega)
    rcases Nat.lt_trichotomy (k / l) μ with h5 | h5 | h5
    · exact .inl ⟨h5, h3⟩
    · rw [h5] at h2 ⊢; omega
    · have := hrow h5; omega
  · have hμ3 : 3 ≤ μ := by
      rcases Nat.lt_or_ge 2 μ with h1 | h1
      · exact h1
      · have h2 : μ = 2 := by omega
        rw [h2] at hdiv
        omega
    have h1 : ∀ i j, (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ) →
        i * l + j < g := by
      rintro i j (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩ | ⟨rfl, h2, h3⟩)
      · have := hrow (show i < μ by omega); omega
      · have := hrow (show 1 < 2 by omega); have := hrow (show 2 < μ by omega); omega
      · have := hrow h2; omega
      · omega
    obtain ⟨F, g1⟩ := Grown.shifted hG hl hμ3 hmod (by omega) (hinj h1 fun i j i' j' h2 h3 h4 => by
      rcases Nat.lt_trichotomy i i' with h5 | rfl | h5
      · have := hrow h5; omega
      · omega
      · have := hrow h5; omega)
    refine g1.hasRichCycle (hcov h1 fun k hk => ?_)
    rcases Nat.lt_trichotomy k l with h2 | h2 | h2
    · exact ⟨0, k, .inl ⟨by omega, h2⟩, by omega⟩
    · exact ⟨1, 0, .inl ⟨by omega, by omega⟩, by omega⟩
    · have h3 := Nat.div_add_mod' (k - 1) l
      have h4 := Nat.mod_lt (k - 1) (show 0 < l by omega)
      refine ⟨(k - 1) / l, (k - 1) % l + 1, ?_, by omega⟩
      have h5 : 1 ≤ (k - 1) / l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      rcases Nat.lt_trichotomy ((k - 1) / l) μ with h6 | h6 | h6
      · omega
      · rw [h6] at h3 ⊢; omega
      · have := hrow h6; omega
private theorem multiRich' [NeZero n] {N' : ℕ} {w' : ℕ → ZMod n ⊕ ZMod n} (h : SpokeRing S K s N w)
    (h' : SpokeRing (-S) K (-s) N' w') (ha : a ∈ R) (ha' : -a ∈ R) (hb : b ∈ T) (hbK : b ∉ K)
    (hl : 2 ≤ l) (hab : b - l • a ∈ K) (hg : 2 * l ≤ addOrderOf (a : ZMod n ⧸ K)) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  by_cases hne : addOrderOf (a : ZMod n ⧸ K) = 2 * l + 1
  swap
  · exact h.multiRich ha hb hbK hl hab hg hne
  rcases Nat.lt_or_ge 2 l with hl3 | hl3
  ·
    have hla : (2 * l + 1) • a ∈ K := by rw [nsmul_mem_iff, hne]
    have h2 : -a - 2 • b ∈ K := by
      have := K.neg_mem (K.add_mem (K.nsmul_mem hab 2) hla)
      convert this using 1
      rw [nsmul_sub, smul_smul, add_nsmul, one_nsmul]
      abel
    have hk : ∀ k : ℕ, k • b ∈ K ↔ k • a ∈ K := fun k => by
      constructor
      · intro h3
        have := K.neg_mem (K.add_mem (K.nsmul_mem h2 k) (K.nsmul_mem h3 2))
        convert this using 1
        rw [nsmul_sub, smul_neg, smul_smul, smul_smul, Nat.mul_comm k 2]
        abel
      · intro h3
        have := K.add_mem (K.nsmul_mem hab k) (K.nsmul_mem h3 l)
        convert this using 1
        rw [nsmul_sub, smul_smul, smul_smul, Nat.mul_comm k l]
        abel
    have hord : addOrderOf (b : ZMod n ⧸ K) = addOrderOf (a : ZMod n ⧸ K) :=
      Nat.dvd_antisymm ((nsmul_mem_iff _).1 ((hk _).2 ((nsmul_mem_iff _).2 dvd_rfl)))
        ((nsmul_mem_iff _).1 ((hk _).1 ((nsmul_mem_iff _).2 dvd_rfl)))
    have hsup : K ⊔ AddSubgroup.zmultiples b = K ⊔ AddSubgroup.zmultiples a := by
      refine le_antisymm (sup_le le_sup_left (AddSubgroup.zmultiples_le_of_mem ?_))
        (sup_le le_sup_left (AddSubgroup.zmultiples_le_of_mem ?_))
      · have := AddSubgroup.add_mem_sup hab (AddSubgroup.nsmul_mem_zmultiples a l)
        rwa [sub_add_cancel] at this
      · have := AddSubgroup.neg_mem _ (AddSubgroup.add_mem_sup h2 (AddSubgroup.nsmul_mem_zmultiples b 2))
        rwa [sub_add_cancel, neg_neg] at this
    have haK : -a ∉ K := fun h3 => by
      have := (nsmul_mem_iff (K := K) (a := a) 1).1 (by simpa using h3)
      have := Nat.le_of_dvd one_pos this
      omega
    have h3 := (h'.multiRich (R := T) (T := R) hb ha' haK le_rfl h2 (by omega) (by omega)).swap
    rwa [neg_neg, neg_neg, hsup] at h3
  · obtain rfl : l = 2 := by omega
    refine h.hasRichCycle_of_five ha hb (by rintro rfl; exact hbK K.zero_mem) hab (fun i j hij hj x h1 h2 => ?_)
      fun x => ?_
    · have h3 := (sub_mem_iff (K := K) (a := a) hij.le).1 (by simpa using K.sub_mem h1 h2)
      rw [hne] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
    · rw [mem_sup_iff, hne]
      exact ⟨fun ⟨k, hk, h1⟩ => ⟨k, by omega, h1⟩, fun ⟨k, hk, h1⟩ => ⟨k, by omega, h1⟩⟩
theorem hasRichCycle_of_grid [NeZero n] {N' : ℕ} {w' : ℕ → ZMod n ⊕ ZMod n} (h : SpokeRing S K s N w)
    (h' : SpokeRing (-S) K (-s) N' w') (ha : a ∈ R) (ha' : -a ∈ R) (hb : b ∈ T) (hb' : -b ∈ T) (haK : a ∉ K)
    (hbK : b ∉ K) (hsub : b - a ∉ K) (hadd : b + a ∉ K) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b) s := by
  by_cases hmem : b ∈ K ⊔ AddSubgroup.zmultiples a
  · rw [sup_eq_left.2 (AddSubgroup.zmultiples_le_of_mem hmem)]
    obtain ⟨k, hk, hbk⟩ := (mem_sup_iff b).1 hmem
    have hga : addOrderOf (a : ZMod n ⧸ K) • a ∈ K := (nsmul_mem_iff _).2 dvd_rfl
    set g := addOrderOf (a : ZMod n ⧸ K) with hgdef
    have k0 : k ≠ 0 := by rintro rfl; exact hbK (by simpa using hbk)
    have k1 : k ≠ 1 := by rintro rfl; exact hsub (by simpa using hbk)
    have hneg : -b - (g - k) • a ∈ K := by
      have := K.neg_mem (K.add_mem hbk hga)
      convert this using 1
      rw [sub_nsmul _ hk.le]
      abel
    have k2 : g - k ≠ 1 := fun h1 => hadd (by
      rw [h1, one_nsmul] at hneg
      have := K.neg_mem hneg
      rwa [neg_sub, sub_neg_eq_add, add_comm] at this)
    rcases Nat.le_total (2 * k) g with h1 | h1
    · exact h.multiRich' h' ha ha' hb hbK (by omega) hbk h1
    · exact h.multiRich' h' ha ha' hb' (fun h2 => hbK (by simpa using h2)) (l := g - k) (by omega) hneg
        (by omega)
  · obtain ⟨l, hdis, hcov⟩ := exists_translates K a
    obtain ⟨m, hdis', hcov'⟩ := exists_translates (K ⊔ AddSubgroup.zmultiples a) b
    have hl : 1 ≤ l := by
      refine Nat.pos_of_ne_zero fun hl => haK ?_
      obtain ⟨j, hj, h1⟩ := (hcov a).1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a))
      obtain rfl : j = 0 := by omega
      simpa using h1
    have hm : 1 ≤ m := by
      refine Nat.pos_of_ne_zero fun hm => hmem ?_
      obtain ⟨j, hj, h1⟩ := (hcov' b).1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples b))
      obtain rfl : j = 0 := by omega
      simpa using h1
    have hG : Grid R S T K s N w a b :=
      ⟨h, ha, by rintro rfl; exact haK K.zero_mem, hb, by rintro rfl; exact hbK K.zero_mem⟩
    have hle : K ≤ K ⊔ AddSubgroup.zmultiples a := le_sup_left
    have hja : ∀ j : ℕ, j • a ∈ K ⊔ AddSubgroup.zmultiples a := fun j =>
      AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem_zmultiples a j)
    have hne : ∀ i j i' j' : ℕ, i < i' → i' ≤ m → i • b + j • a - (i' • b + j' • a) ∉ K := by
      intro i j i' j' h1 h2 h3
      refine hdis' i i' h1 h2 (i • b + j • a) (by simpa using hja j) ?_
      have := AddSubgroup.add_mem _ (hle h3) (hja j')
      convert this using 1
      abel
    obtain ⟨F, g⟩ := Grown.full (l := l + 1) (μ := m + 1) (ρ := 0) hG (by omega) (by omega) (by omega) (by
      intro i j i' j' h1 h2 h3
      rcases Nat.lt_trichotomy i i' with h4 | rfl | h4
      · exact absurd h3 (hne _ _ _ _ h4 (by omega))
      · refine ⟨rfl, ?_⟩
        rw [add_sub_add_left_eq_sub] at h3
        rcases Nat.lt_trichotomy j j' with h5 | h5 | h5
        · exact absurd h3 (hdis j j' h5 (by omega) (j • a) (by simp))
        · exact h5
        · exact absurd (by simpa using K.neg_mem h3) (hdis j' j h5 (by omega) (j' • a) (by simp))
      · exact absurd (by simpa using K.neg_mem h3) (hne _ j' _ j h4 (by omega))) (.inl rfl)
    refine g.hasRichCycle fun x => ?_
    rw [hcov']
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨j, hj, hx⟩ := (hcov _).1 hx
      exact ⟨i, j, by omega, by rwa [← sub_sub]⟩
    · rintro ⟨i, j, hij, hx⟩
      exact ⟨i, by omega, (hcov _).2 ⟨j, by omega, by rwa [sub_sub]⟩⟩
end SpokeRing
end SimpleGraph
end
section
namespace SimpleGraph
open scoped Pointwise
variable {n : ℕ} {R S T : Set (ZMod n)} {s : ZMod n}
private theorem diffSpan_neg (S : Set (ZMod n)) : HaarPath.diffSpan (-S) = HaarPath.diffSpan S := by
  have key : ∀ S : Set (ZMod n), HaarPath.diffSpan (-S) ≤ HaarPath.diffSpan S := fun S => by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have := HaarPath.sub_mem_diffSpan (S := S) (Set.mem_neg.1 hy) (Set.mem_neg.1 hx)
    rwa [neg_sub_neg] at this
  refine le_antisymm (key S) ?_
  have := key (-S)
  rwa [neg_neg] at this
theorem diffSpan_sup_eq_top (hs : s ∈ S) (hconn : (bicirculant R S T).Connected) :
    HaarPath.diffSpan S ⊔ AddSubgroup.closure (R ∪ T) = ⊤ := by
  set L := HaarPath.diffSpan S ⊔ AddSubgroup.closure (R ∪ T) with hL
  have hR : ∀ x ∈ R ∪ T, x ∈ L := fun x hx => AddSubgroup.mem_sup_right (AddSubgroup.subset_closure hx)
  have hS : ∀ x ∈ S, x - s ∈ L := fun x hx => AddSubgroup.mem_sup_left (HaarPath.sub_mem_diffSpan hx hs)
  let f : ZMod n ⊕ ZMod n → ZMod n := Sum.elim id fun y => y - s
  have hadj : ∀ u v, (bicirculant R S T).Adj u v → f v - f u ∈ L := by
    rintro (x | x) (y | y) h
    · rcases h.2 with h | h
      · exact hR _ (.inl h)
      · rw [← neg_sub]; exact L.neg_mem (hR _ (.inl h))
    · have := hS _ (show y - x ∈ S from h)
      rwa [sub_right_comm] at this
    · have := L.neg_mem (hS _ (show x - y ∈ S from h))
      rwa [sub_right_comm, neg_sub] at this
    · rw [show f (.inr y) - f (.inr x) = y - x from sub_sub_sub_cancel_right _ _ _]
      rcases h.2 with h | h
      · exact hR _ (.inr h)
      · rw [← neg_sub]; exact L.neg_mem (hR _ (.inr h))
  refine top_unique fun x _ => ?_
  have := (hconn.preconnected (.inl x) (.inl 0)).apply_eq_apply (f := fun u => (f u : ZMod n ⧸ L))
    fun u v h => QuotientAddGroup.eq_iff_sub_mem.2 (hadj _ _ h.symm)
  simpa [f] using QuotientAddGroup.eq_iff_sub_mem.1 this
theorem eq_of_eq_neg [NeZero n] {x y : ZMod n} (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x = -x) (hy' : y = -y) :
    x = y := by
  have h1 := ((ZMod.neg_eq_self_iff x).1 hx'.symm).resolve_left hx
  have h2 := ((ZMod.neg_eq_self_iff y).1 hy'.symm).resolve_left hy
  exact ZMod.val_injective n (by omega)
private theorem halfOnly [NeZero n] {K : AddSubgroup (ZMod n)} {N : ℕ} {w : ℕ → ZMod n ⊕ ZMod n}
    (h : SpokeRing S K s N w) {c : ZMod n} (hR : c ∈ R) (hT : c ∈ T) (hc : c = -c) (hcK : c ∉ K)
    (hall : ∀ x ∈ R ∪ T, x = c) (hgen : K ⊔ AddSubgroup.closure (R ∪ T) = ⊤) : (bicirculant R S T).IsHamiltonian := by
  have h4 := h.four_le
  obtain ⟨E, p, hp, hX, -⟩ := h.arc R T 0 (Nat.zero_le (N - 1)) (by omega)
  have hsupp : ∀ v, v ∈ p.support ↔ v ∈ bicirculantCell K s 0 := fun v => by
    rw [hX, h.mem_cell_iff]
    constructor
    · rintro ⟨i, -, -, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      have := Nat.mod_lt i (show 0 < N by omega)
      exact ⟨i % N, Nat.zero_le _, by omega, hi ▸ (h.ringAt_eq_iff).2 (Nat.mod_mod _ _)⟩
  refine isHamiltonian_bicirculant_of_half (s := s) hR hT K hcK (fun x => ?_) p hp (fun x => ?_) fun y => ?_
  · have hcl : AddSubgroup.closure (R ∪ T) ≤ AddSubgroup.zmultiples c := (AddSubgroup.closure_le _).2 fun x hx => by
      rw [hall x hx]; exact AddSubgroup.mem_zmultiples c
    have hx : x ∈ K ⊔ AddSubgroup.zmultiples c := (sup_le_sup_left hcl K) (hgen ▸ AddSubgroup.mem_top x)
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    have h2 : c + c = 0 := by nth_rewrite 2 [hc]; exact add_neg_cancel c
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left
      rwa [mul_comm, mul_smul, two_smul, h2, smul_zero, add_zero]
    · right
      rwa [add_smul, mul_comm, mul_smul, two_smul, h2, smul_zero, zero_add, one_smul, add_sub_cancel_right]
  · rw [hsupp]
    change x - 0 ∈ K ↔ _
    rw [sub_zero]
  · rw [hsupp]
    change y - s - 0 ∈ K ↔ _
    rw [sub_zero]
theorem isHamiltonian_bicirculant_of_nontrivial [NeZero n] (hR : ∀ x ∈ R, -x ∈ R) (hT : ∀ x ∈ T, -x ∈ T) (hR0 : 0 ∉ R)
    (hT0 : 0 ∉ T) (hcard : R.ncard = T.ncard) (hS : S.Nontrivial) (hconn : (bicirculant R S T).Connected) :
    (bicirculant R S T).IsHamiltonian := by
  obtain ⟨s, hs, t, ht, hst⟩ := hS
  have hgen := diffSpan_sup_eq_top hs hconn
  obtain ⟨N, w, h⟩ := exists_spokeRing hs ht hst
  obtain ⟨N', w', h'⟩ := exists_spokeRing (S := -S) (Set.neg_mem_neg.2 hs) (Set.neg_mem_neg.2 ht) (neg_injective.ne hst)
  rw [diffSpan_neg] at h'
  set K := HaarPath.diffSpan S with hK
  have hup : ∀ {L : AddSubgroup (ZMod n)}, K ≤ L → HasRichCycle R S T L s → (bicirculant R S T).IsHamiltonian :=
    fun h1 h2 => h2.isHamiltonian (top_unique (hgen ▸ sup_le_sup_right h1 _))
  have hswap : ∀ {L : AddSubgroup (ZMod n)}, HasRichCycle T (-S) R L (-s) → HasRichCycle R S T L s := fun h1 => by
    have := h1.swap
    rwa [neg_neg, neg_neg] at this
  by_cases hall : ∀ x ∈ R ∪ T, x ∈ K
  ·
    have htop : K = ⊤ := by
      rwa [sup_eq_left.2 ((AddSubgroup.closure_le _).2 hall)] at hgen
    have hn : 2 ≤ n := by
      have := NeZero.ne n
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · exact h1
      · obtain rfl : n = 1 := by omega
        exact absurd (Subsingleton.elim s t) hst
    exact isHamiltonian_bicirculant_of_connected hn R T (connected_cyclicHaar_of_closure hs htop)
  push Not at hall
  obtain ⟨c, hc, hcK⟩ := hall
  by_cases hinv : ∀ x ∈ R ∪ T, x = -x
  ·
    have h0 : ∀ x ∈ R ∪ T, x ≠ 0 := by
      rintro x (hx | hx) rfl
      exacts [hR0 hx, hT0 hx]
    have heq : ∀ x ∈ R ∪ T, x = c := fun x hx => eq_of_eq_neg (h0 x hx) (h0 c hc) (hinv x hx) (hinv c hc)
    have hboth : c ∈ R ∧ c ∈ T := by
      rcases hc with hc | hc
      · obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := T) (by
          rw [← hcard]; exact Set.ncard_ne_zero_of_mem hc (Set.toFinite R))
        exact ⟨hc, heq x (.inr hx) ▸ hx⟩
      · obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := R) (by
          rw [hcard]; exact Set.ncard_ne_zero_of_mem hc (Set.toFinite T))
        exact ⟨heq x (.inl hx) ▸ hx, hc⟩
    exact halfOnly h hboth.1 hboth.2 (hinv c hc) hcK heq hgen
  ·
    have key : ∀ {P Q : Set (ZMod n)}, (∀ x ∈ P, -x ∈ P) → 0 ∉ Q → P.ncard = Q.ncard → (∃ x ∈ P, x ≠ -x) →
        ∃ x ∈ Q, x ≠ -x := by
      rintro P Q hP hQ0 hPQ ⟨x, hx, hx'⟩
      have h1 : 1 < Q.ncard := by
        rw [← hPQ, Set.one_lt_ncard_iff (Set.toFinite P)]
        exact ⟨x, -x, hx, hP x hx, hx'⟩
      obtain ⟨y, z, hy, hz, hyz⟩ := (Set.one_lt_ncard_iff (Set.toFinite Q)).1 h1
      by_contra! h2
      exact hyz (eq_of_eq_neg (fun h3 => hQ0 (h3 ▸ hy)) (fun h3 => hQ0 (h3 ▸ hz)) (h2 y hy) (h2 z hz))
    push Not at hinv
    obtain ⟨d, hd, hd'⟩ := hinv
    obtain ⟨⟨a, ha, ha2⟩, b, hb, hb2⟩ : (∃ x ∈ R, x ≠ -x) ∧ ∃ x ∈ T, x ≠ -x := by
      rcases hd with hd | hd
      · exact ⟨⟨d, hd, hd'⟩, key hR hT0 hcard ⟨d, hd, hd'⟩⟩
      · exact ⟨key hT hR0 hcard.symm ⟨d, hd, hd'⟩, d, hd, hd'⟩
    by_cases haK : a ∈ K
    · by_cases hbK : b ∈ K
      · rcases hc with hc | hc
        · exact hup le_sup_left (h.hasRichCycle_of_chord hc hcK hb hbK hb2)
        · exact hup le_sup_left (hswap (h'.hasRichCycle_of_chord hc hcK ha haK ha2))
      · exact hup le_sup_left (hswap (h'.hasRichCycle_of_chord hb hbK ha haK ha2))
    · by_cases hbK : b ∈ K
      · exact hup le_sup_left (h.hasRichCycle_of_chord ha haK hb hbK hb2)
      by_cases h1 : b - a ∈ K
      · exact hup le_sup_left (h.hasRichCycle_of_next ha haK ha2 hb (hT b hb) h1)
      by_cases h2 : b + a ∈ K
      · refine hup le_sup_left (h.hasRichCycle_of_next ha haK ha2 (hT b hb) (by rwa [neg_neg]) ?_)
        rw [← neg_add']; exact K.neg_mem h2
      · exact hup (le_sup_left.trans le_sup_left)
          (h.hasRichCycle_of_grid h' ha (hR a ha) hb (hT b hb) haK hbK h1 h2)
end SimpleGraph
end
section
namespace SimpleGraph
def IsExceptional (N : ℕ) {A : Type*} [AddCommGroup A] (a b : A) : Prop :=
  N % 6 = 5 ∧ ((b = 2 • a ∨ b = -(2 • a)) ∨ a = 2 • b ∨ a = -(2 • b))
def IGraphTheorem : Prop :=
  ∀ (n : ℕ) [NeZero n] (a b : ZMod n), a ≠ -a → b ≠ -b → AddSubgroup.closure {a, b} = ⊤ → ¬ IsExceptional n a b →
    (bicirculant {a} {0} {b}).IsHamiltonian
variable {n N : ℕ} {R S T : Set (ZMod n)} {s a b : ZMod n}
theorem hasRichCycle_of_hom [NeZero N] (φ : ZMod N →+ ZMod n) (hφ : Function.Injective φ) {R' T' : Set (ZMod N)}
    (hR : ∀ x ∈ R', φ x ∈ R) (hT : ∀ x ∈ T', φ x ∈ T) (hs : s ∈ S) (hN : 3 ≤ N)
    (hH : (bicirculant R' {0} T').IsHamiltonian) : HasRichCycle R S T φ.range s := by
  obtain ⟨v, p, hp⟩ := hH (by rw [Fintype.card_sum, ZMod.card]; omega)
  let E : Set (Sym2 (ZMod N ⊕ ZMod N)) := {e | e ∈ p.edges}
  have hE : CycleOn (bicirculant R' {0} T') Set.univ E :=
    ⟨v, p, hp.isCycle, fun w => ⟨fun _ => trivial, fun _ => hp.mem_support w⟩, fun _ => Iff.rfl⟩
  have two : ∀ x, ∃ y z, y ≠ z ∧ s(x, y) ∈ E ∧ s(x, z) ∈ E := fun x => by
    obtain ⟨y, z, hyz, h⟩ := Set.ncard_eq_two.1 (hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support x))
    have key : ∀ u ∈ p.toSubgraph.neighborSet x, s(x, u) ∈ E := fun u hu => by
      rwa [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph] at hu
    exact ⟨y, z, hyz, key y (by rw [h]; simp), key z (by rw [h]; simp)⟩
  have hadj : ∀ {x y}, s(x, y) ∈ E → (bicirculant R' {0} T').Adj x y := fun h => p.adj_of_mem_edges h
  have hl : ∀ x, ∃ y, s(.inl x, .inl y) ∈ E := fun x => by
    obtain ⟨y | y, z | z, hyz, h1, h2⟩ := two (.inl x)
    · exact ⟨y, h1⟩
    · exact ⟨y, h1⟩
    · exact ⟨z, h2⟩
    · have h3 : y - x = 0 := hadj h1
      have h4 : z - x = 0 := hadj h2
      exact absurd (congrArg _ ((sub_eq_zero.1 h3).trans (sub_eq_zero.1 h4).symm)) hyz
  have hr : ∀ x, ∃ y, s(.inr x, .inr y) ∈ E := fun x => by
    obtain ⟨y | y, z | z, hyz, h1, h2⟩ := two (.inr x)
    · have h3 : x - y = 0 := hadj h1
      have h4 : x - z = 0 := hadj h2
      exact absurd (congrArg _ ((sub_eq_zero.1 h3).symm.trans (sub_eq_zero.1 h4))) hyz
    · exact ⟨z, h2⟩
    · exact ⟨y, h1⟩
    · exact ⟨y, h1⟩
  let f : bicirculant R' {0} T' →g bicirculant R S T :=
    { toFun := Sum.map φ fun y => φ y + s
      map_rel' := by
        rintro (x | x) (y | y) h
        · exact ⟨fun e => h.1 (hφ e), h.2.imp (fun h => by rw [← map_sub]; exact hR _ h)
            fun h => by rw [← map_sub]; exact hR _ h⟩
        · have h1 : y = x := sub_eq_zero.1 h
          change φ y + s - φ x ∈ S
          rwa [h1, add_sub_cancel_left]
        · have h1 : x = y := sub_eq_zero.1 h
          change φ x + s - φ y ∈ S
          rwa [h1, add_sub_cancel_left]
        · refine ⟨fun e => h.1 (hφ (add_right_cancel e)), h.2.imp (fun h => ?_) fun h => ?_⟩
          · rw [add_sub_add_right_eq_sub, ← map_sub]; exact hT _ h
          · rw [add_sub_add_right_eq_sub, ← map_sub]; exact hT _ h }
  have hf : Function.Injective f := by
    rintro (x | x) (y | y) h
    · exact congrArg _ (hφ (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg _ (hφ (add_right_cancel (Sum.inr_injective h)))
  have hX : f '' Set.univ = bicirculantPart φ.range s := by
    ext v
    constructor
    · rintro ⟨x | x, -, rfl⟩
      · exact ⟨x, rfl⟩
      · exact ⟨x, (add_sub_cancel_right _ _).symm⟩
    · rcases v with v | v
      · rintro ⟨x, hx⟩; exact ⟨.inl x, trivial, congrArg _ hx⟩
      · rintro ⟨x, hx⟩; exact ⟨.inr x, trivial, congrArg Sum.inr (eq_sub_iff_add_eq.1 hx)⟩
  have hfE : ∀ {x y}, s(x, y) ∈ E → s(f x, f y) ∈ Sym2.map f '' E := fun h => ⟨_, h, rfl⟩
  have hE' := hE.map f hf
  rw [hX] at hE'
  obtain ⟨y, hy⟩ := hl 0
  have hN3 : 3 ≤ ENat.card (ZMod N) := by rw [ENat.card_eq_coe_natCard, Nat.card_zmod]; exact_mod_cast hN
  obtain ⟨z, hz, hzy⟩ := ENat.exists_ne_ne_of_three_le hN3 0 y
  obtain ⟨t, ht⟩ := hl z
  obtain ⟨y', hy'⟩ := hr 0
  obtain ⟨z', hz', hzy'⟩ := ENat.exists_ne_ne_of_three_le hN3 0 y'
  obtain ⟨t', ht'⟩ := hr z'
  refine ⟨_, hE', ⟨_, _, _, _, hfE hy, hfE ht, fun h => ?_⟩, _, _, _, _, hfE hy', hfE ht', fun h => ?_⟩
  · have h1 : (Sum.inl z : ZMod N ⊕ ZMod N) ∈ s(.inl 0, .inl y) := by
      rw [Sym2.map.injective hf (a₁ := s(.inl 0, .inl y)) (a₂ := s(.inl z, .inl t)) h]; simp
    rcases Sym2.mem_iff.1 h1 with h1 | h1
    exacts [hz (Sum.inl_injective h1), hzy (Sum.inl_injective h1)]
  · have h1 : (Sum.inr z' : ZMod N ⊕ ZMod N) ∈ s(.inr 0, .inr y') := by
      rw [Sym2.map.injective hf (a₁ := s(.inr 0, .inr y')) (a₂ := s(.inr z', .inr t')) h]; simp
    rcases Sym2.mem_iff.1 h1 with h1 | h1
    exacts [hz' (Sum.inr_injective h1), hzy' (Sum.inr_injective h1)]
private theorem three_le [NeZero N] {x : ZMod N} (hx : x ≠ -x) : 3 ≤ N := by
  have h0 := NeZero.ne N
  by_contra! h
  obtain rfl | rfl : N = 1 ∨ N = 2 := by omega
  · exact hx (Subsingleton.elim _ _)
  · refine hx ((ZMod.neg_eq_self_iff x).2 ?_).symm
    have h1 := ZMod.val_lt x
    rcases Nat.eq_zero_or_pos x.val with h2 | h2
    · exact .inl ((ZMod.val_eq_zero x).1 h2)
    · exact .inr (by omega)
theorem hasRichCycle_of_igraph [NeZero n] (hI : IGraphTheorem) (hs : s ∈ S) (ha : a ∈ R) (hb : b ∈ T) (ha2 : a ≠ -a)
    (hb2 : b ≠ -b) (hex : ¬ IsExceptional (Nat.card (AddSubgroup.closure {a, b})) a b) :
    HasRichCycle R S T (AddSubgroup.closure {a, b}) s := by
  set K := AddSubgroup.closure {a, b} with hK
  have haK : a ∈ K := AddSubgroup.subset_closure (by simp)
  have hbK : b ∈ K := AddSubgroup.subset_closure (by simp)
  let e : ZMod (Nat.card K) ≃+ K := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic K)
  have : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  let φ : ZMod (Nat.card K) →+ ZMod n := K.subtype.comp e.toAddMonoidHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  have hrange : φ.range = K := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact (e y).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [φ]⟩
  obtain ⟨a', ea⟩ : a ∈ φ.range := by rw [hrange]; exact haK
  obtain ⟨b', eb⟩ : b ∈ φ.range := by rw [hrange]; exact hbK
  have ha' : a' ≠ -a' := fun h => ha2 (by rw [← ea, ← map_neg, ← h])
  have hb' : b' ≠ -b' := fun h => hb2 (by rw [← eb, ← map_neg, ← h])
  have hgen : AddSubgroup.closure {a', b'} = ⊤ := by
    refine AddSubgroup.map_injective hφ ?_
    rw [AddMonoidHom.map_closure, Set.image_pair, ← AddMonoidHom.range_eq_map, hrange, ea, eb]
  have h := hI _ a' b' ha' hb' hgen fun h => hex ⟨h.1, by
    rw [← ea, ← eb]
    simpa only [← map_nsmul, ← map_neg, hφ.eq_iff] using h.2⟩
  have := hasRichCycle_of_hom (R := R) (S := S) (T := T) (s := s) φ hφ (by simpa [ea] using ha) (by simpa [eb] using hb)
    hs (three_le ha') h
  rwa [hrange] at this
theorem exists_pathOn_of_order [NeZero n] (hs : s ∈ S) (ha : a ∈ R) (hb : b ∈ T) (h2 : 2 ≤ addOrderOf a)
    (hord : addOrderOf b = addOrderOf a) (hgen : AddSubgroup.zmultiples b = AddSubgroup.zmultiples a) :
    ∃ E x y, PathOn (bicirculant R S T) (bicirculantPart (AddSubgroup.zmultiples a) s) E x y := by
  set N := addOrderOf a with hN
  have ha0 : a ≠ 0 := by rintro rfl; simp at hN; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hord; omega
  have hmem : ∀ {c : ZMod n}, addOrderOf c = N → ∀ x, x ∈ AddSubgroup.zmultiples c ↔ ∃ i < N, i • c = x := by
    intro c hc x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := mem_multiples_iff_mem_zmultiples.2 hx
      exact ⟨k % N, Nat.mod_lt _ (by omega), by rw [← hc]; exact mod_addOrderOf_nsmul c k⟩
    · rintro ⟨i, -, rfl⟩; exact AddSubgroup.nsmul_mem_zmultiples c i
  have hinj : ∀ {c : ZMod n}, addOrderOf c = N → ∀ {i j}, i < N → j < N → i • c = j • c → i = j := by
    intro c hc i j hi hj h
    exact nsmul_injOn_Iio_addOrderOf (by rw [hc]; exact hi) (by rw [hc]; exact hj) h
  have step : ∀ {c x : ZMod n} {P : Set (ZMod n)}, c ≠ 0 → c ∈ P → x ≠ x + c ∧ (x + c - x ∈ P ∨ x - (x + c) ∈ P) :=
    fun h1 h2 => ⟨fun h => h1 (by simpa using h.symm), .inl (by simpa using h2)⟩
  let w₁ : ℕ → ZMod n ⊕ ZMod n := fun i => .inl (i • a)
  let w₂ : ℕ → ZMod n ⊕ ZMod n := fun i => .inr ((N - 1) • a + s + i • b)
  obtain ⟨E₁, h₁⟩ := PathOn.ofSeq (G := bicirculant R S T) (w := w₁) (Nat.zero_le (N - 1))
    (fun i _ _ => by simp only [w₁, succ_nsmul]; exact step ha0 ha)
    fun i j _ h3 h4 h => by have := hinj rfl (by omega) (by omega) (Sum.inl_injective h); omega
  obtain ⟨E₂, h₂⟩ := PathOn.ofSeq (G := bicirculant R S T) (w := w₂) (Nat.zero_le (N - 1))
    (fun i _ _ => by simp only [w₂, succ_nsmul, ← add_assoc]; exact step hb0 hb)
    fun i j _ h3 h4 h => by
      have := hinj hord (by omega) (by omega) (add_left_cancel (Sum.inr_injective h)); omega
  have h := h₁.join h₂ (Set.disjoint_left.2 fun v ⟨i, _, _, hi⟩ ⟨j, _, _, hj⟩ => Sum.inl_ne_inr (hi.trans hj.symm))
    (show (N - 1) • a + s + 0 • b - (N - 1) • a ∈ S by simpa using hs)
  refine ⟨_, _, _, h.congr fun v => ?_⟩
  rcases v with v | v
  · change v ∈ AddSubgroup.zmultiples a ↔ _
    rw [hmem rfl]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact .inl ⟨i, Nat.zero_le _, by omega, rfl⟩
    · rintro (⟨i, -, hi, h3⟩ | ⟨i, -, -, h3⟩)
      · exact ⟨i, by omega, Sum.inl_injective h3⟩
      · exact absurd h3 Sum.inr_ne_inl
  · change v - s ∈ AddSubgroup.zmultiples a ↔ _
    have h3 : v - s ∈ AddSubgroup.zmultiples a ↔ v - s - (N - 1) • a ∈ AddSubgroup.zmultiples b := by
      rw [hgen]
      have h4 := AddSubgroup.nsmul_mem_zmultiples a (N - 1)
      exact ⟨fun h => AddSubgroup.sub_mem _ h h4, fun h => by simpa using AddSubgroup.add_mem _ h h4⟩
    rw [h3, hmem hord]
    constructor
    · rintro ⟨i, hi, h4⟩
      exact .inr ⟨i, Nat.zero_le _, by omega, congrArg Sum.inr (by rw [h4]; abel)⟩
    · rintro (⟨i, -, -, h4⟩ | ⟨i, -, hi, h4⟩)
      · exact absurd h4 Sum.inl_ne_inr
      · exact ⟨i, by omega, by rw [← Sum.inr_injective h4]; abel⟩
private def seventeen : List (ZMod 17 ⊕ ZMod 17) :=
  [.inl 8, .inr 8, .inr 0, .inr 15, .inr 13, .inl 13, .inl 0, .inl 16, .inl 15, .inl 2, .inl 3, .inr 3,
    .inr 12, .inl 12, .inl 11, .inr 11, .inr 9, .inl 9, .inl 10, .inl 14, .inl 1, .inr 1, .inr 10, .inr 2,
    .inr 4, .inr 6, .inl 6, .inl 7, .inr 7, .inr 16, .inr 14, .inr 5, .inl 5, .inl 4]
private def seventeenStep : ZMod 17 ⊕ ZMod 17 → ZMod 17 ⊕ ZMod 17 → Bool
  | .inl x, .inl y => y - x = 1 ∨ y - x = 4 ∨ x - y = 1 ∨ x - y = 4
  | .inr x, .inr y => y - x = 2 ∨ y - x = 8 ∨ x - y = 2 ∨ x - y = 8
  | .inl x, .inr y => x = y
  | .inr x, .inl y => x = y
private theorem step17Adj {u v : ZMod 17 ⊕ ZMod 17} (h : seventeenStep u v) :
    (bicirculant {1, 4} {0} {2, 8}).Adj u v := by
  rcases u with u | u <;> rcases v with v | v <;> simp only [seventeenStep, decide_eq_true_eq] at h
  · refine ⟨?_, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    rintro rfl; rw [sub_self] at h; revert h; decide
  · exact sub_eq_zero.2 h.symm
  · exact sub_eq_zero.2 h
  · refine ⟨?_, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    rintro rfl; rw [sub_self] at h; revert h; decide
theorem isHamiltonian_seventeen : (bicirculant ({1, 4} : Set (ZMod 17)) {0} {2, 8}).IsHamiltonian := by
  let w : ℕ → ZMod 17 ⊕ ZMod 17 := fun i => seventeen.getD i (.inl 0)
  have h1 : ∀ i < 33, seventeenStep (w i) (w (i + 1)) := by decide +kernel
  have h2 : ∀ j < 34, ∀ i < j, w i ≠ w j := by decide +kernel
  have h3 : ∀ v, ∃ i < 34, w i = v := by decide +kernel
  have h4 : seventeenStep (w 33) (w 0) := by decide +kernel
  have h5 : ∀ i < 33, i ≠ 0 → w i ≠ w 0 := fun i hi h0 h => h2 i (by omega) 0 (by omega) h.symm
  obtain ⟨E, p, hp, hX, hE⟩ := PathOn.ofSeq (G := bicirculant ({1, 4} : Set (ZMod 17)) {0} {2, 8}) (w := w)
    (Nat.zero_le 33) (fun i _ hi => step17Adj (h1 i hi)) fun i j _ hij hj => h2 j (by omega) i hij
  have hlen : p.length = 33 := by
    have h6 := hp.isHamiltonian_of_mem fun v => (hX v).2 (by
      obtain ⟨i, hi, h7⟩ := h3 v; exact ⟨i, Nat.zero_le _, by omega, h7⟩)
    have := h6.length_eq
    rw [this, Fintype.card_sum, ZMod.card]
  have h : PathOn (bicirculant ({1, 4} : Set (ZMod 17)) {0} {2, 8}) Set.univ E (w 0) (w 33) :=
    ⟨p, hp, fun v => ⟨fun _ => trivial, fun _ => (hX v).2 (by
      obtain ⟨i, hi, h7⟩ := h3 v; exact ⟨i, Nat.zero_le _, by omega, h7⟩)⟩, hE⟩
  refine (h.close (step17Adj h4) fun h6 => ?_).isHamiltonian
  have h7 : s(w 0, w 33) ∈ p.edges := by rw [Sym2.eq_swap]; exact (hE _).2 h6
  have := hp.length_eq_one_of_mem_edges h7
  omega
theorem hasRichCycle_seventeen [NeZero n] (hs : s ∈ S) (h17 : addOrderOf a = 17) (h1 : a ∈ R) (h4 : 4 • a ∈ R)
    (h2 : 2 • a ∈ T) (h8 : 8 • a ∈ T) : ∃ K, HasRichCycle R S T K s := by
  have h0 : (17 : ℤ) • a = 0 := by
    have := addOrderOf_nsmul_eq_zero a
    rw [h17] at this
    exact_mod_cast this
  let φ : ZMod 17 →+ ZMod n := ZMod.lift 17 ⟨zmultiplesHom (ZMod n) a, h0⟩
  have hφ : ∀ k : ℕ, φ (k : ZMod 17) = k • a := fun k => by
    have : φ ((k : ℤ) : ZMod 17) = (k : ℤ) • a := ZMod.lift_coe 17 _ (k : ℤ)
    simpa using this
  have hinj : Function.Injective φ := (ZMod.lift_injective _).2 fun m hm => by
    have h5 : m • a = 0 := hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← h17]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h5
  refine ⟨_, hasRichCycle_of_hom φ hinj (R' := {1, 4}) (T' := {2, 8}) ?_ ?_ hs (by omega) isHamiltonian_seventeen⟩
  · rintro x (rfl | rfl)
    · have := hφ 1; rw [one_smul] at this; rw [show (1 : ZMod 17) = (1 : ℕ) by simp, this]; exact h1
    · rw [show (4 : ZMod 17) = (4 : ℕ) by simp, hφ]; exact h4
  · rintro x (rfl | rfl)
    · rw [show (2 : ZMod 17) = (2 : ℕ) by simp, hφ]; exact h2
    · rw [show (8 : ZMod 17) = (8 : ℕ) by simp, hφ]; exact h8
end SimpleGraph
end
section
namespace SimpleGraph
variable {n : ℕ} {R S T : Set (ZMod n)} {s a b c d : ZMod n}
private theorem order_of_double [NeZero n] {N : ℕ} (hN : N % 6 = 5) (h : b = 2 • a ∨ b = -(2 • a))
    (hcard : Nat.card (AddSubgroup.closure {a, b}) = N) :
    addOrderOf a = N ∧ addOrderOf b = N ∧ AddSubgroup.zmultiples b = AddSubgroup.zmultiples a ∧
      AddSubgroup.closure {a, b} = AddSubgroup.zmultiples a := by
  have hb : b ∈ AddSubgroup.zmultiples a := by
    rcases h with rfl | rfl
    · exact AddSubgroup.nsmul_mem_zmultiples a 2
    · exact AddSubgroup.neg_mem _ (AddSubgroup.nsmul_mem_zmultiples a 2)
  have hcl : AddSubgroup.closure {a, b} = AddSubgroup.zmultiples a := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_)
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.subset_closure (by simp)))
    rintro x (rfl | rfl)
    exacts [AddSubgroup.mem_zmultiples x, hb]
  have ha : addOrderOf a = N := by rw [← hcard, hcl, Nat.card_zmultiples]
  have hb' : addOrderOf b = N := by
    have h1 : addOrderOf (2 • a) = addOrderOf a :=
      Nat.Coprime.addOrderOf_nsmul (Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega))).symm
    rcases h with rfl | rfl
    · rw [h1, ha]
    · rw [addOrderOf_neg, h1, ha]
  refine ⟨ha, hb', ?_, hcl⟩
  refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hb) ?_
  rw [Nat.card_zmultiples, Nat.card_zmultiples, ha, hb']
theorem IsExceptional.order [NeZero n] (h : IsExceptional (Nat.card (AddSubgroup.closure {a, b})) a b) :
    addOrderOf a % 6 = 5 ∧ addOrderOf b = addOrderOf a ∧ AddSubgroup.zmultiples b = AddSubgroup.zmultiples a ∧
      AddSubgroup.closure {a, b} = AddSubgroup.zmultiples a := by
  obtain ⟨h1, h2 | h2⟩ := h
  · obtain ⟨h3, h4, h5, h6⟩ := order_of_double h1 h2 rfl
    exact ⟨by omega, by omega, h5, h6⟩
  · have hc : AddSubgroup.closure {b, a} = AddSubgroup.closure {a, b} := by rw [Set.pair_comm]
    obtain ⟨h3, h4, h5, h6⟩ := order_of_double h1 h2 (by rw [hc])
    exact ⟨by omega, by omega, h5.symm, by rw [← hc, h6, h5]⟩
private theorem doubleEq {N : ℕ} (hN : N % 2 = 1) {x y z : ZMod n} (hx : N • x = 0) (hz : N • z = 0)
    (h1 : y = 2 • x ∨ y = -(2 • x)) (h2 : y = 2 • z ∨ y = -(2 • z)) : x = z ∨ x = -z := by
  obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
  have key : ∀ {u : ZMod n}, (2 * k + 1) • u = 0 → u = (k + 1) • 2 • u := fun {u} hu => by
    rw [smul_smul, show (k + 1) * 2 = 2 * k + 1 + 1 by ring, add_nsmul, hu, zero_add, one_nsmul]
  have h : (2 • x : ZMod n) = 2 • z ∨ (2 • x : ZMod n) = -(2 • z) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact .inl (h1.symm.trans h2)
    · exact .inr (h1.symm.trans h2)
    · exact .inr (by rw [← h2, h1, neg_neg])
    · exact .inl (neg_injective (h1.symm.trans h2))
  rcases h with h | h
  · exact .inl (by rw [key hx, h, ← key hz])
  · exact .inr (by rw [key hx, h, smul_neg, ← key hz])
private theorem double_of_multiple {k : ℕ} (h : b = k • a ∨ b = -(k • a)) (h' : c = 2 • b ∨ c = -(2 • b)) :
    c = (2 * k) • a ∨ c = -((2 * k) • a) := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
    simp only [smul_neg, neg_neg, smul_smul, true_or, or_true]
theorem addOrderOf_eq_seventeen [NeZero n] (hN : addOrderOf a % 6 = 5) (hac : ¬ (a = c ∨ a = -c))
    (hb : b = 2 • a ∨ b = -(2 • a)) (hc : c = 2 • b ∨ c = -(2 • b)) (hd : d = 2 • c ∨ d = -(2 • c))
    (ha : a = 2 • d ∨ a = -(2 • d)) : addOrderOf a = 17 := by
  have hc' : c = 4 • a ∨ c = -(4 • a) := double_of_multiple hb hc
  have hd' : d = 8 • a ∨ d = -(8 • a) := double_of_multiple hc' hd
  have ha' : a = 16 • a ∨ a = -(16 • a) := double_of_multiple hd' ha
  have h5 : addOrderOf a ≠ 5 := fun h5 => hac (by
    have h6 : 4 • a + a = 0 := by
      rw [← succ_nsmul]; have := addOrderOf_nsmul_eq_zero a; rwa [h5] at this
    rcases hc' with rfl | rfl
    · exact .inr (eq_neg_of_add_eq_zero_right h6)
    · exact .inl (eq_neg_of_add_eq_zero_right h6))
  rcases ha' with h | h
  · have h1 : addOrderOf a ∣ 15 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by
      have : 15 • a + a = a := by rw [← succ_nsmul]; exact h.symm
      simpa using this)
    have := Nat.le_of_dvd (by omega) h1
    have h2 : addOrderOf a = 5 ∨ addOrderOf a = 11 := by omega
    rcases h2 with h2 | h2
    · exact absurd h2 h5
    · rw [h2] at h1; omega
  · have h1 : addOrderOf a ∣ 17 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by
      rw [succ_nsmul]; nth_rewrite 2 [h]; exact add_neg_cancel _)
    have := Nat.le_of_dvd (by omega) h1
    have h2 : addOrderOf a = 5 ∨ addOrderOf a = 11 ∨ addOrderOf a = 17 := by omega
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 h5
    · rw [h2] at h1; omega
    · exact h2
theorem hasRichCycle_of_four [NeZero n] (hR : ∀ x ∈ R, -x ∈ R) (hT : ∀ x ∈ T, -x ∈ T) (hs : s ∈ S) (ha : a ∈ R)
    (hc : c ∈ R) (hb : b ∈ T) (hd : d ∈ T) (hac : ¬ (a = c ∨ a = -c)) (hbd : ¬ (b = d ∨ b = -d))
    (hex : ∀ x ∈ ({a, c} : Set (ZMod n)), ∀ y ∈ ({b, d} : Set (ZMod n)),
      IsExceptional (Nat.card (AddSubgroup.closure {x, y})) x y) : ∃ K, HasRichCycle R S T K s := by
  have hab := hex a (by simp) b (by simp)
  have had := hex a (by simp) d (by simp)
  have hcb := hex c (by simp) b (by simp)
  have hcd := hex c (by simp) d (by simp)
  obtain ⟨hN, ob, -, -⟩ := hab.order
  obtain ⟨-, od, -, -⟩ := had.order
  obtain ⟨-, oc, -, -⟩ := hcb.order
  have na : addOrderOf a • a = 0 := addOrderOf_nsmul_eq_zero a
  have nb : addOrderOf a • b = 0 := by rw [← ob]; exact addOrderOf_nsmul_eq_zero b
  have nd : addOrderOf a • d = 0 := by rw [← od]; exact addOrderOf_nsmul_eq_zero d
  have nc : addOrderOf a • c = 0 := by rw [← ob, oc]; exact addOrderOf_nsmul_eq_zero c
  have hodd : addOrderOf a % 2 = 1 := by omega
  have same : ∀ {x y z : ZMod n}, (y = 2 • x ∨ y = -(2 • x)) → (z = 2 • x ∨ z = -(2 • x)) → y = z ∨ y = -z := by
    rintro x y z (rfl | rfl) (rfl | rfl) <;> simp
  have key : ∀ {b d : ZMod n}, b ∈ T → d ∈ T → (b = 2 • a ∨ b = -(2 • a)) → (c = 2 • b ∨ c = -(2 • b)) →
      (d = 2 • c ∨ d = -(2 • c)) → (a = 2 • d ∨ a = -(2 • d)) → ∃ K, HasRichCycle R S T K s := by
    intro b d hb hd h1 h2 h3 h4
    have h17 := addOrderOf_eq_seventeen hN hac h1 h2 h3 h4
    have flip : ∀ {P : Set (ZMod n)}, (∀ x ∈ P, -x ∈ P) → ∀ {x y : ZMod n}, y ∈ P → (y = x ∨ y = -x) → x ∈ P := by
      rintro P hP x y hy (rfl | rfl)
      · exact hy
      · simpa using hP _ hy
    have hc' : c = 4 • a ∨ c = -(4 • a) := double_of_multiple h1 h2
    have hd' : d = 8 • a ∨ d = -(8 • a) := double_of_multiple hc' h3
    exact hasRichCycle_seventeen hs h17 ha (flip hR hc hc') (flip hT hb h1) (flip hT hd hd')
  rcases hab.2 with h1 | h1 <;> rcases had.2 with h2 | h2
  · exact absurd (same h1 h2) hbd
  · rcases hcb.2 with h3 | h3
    · exact absurd (doubleEq hodd na nc h1 h3) hac
    · rcases hcd.2 with h4 | h4
      · exact key hb hd h1 h3 h4 h2
      · exact absurd (doubleEq hodd nb nd h3 h4) hbd
  · rcases hcd.2 with h3 | h3
    · exact absurd (doubleEq hodd na nc h2 h3) hac
    · rcases hcb.2 with h4 | h4
      · exact key hd hb h2 h3 h4 h1
      · exact absurd (doubleEq hodd nb nd h4 h3) hbd
  · exact absurd (doubleEq hodd nb nd h1 h2) hbd
private theorem exists_other [NeZero n] {P : Set (ZMod n)} (h0 : 0 ∉ P) (hP : 4 ≤ P.ncard) (b : ZMod n) :
    ∃ d ∈ P, d ≠ -d ∧ ¬ (b = d ∨ b = -d) := by
  have h1 : 1 < (P \ {b, -b}).ncard := by
    have h2 := Set.ncard_le_ncard_sdiff_add_ncard P {b, -b} (Set.toFinite _)
    have h3 := Set.ncard_insert_le b {-b}
    rw [Set.ncard_singleton] at h3
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 h1
  have key : ∀ x ∈ P \ {b, -b}, ¬ (b = x ∨ b = -x) := by
    rintro x ⟨-, hx⟩ (rfl | rfl) <;> simp at hx
  by_cases hx' : x = -x
  · by_cases hy' : y = -y
    · exact absurd (eq_of_eq_neg (fun h => h0 (h ▸ hx.1)) (fun h => h0 (h ▸ hy.1)) hx' hy') hxy
    · exact ⟨y, hy.1, hy', key y hy⟩
  · exact ⟨x, hx.1, hx', key x hx⟩
theorem isHamiltonian_bicirculant_of_igraph [NeZero n] (hI : IGraphTheorem) (hR : ∀ x ∈ R, -x ∈ R) (hT : ∀ x ∈ T,
    -x ∈ T)
    (hR0 : 0 ∉ R) (hT0 : 0 ∉ T) (hcard : R.ncard = T.ncard) (hne : R.Nonempty)
    (hconn : (bicirculant R {s} T).Connected)
    (hex : ¬ ∃ a b, R = {a, -a} ∧ T = {b, -b} ∧ IsExceptional n a b) : (bicirculant R {s} T).IsHamiltonian := by
  have hs : s ∈ ({s} : Set (ZMod n)) := rfl
  have hgen : AddSubgroup.closure (R ∪ T) = ⊤ := by
    have h1 := diffSpan_sup_eq_top hs hconn
    have h2 : HaarPath.diffSpan {s} = ⊥ := by
      rw [eq_bot_iff]
      refine HaarPath.diffSpan_le (r := s) ?_
      rintro x rfl; simp
    rwa [h2, bot_sup_eq] at h1
  have hup : ∀ {K : AddSubgroup (ZMod n)}, HasRichCycle R {s} T K s → (bicirculant R {s} T).IsHamiltonian :=
    fun h => h.isHamiltonian (by rw [hgen, sup_top_eq])
  have half : ∀ {K : AddSubgroup (ZMod n)} {h : ZMod n} {E x y}, h ∈ R → h ∈ T → h = -h → h ∉ K →
      (∀ x ∈ R ∪ T, x ∈ K ∨ x = h) → PathOn (bicirculant R {s} T) (bicirculantPart K s) E x y →
      (bicirculant R {s} T).IsHamiltonian := by
    rintro K h E x y h1 h2 h3 h4 h5 ⟨p, hp, hX, -⟩
    refine isHamiltonian_bicirculant_of_half (s := s) h1 h2 K h4 (fun x => ?_) p hp (fun x => hX _) fun y => hX _
    have hcl : AddSubgroup.closure (R ∪ T) ≤ K ⊔ AddSubgroup.zmultiples h := (AddSubgroup.closure_le _).2 fun x hx => by
      rcases h5 x hx with h6 | rfl
      · exact AddSubgroup.mem_sup_left h6
      · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x)
    have hx : x ∈ K ⊔ AddSubgroup.zmultiples h := hcl (hgen ▸ AddSubgroup.mem_top x)
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    have h2 : h + h = 0 := by nth_rewrite 2 [h3]; exact add_neg_cancel h
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left
      rwa [mul_comm, mul_smul, two_smul, h2, smul_zero, add_zero]
    · right
      rwa [add_smul, mul_comm, mul_smul, two_smul, h2, smul_zero, zero_add, one_smul, add_sub_cancel_right]
  have h0 : ∀ x ∈ R ∪ T, x ≠ 0 := by
    rintro x (hx | hx) rfl
    exacts [hR0 hx, hT0 hx]
  by_cases hinv : ∀ x ∈ R ∪ T, x = -x
  ·
    obtain ⟨h, hh⟩ := hne
    have heq : ∀ x ∈ R ∪ T, x = h := fun x hx =>
      eq_of_eq_neg (h0 x hx) (h0 h (.inl hh)) (hinv x hx) (hinv h (.inl hh))
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := T) (by
      rw [← hcard]; exact Set.ncard_ne_zero_of_mem hh (Set.toFinite R))
    have h1 : PathOn (bicirculant R {s} T) {.inl 0} ∅ (.inl 0) (.inl 0) := ⟨.nil, .nil, by simp, by simp⟩
    have h2 : PathOn (bicirculant R {s} T) {.inr s} ∅ (.inr s) (.inr s) := ⟨.nil, .nil, by simp, by simp⟩
    refine half (K := ⊥) hh (heq y (.inr hy) ▸ hy) (hinv h (.inl hh)) (fun h3 => h0 h (.inl hh) h3)
      (fun x hx => .inr (heq x hx)) ((h1.join h2 (by simp) (show s - 0 ∈ ({s} : Set _) by simp)).congr fun v => ?_)
    rcases v with v | v
    · change v = 0 ↔ _; simp
    · change v - s = 0 ↔ _; simp [sub_eq_zero]
  have key : ∀ {P Q : Set (ZMod n)}, (∀ x ∈ P, -x ∈ P) → 0 ∉ Q → P.ncard = Q.ncard → (∃ x ∈ P, x ≠ -x) →
      ∃ x ∈ Q, x ≠ -x := by
    rintro P Q hP hQ0 hPQ ⟨x, hx, hx'⟩
    have h1 : 1 < Q.ncard := by
      rw [← hPQ, Set.one_lt_ncard_iff (Set.toFinite P)]
      exact ⟨x, -x, hx, hP x hx, hx'⟩
    obtain ⟨y, z, hy, hz, hyz⟩ := (Set.one_lt_ncard_iff (Set.toFinite Q)).1 h1
    by_contra! h2
    exact hyz (eq_of_eq_neg (fun h3 => hQ0 (h3 ▸ hy)) (fun h3 => hQ0 (h3 ▸ hz)) (h2 y hy) (h2 z hz))
  push Not at hinv
  obtain ⟨x, hx, hx'⟩ := hinv
  obtain ⟨⟨a, ha, ha2⟩, b, hb, hb2⟩ : (∃ x ∈ R, x ≠ -x) ∧ ∃ x ∈ T, x ≠ -x := by
    rcases hx with hx | hx
    · exact ⟨⟨x, hx, hx'⟩, key hR hT0 hcard ⟨x, hx, hx'⟩⟩
    · exact ⟨key hT hR0 hcard.symm ⟨x, hx, hx'⟩, x, hx, hx'⟩
  by_cases hall : ∃ a ∈ R, ∃ b ∈ T, a ≠ -a ∧ b ≠ -b ∧ ¬ IsExceptional (Nat.card (AddSubgroup.closure {a, b})) a b
  · obtain ⟨a, ha, b, hb, ha2, hb2, h⟩ := hall
    exact hup (hasRichCycle_of_igraph hI hs ha hb ha2 hb2 h)
  push Not at hall
  have hab := hall a ha b hb ha2 hb2
  have hsub : ∀ {P : Set (ZMod n)} {x : ZMod n}, (∀ x ∈ P, -x ∈ P) → x ∈ P → {x, -x} ⊆ P := by
    rintro P x hP hx y (rfl | rfl)
    exacts [hx, hP _ hx]
  by_cases h4 : 4 ≤ R.ncard
  · obtain ⟨c, hc, hc2, hac⟩ := exists_other hR0 h4 a
    obtain ⟨d, hd, hd2, hbd⟩ := exists_other hT0 (hcard ▸ h4) b
    obtain ⟨K, hK⟩ := hasRichCycle_of_four (S := {s}) hR hT hs ha hc hb hd hac hbd (by
      rintro x (rfl | rfl) y (rfl | rfl)
      exacts [hab, hall _ ha _ hd ha2 hd2, hall _ hc _ hb hc2 hb2, hall _ hc _ hd hc2 hd2])
    exact hup hK
  have hfew : ∀ {P : Set (ZMod n)} {x : ZMod n}, (∀ x ∈ P, -x ∈ P) → 0 ∉ P → P.ncard < 4 → x ∈ P → x ≠ -x →
      ∀ y ∈ P, y ∉ ({x, -x} : Set (ZMod n)) → y = -y := by
    intro P x hP hP0 h5 hx hx2 y hy hyx
    by_contra hy2
    have h6 : ({x, -x, y, -y} : Set (ZMod n)).ncard = 4 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyx
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hy2]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hyx.2 h.symm, fun h => hyx.1 (neg_injective h).symm⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hx2, fun h => hyx.1 h.symm, fun h => hyx.2 (by rw [h, neg_neg])⟩
    have h7 := Set.ncard_le_ncard (s := {x, -x, y, -y}) (t := P) (by
      rintro z (rfl | rfl | rfl | rfl)
      exacts [hx, hP _ hx, hy, hP _ hy]) (Set.toFinite P)
    omega
  obtain ⟨hN, hord, hz, hcl⟩ := hab.order
  by_cases hRa : R ⊆ {a, -a}
  · have hR' : R = {a, -a} := hRa.antisymm (hsub hR ha)
    have hT' : T = {b, -b} := by
      refine (Set.eq_of_subset_of_ncard_le (hsub hT hb) ?_ (Set.toFinite T)).symm
      rw [← hcard, hR', Set.ncard_pair ha2, Set.ncard_pair hb2]
    refine absurd ⟨a, b, hR', hT', ?_⟩ hex
    have htop : AddSubgroup.closure {a, b} = ⊤ := by
      refine top_unique (hgen ▸ (AddSubgroup.closure_le _).2 ?_)
      have h5 : a ∈ AddSubgroup.closure {a, b} := AddSubgroup.subset_closure (by simp)
      have h6 : b ∈ AddSubgroup.closure {a, b} := AddSubgroup.subset_closure (by simp)
      rw [hR', hT']
      rintro x ((rfl | rfl) | (rfl | rfl))
      exacts [h5, AddSubgroup.neg_mem _ h5, h6, AddSubgroup.neg_mem _ h6]
    rwa [htop, AddSubgroup.card_top, Nat.card_zmod] at hab
  ·
    obtain ⟨h, hh, hha⟩ := Set.not_subset.1 hRa
    have hh2 := hfew hR hR0 (by omega) ha ha2 h hh hha
    have h3 : 2 < R.ncard := by
      have := Set.ncard_lt_ncard (s := {a, -a}) (t := R) ⟨hsub hR ha, hRa⟩ (Set.toFinite R)
      rwa [Set.ncard_pair ha2] at this
    obtain ⟨g, hg, hgb⟩ := Set.not_subset.1 fun h5 : T ⊆ {b, -b} => by
      have := Set.ncard_le_ncard h5 (Set.toFinite _)
      rw [Set.ncard_pair hb2] at this
      omega
    have hg2 := hfew hT hT0 (by omega) hb hb2 g hg hgb
    obtain rfl : g = h := eq_of_eq_neg (h0 g (.inr hg)) (h0 h (.inl hh)) hg2 hh2
    obtain ⟨E, x, y, hP⟩ := exists_pathOn_of_order (S := {s}) hs ha hb (by omega) hord hz
    refine half (K := AddSubgroup.zmultiples a) hh hg hh2 (fun h5 => ?_) (fun x hx => ?_) hP
    · have h6 : addOrderOf g ∣ addOrderOf a := by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h5
        refine addOrderOf_dvd_iff_nsmul_eq_zero.2 ?_
        rw [← hk, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
      have h7 : addOrderOf g ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by
        rw [two_nsmul]; nth_rewrite 2 [hh2]; exact add_neg_cancel g)
      rcases (Nat.dvd_prime Nat.prime_two).1 h7 with h8 | h8
      · exact h0 g (.inr hg) (AddMonoid.addOrderOf_eq_one_iff.1 h8)
      · rw [h8] at h6; omega
    · have ha' := AddSubgroup.mem_zmultiples a
      have hb' : b ∈ AddSubgroup.zmultiples a := hz ▸ AddSubgroup.mem_zmultiples b
      rcases hx with hx | hx
      · by_cases h5 : x ∈ ({a, -a} : Set (ZMod n))
        · rcases h5 with rfl | rfl
          exacts [.inl ha', .inl (AddSubgroup.neg_mem _ ha')]
        · exact .inr (eq_of_eq_neg (h0 x (.inl hx)) (h0 g (.inr hg)) (hfew hR hR0 (by omega) ha ha2 x hx h5) hh2)
      · by_cases h5 : x ∈ ({b, -b} : Set (ZMod n))
        · rcases h5 with rfl | rfl
          exacts [.inl hb', .inl (AddSubgroup.neg_mem _ hb')]
        · exact .inr (eq_of_eq_neg (h0 x (.inr hx)) (h0 g (.inr hg)) (hfew hT hT0 (by omega) hb hb2 x hx h5) hh2)
end SimpleGraph
end
section
namespace SimpleGraph
variable {n : ℕ} {a b : ZMod n}
def arcNote (a b : ZMod n) (e : Bool) (i : ℕ) : ZMod n := i • (bif e then b else a)
private def arcVertex (a b : ZMod n) (e : Bool) (i : ℕ) : ZMod n ⊕ ZMod n :=
  bif e then .inr (arcNote a b e i) else .inl (arcNote a b e i)
private theorem unitOrd [NeZero n] {c : ZMod n} (hc : IsUnit c) : addOrderOf c = n := by
  obtain ⟨u, rfl⟩ := hc
  rw [← Nat.card_zmultiples, ZMod.zmultiples_coe_unit_eq_top, AddSubgroup.card_top, Nat.card_zmod]
private theorem arcNote_inj [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {e : Bool} {m i j : ℕ} (hi : m ≤ i) (hij : i < j)
    (hj : j < m + n) : arcNote a b e i ≠ arcNote a b e j := by
  intro h
  have hc : addOrderOf (bif e then b else a) = n := by cases e <;> exact unitOrd ‹_›
  have h1 : (j - i) • (bif e then b else a) = 0 := by
    have h2 : arcNote a b e j = (j - i) • (bif e then b else a) + arcNote a b e i := by
      rw [arcNote, arcNote, ← add_nsmul, Nat.sub_add_cancel hij.le]
    rw [← h] at h2
    exact right_eq_add.1 h2
  have h3 := Nat.le_of_dvd (by omega) (addOrderOf_dvd_iff_nsmul_eq_zero.2 h1)
  omega
private theorem arcVertex_inj [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {e e' : Bool} {m i j : ℕ}
    (h : arcVertex a b e i = arcVertex a b e' j) (hm : e = e' → (m ≤ i ∧ i < m + n) ∧ m ≤ j ∧ j < m + n) :
    e = e' ∧ i = j := by
  obtain rfl : e = e' := by cases e <;> cases e' <;> simp [arcVertex] at h ⊢
  refine ⟨rfl, ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hm rfl
  have h5 : arcNote a b e i = arcNote a b e j := by cases e <;> simpa [arcVertex] using h
  rcases lt_trichotomy i j with h6 | h6 | h6
  · exact absurd h5 (arcNote_inj ha hb h1 h6 h4)
  · exact h6
  · exact absurd h5.symm (arcNote_inj ha hb h3 h6 h2)
theorem isHamiltonian_of_arcs [NeZero n] (hn : 2 ≤ n) (ha : IsUnit a) (hb : IsUnit b) {l : ℕ} {e f : ℕ → Bool}
    {p q : ℕ → ℕ} (m : Bool → ℕ) (hwin : ∀ t ≤ l, m (e t) ≤ p t ∧ p t ≤ q t ∧ q t < m (e t) + n)
    (hdis : ∀ t t', t < t' → t' ≤ l → e t = e t' → q t < p t' ∨ q t' < p t)
    (hcov : ∀ c i, m c ≤ i → i < m c + n → ∃ t ≤ l, e t = c ∧ p t ≤ i ∧ i ≤ q t)
    (hadj : ∀ t < l, e (t + 1) = !e t ∧ arcNote a b (e t) (bif f t then p t else q t) =
      arcNote a b (e (t + 1)) (bif f (t + 1) then q (t + 1) else p (t + 1)))
    (hclose : e 0 = !e l ∧ arcNote a b (e l) (bif f l then p l else q l) =
      arcNote a b (e 0) (bif f 0 then q 0 else p 0)) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  let Z : ℕ → Set (ZMod n ⊕ ZMod n) := fun t => {v | ∃ i, p t ≤ i ∧ i ≤ q t ∧ arcVertex a b (e t) i = v}
  let x : ℕ → ZMod n ⊕ ZMod n := fun t => arcVertex a b (e t) (bif f t then q t else p t)
  let y : ℕ → ZMod n ⊕ ZMod n := fun t => arcVertex a b (e t) (bif f t then p t else q t)
  have hstep : ∀ c i, arcNote a b c (i + 1) ≠ arcNote a b c i := fun c i h =>
    arcNote_inj ha hb (m := i) le_rfl (Nat.lt_succ_self i) (by omega) h.symm
  have harc : ∀ t, t ≤ l → ∃ E, PathOn (bicirculant {a} {0} {b}) (Z t) E (x t) (y t) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hwin t ht
    obtain ⟨E, hE⟩ := PathOn.ofSeq (G := bicirculant {a} {0} {b}) (w := arcVertex a b (e t)) h2
      (fun i _ _ => by
        have h4 := hstep (e t) i
        have h5 : arcNote a b (e t) (i + 1) - arcNote a b (e t) i = bif e t then b else a := by
          rw [arcNote, arcNote, succ_nsmul, add_sub_cancel_left]
        cases h6 : e t <;> rw [h6] at h4 h5
        · exact ⟨h4.symm, .inl h5⟩
        · exact ⟨h4.symm, .inl h5⟩)
      fun i j hi hij hj h => by
        have := (arcVertex_inj ha hb (m := m (e t)) h fun _ => ⟨⟨by omega, by omega⟩, by omega, by omega⟩).2
        omega
    cases h6 : f t
    · exact ⟨E, by simpa only [x, y, h6, Bool.cond_false] using hE⟩
    · exact ⟨E, by simpa only [x, y, h6, Bool.cond_true] using hE.symm⟩
  choose! D hD using harc
  have hspoke : ∀ {c c' : Bool} {i j : ℕ}, c' = !c → arcNote a b c i = arcNote a b c' j →
      (bicirculant {a} {0} {b}).Adj (arcVertex a b c i) (arcVertex a b c' j) := by
    rintro c c' i j rfl h
    cases c
    · exact sub_eq_zero.2 h.symm
    · exact sub_eq_zero.2 h
  obtain ⟨E, hE, -⟩ := PathOn.chain hD (fun t t' h1 h2 => Set.disjoint_left.2 fun v ⟨i, h3, h4, h5⟩ ⟨j, h6, h7,
      h8⟩ => by
      obtain ⟨w1, w2, w3⟩ := hwin t (by omega)
      obtain ⟨w4, w5, w6⟩ := hwin t' h2
      obtain ⟨h9, rfl⟩ := arcVertex_inj ha hb (m := m (e t)) (h5.trans h8.symm) fun h => by
        rw [← h] at w4 w6; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      have := hdis t t' h1 h2 h9
      omega) fun t ht => hspoke (hadj t ht).1 (hadj t ht).2
  have hall : ∀ v, v ∈ {v | ∃ t ≤ l, v ∈ Z t} := fun v => by
    have key : ∀ (c : Bool) (z : ZMod n), ∃ t ≤ l, e t = c ∧
        ∃ i, p t ≤ i ∧ i ≤ q t ∧ arcNote a b c i = z := fun c z => by
      obtain ⟨u, hu⟩ : ∃ u : ZMod n, u * (bif c then b else a) = z := by
        have hc : IsUnit (bif c then b else a) := by cases c <;> assumption
        obtain ⟨d, hd⟩ := hc.exists_left_inv
        exact ⟨z * d, by rw [mul_assoc, hd, mul_one]⟩
      let i := m c + (u - (m c : ZMod n)).val
      obtain ⟨t, ht, h1, h2, h3⟩ := hcov c i (Nat.le_add_right _ _) (Nat.add_lt_add_left (ZMod.val_lt _) _)
      refine ⟨t, ht, h1, i, h2, h3, ?_⟩
      rw [arcNote, nsmul_eq_mul, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel, hu]
    rcases v with v | v
    · obtain ⟨t, ht, h1, i, h2, h3, h4⟩ := key false v
      exact ⟨t, ht, i, h2, h3, by rw [h1]; exact congrArg _ h4⟩
    · obtain ⟨t, ht, h1, i, h2, h3, h4⟩ := key true v
      exact ⟨t, ht, i, h2, h3, by rw [h1]; exact congrArg _ h4⟩
  obtain ⟨w, hw, hX, hwE⟩ := hE
  have hlen : w.length = n + n - 1 := by
    rw [(hw.isHamiltonian_of_mem fun v => (hX v).2 (hall v)).length_eq, Fintype.card_sum, ZMod.card]
  refine (PathOn.close (X := Set.univ) (E := E) ⟨w, hw, fun v => ⟨fun _ => trivial, fun _ => (hX v).2 (hall v)⟩, hwE⟩
    (hspoke hclose.1 hclose.2) fun h => ?_).isHamiltonian
  have h1 : s(x 0, y l) ∈ w.edges := by rw [Sym2.eq_swap]; exact (hwE _).2 h
  have := hw.length_eq_one_of_mem_edges h1
  omega
def tablePlace (n K C : ℤ) (e : Bool) (x : ℤ × ℤ × ℤ) : ℤ :=
  bif e then x.1 * C + x.2.1 + x.2.2 * n else x.1 + x.2.1 * K + x.2.2 * n
private theorem arcNote_tablePlace {K C : ℤ} (hK : (b : ZMod n) = K * a) (hC : a = C * b) {e : Bool} {x : ℤ × ℤ × ℤ}
    (hx : 0 ≤ tablePlace n K C e x) : arcNote a b e (tablePlace n K C e x).toNat = x.1 * a + x.2.1 * b := by
  have h : (((tablePlace n K C e x).toNat : ℤ) : ZMod n) = (tablePlace n K C e x : ℤ) := by rw [Int.toNat_of_nonneg hx]
  rw [Int.cast_natCast] at h
  rw [arcNote, nsmul_eq_mul, h]
  cases e
  · simp only [tablePlace, Bool.cond_false, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, add_mul]
    rw [mul_assoc, ← hK]
  · simp only [tablePlace, Bool.cond_true, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, add_mul]
    rw [mul_assoc, ← hC]
theorem isHamiltonian_of_table [NeZero n] (hn : 2 ≤ n) (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ}
    (hK : (b : ZMod n) = K * a) (hC : a = C * b) {M : ℕ} (hM : 0 < M) (L : Bool → ℕ → ℤ × ℤ × ℤ) (r : ℕ → ℕ)
    (f : ℕ → Bool) (h0 : ∀ e, 0 ≤ tablePlace n K C e (L e 0))
    (harc : ∀ e, ∀ s < M, tablePlace n K C e (L e (2 * s)) ≤ tablePlace n K C e (L e (2 * s + 1)))
    (hnext : ∀ e, ∀ s < M - 1, tablePlace n K C e (L e (2 * s + 2)) = tablePlace n K C e (L e (2 * s + 1)) + 1)
    (hlast : ∀ e, tablePlace n K C e (L e 0) + n = tablePlace n K C e (L e (2 * M - 1)) + 1)
    (hr : ∀ t < 2 * M, r t < M) (hinj : ∀ t' < 2 * M, ∀ t < t', t % 2 = t' % 2 → r t ≠ r t')
    (hsurj : ∀ s < M, (∃ t < 2 * M, t % 2 = 0 ∧ r t = s) ∧ ∃ t < 2 * M, t % 2 = 1 ∧ r t = s)
    (hadj : ∀ t < 2 * M, ∀ t' < 2 * M, t' = (t + 1) % (2 * M) →
      (fun x : ℤ × ℤ × ℤ => (x.1, x.2.1)) (L (t % 2 == 1) (2 * r t + bif f t then 0 else 1)) =
        (fun x : ℤ × ℤ × ℤ => (x.1, x.2.1)) (L (t' % 2 == 1) (2 * r t' + bif f t' then 1 else 0))) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  let P : Bool → ℕ → ℤ := fun e i => tablePlace n K C e (L e i)
  have hup : ∀ e j, j < M → P e 0 ≤ P e (2 * j) ∧ ∀ i < j, P e (2 * i + 1) < P e (2 * j) := fun e j => by
    induction j with
    | zero => exact fun _ => ⟨le_rfl, fun i hi => absurd hi (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 : P e (2 * (j + 1)) = P e (2 * j + 1) + 1 := hnext e j (by omega)
      have h4 : P e (2 * j) ≤ P e (2 * j + 1) := harc e j (by omega)
      refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h5 | rfl
      · have := h2 i h5; omega
      · omega
  have htop : ∀ e s, s < M → P e (2 * s + 1) + 1 ≤ P e 0 + n := fun e s hs => by
    have h1 : P e 0 + n = P e (2 * M - 1) + 1 := hlast e
    rcases Nat.lt_or_ge s (M - 1) with h2 | h2
    · have h3 := (hup e (M - 1) (by omega)).2 s h2
      have h4 : P e (2 * (M - 1)) ≤ P e (2 * (M - 1) + 1) := harc e (M - 1) (by omega)
      rw [show 2 * (M - 1) + 1 = 2 * M - 1 by omega] at h4
      omega
    · rw [show 2 * s + 1 = 2 * M - 1 by omega]; omega
  have hpos : ∀ e s, s < M → 0 ≤ P e (2 * s) ∧ P e (2 * s) ≤ P e (2 * s + 1) := fun e s hs => by
    have h1 : 0 ≤ P e 0 := h0 e
    have := (hup e s hs).1
    exact ⟨by omega, harc e s hs⟩
  have hside : ∀ t, ((t + 1) % 2 == 1) = !(t % 2 == 1) := fun t => by
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [Nat.add_mod, h]
  have hnote : ∀ t < 2 * M, ∀ t' < 2 * M, t' = (t + 1) % (2 * M) →
      arcNote a b (t % 2 == 1) (bif f t then (P (t % 2 == 1) (2 * r t)).toNat else (P (t % 2 == 1)
          (2 * r t + 1)).toNat) =
      arcNote a b (t' % 2 == 1)
        (bif f t' then (P (t' % 2 == 1) (2 * r t' + 1)).toNat else (P (t' % 2 == 1) (2 * r t')).toNat) :=
    fun t ht t' ht' h => by
      have h1 := hadj t ht t' ht' h
      have h2 := hpos (t % 2 == 1) (r t) (hr t ht)
      have h3 := hpos (t' % 2 == 1) (r t') (hr t' ht')
      have key : ∀ {e e' : Bool} {x x' : ℤ × ℤ × ℤ}, 0 ≤ tablePlace n K C e x → 0 ≤ tablePlace n K C e' x' →
          (x.1, x.2.1) = (x'.1, x'.2.1) →
          arcNote a b e (tablePlace n K C e x).toNat = arcNote a b e' (tablePlace n K C e' x').toNat := by
        intro e e' x x' h4 h5 h6
        obtain ⟨h7, h8⟩ := Prod.mk.inj h6
        rw [arcNote_tablePlace hK hC h4, arcNote_tablePlace hK hC h5, h7, h8]
      cases h7 : f t <;> cases h8 : f t' <;> simp only [h7, h8, Bool.cond_false, Bool.cond_true] at h1 ⊢
      · exact key (h2.1.trans h2.2) h3.1 h1
      · exact key (h2.1.trans h2.2) (h3.1.trans h3.2) h1
      · exact key h2.1 h3.1 h1
      · exact key h2.1 (h3.1.trans h3.2) h1
  refine isHamiltonian_of_arcs hn ha hb (l := 2 * M - 1) (e := fun t => t % 2 == 1) (f := f)
    (p := fun t => (P (t % 2 == 1) (2 * r t)).toNat) (q := fun t => (P (t % 2 == 1) (2 * r t + 1)).toNat)
    (fun e => (P e 0).toNat) (fun t ht => ?_) (fun t t' h1 h2 h3 => ?_) (fun c i h1 h2 => ?_) (fun t ht => ?_) ?_
  · have h1 := hr t (by omega)
    have h2 := hpos (t % 2 == 1) _ h1
    have h3 := htop (t % 2 == 1) _ h1
    have h4 := (hup (t % 2 == 1) _ h1).1
    have h5 : 0 ≤ P (t % 2 == 1) 0 := h0 _
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have h4 : t % 2 = t' % 2 := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> rcases Nat.mod_two_eq_zero_or_one t' with h' | h' <;>
        simp [h, h'] at h3 ⊢
    simp only [← h3]
    have h5 := hr t (by omega)
    have h6 := hr t' (by omega)
    have h7 := hpos (t % 2 == 1) _ h5
    have h8 := hpos (t % 2 == 1) _ h6
    rcases Nat.lt_or_gt_of_ne (hinj t' (by omega) t h1 h4) with h9 | h9
    · have := (hup (t % 2 == 1) _ h6).2 _ h9; left; omega
    · have := (hup (t % 2 == 1) _ h5).2 _ h9; right; omega
  ·
    have h5 : 0 ≤ P c 0 := h0 _
    have h3 : ∀ j, j < M → (∃ s ≤ j, P c (2 * s) ≤ i ∧ i ≤ P c (2 * s + 1)) ∨ P c (2 * j + 1) < i := fun j => by
      induction j with
      | zero =>
        intro _
        rcases le_or_gt (i : ℤ) (P c (2 * 0 + 1)) with h | h
        · exact .inl ⟨0, le_rfl, by simp only [Nat.mul_zero]; omega, h⟩
        · exact .inr h
      | succ j ih =>
        intro hj
        rcases ih (by omega) with ⟨s, h6, h7⟩ | h6
        · exact .inl ⟨s, by omega, h7⟩
        · have h7 : P c (2 * (j + 1)) = P c (2 * j + 1) + 1 := hnext c j (by omega)
          rcases le_or_gt (i : ℤ) (P c (2 * (j + 1) + 1)) with h | h
          · exact .inl ⟨j + 1, le_rfl, by omega, h⟩
          · exact .inr h
    have h4 : P c 0 + n = P c (2 * M - 1) + 1 := hlast c
    rcases h3 (M - 1) (by omega) with ⟨s, h6, h7, h8⟩ | h6
    · have h9 : ∃ t < 2 * M, (t % 2 == 1) = c ∧ r t = s := by
        cases c
        · obtain ⟨t, h, h', h''⟩ := (hsurj s (by omega)).1; exact ⟨t, h, by simp [h'], h''⟩
        · obtain ⟨t, h, h', h''⟩ := (hsurj s (by omega)).2; exact ⟨t, h, by simp [h'], h''⟩
      obtain ⟨t, h, rfl, rfl⟩ := h9
      refine ⟨t, by omega, rfl, ?_, ?_⟩ <;> omega
    · rw [show 2 * (M - 1) + 1 = 2 * M - 1 by omega] at h6
      omega
  · exact ⟨hside t, hnote t (by omega) (t + 1) (by omega) (Nat.mod_eq_of_lt (by omega)).symm⟩
  · refine ⟨?_, hnote (2 * M - 1) (by omega) 0 (by omega) ?_⟩
    · have : (2 * M - 1) % 2 = 1 := by omega
      simp [this]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
end SimpleGraph
end
section
namespace SimpleGraph
variable {n : ℕ} {a b : ZMod n}
private def tableList (O I : List (ℤ × ℤ × ℤ)) (e : Bool) (s : ℕ) : ℤ × ℤ × ℤ := (bif e then I else O).getD s (0, 0, 0)
private theorem listHam [NeZero n] (hn : 2 ≤ n) (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ}
    (hK : (b : ZMod n) = K * a) (hC : a = C * b) (M : ℕ) (O I : List (ℤ × ℤ × ℤ)) (r : List (ℕ × Bool))
    (h : ∀ e, (0 ≤ tablePlace n K C e (tableList O I e 0) ∧
      tablePlace n K C e (tableList O I e 0) + n = tablePlace n K C e (tableList O I e (2 * M - 1)) + 1) ∧
      (∀ s < M, tablePlace n K C e (tableList O I e (2 * s)) ≤ tablePlace n K C e (tableList O I e (2 * s + 1))) ∧
      ∀ s < M - 1, tablePlace n K C e (tableList O I e (2 * s + 2)) = tablePlace n K C e (tableList O I e
          (2 * s + 1)) + 1)
    (hr : 0 < M ∧ (∀ t < 2 * M, (r.getD t (0, false)).1 < M) ∧
      (∀ t' < 2 * M, ∀ t < t', t % 2 = t' % 2 → (r.getD t (0, false)).1 ≠ (r.getD t' (0, false)).1) ∧
      (∀ s < M, (∃ t < 2 * M, t % 2 = 0 ∧ (r.getD t (0, false)).1 = s) ∧
        ∃ t < 2 * M, t % 2 = 1 ∧ (r.getD t (0, false)).1 = s) ∧
      ∀ t < 2 * M, ∀ t' < 2 * M, t' = (t + 1) % (2 * M) →
        (fun x : ℤ × ℤ × ℤ => (x.1, x.2.1)) (tableList O I (t % 2 == 1)
          (2 * (r.getD t (0, false)).1 + bif (r.getD t (0, false)).2 then 0 else 1)) =
        (fun x : ℤ × ℤ × ℤ => (x.1, x.2.1)) (tableList O I (t' % 2 == 1)
          (2 * (r.getD t' (0, false)).1 + bif (r.getD t' (0, false)).2 then 1 else 0))) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_table hn ha hb hK hC hr.1 (tableList O I) (fun t => (r.getD t (0, false)).1)
    (fun t => (r.getD t (0, false)).2) (fun e => (h e).1.1) (fun e => (h e).2.1) (fun e => (h e).2.2) (fun e =>
        (h e).1.2)
    hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
def igraphSwap (a b : ZMod n) : bicirculant {a} {0} {b} ≃g bicirculant {b} {0} {a} where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact Iff.rfl
    · change x - y = 0 ↔ y - x = 0
      rw [sub_eq_zero, sub_eq_zero, eq_comm]
    · change y - x = 0 ↔ x - y = 0
      rw [sub_eq_zero, sub_eq_zero, eq_comm]
    · exact Iff.rfl
theorem bicirculant_neg_left (a b : ZMod n) : bicirculant {-a} {0} {b} = bicirculant {a} {0} {b} := by
  ext (x | x) (y | y)
  · change x ≠ y ∧ (y - x = -a ∨ x - y = -a) ↔ x ≠ y ∧ (y - x = a ∨ x - y = a)
    rw [← neg_eq_iff_eq_neg, neg_sub, ← neg_eq_iff_eq_neg, neg_sub, or_comm]
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
theorem isHamiltonian_igraph_swap [NeZero n] (hn : 2 ≤ n) (h : (bicirculant {b} {0} {a}).IsHamiltonian) :
    (bicirculant {a} {0} {b}).IsHamiltonian := fun _ => by
  obtain ⟨v, p, hp⟩ := h (by rw [Fintype.card_sum, ZMod.card]; omega)
  exact ⟨_, p.map (igraphSwap b a).toHom, hp.map (igraphSwap b a).bijective⟩
theorem tableOne [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 3 ≤ K) (h2 : 3 * K + 1 ≤ n) (h3 : 3 ≤ C) (h4 : 3 * C + 1 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0),
    (1, 3, 0), (0, 0, 1)]
    [(0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (2, 0, 0), (2, 1, 0), (3, 0, 0),
    (3, 1, 0), (0, 0, 1)]
    [(0, false), (3, true), (5, false), (5, true), (3, false), (0, true), (1, true), (4, true), (2, true),
    (2, false), (4, false), (1, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem tableTwo [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : n + 3 ≤ 3 * K) (h2 : 2 * K + 1 ≤ n) (h3 : 3 ≤ C) (h4 : 3 * C + 1 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (0, 3, -1), (1, 3, -1), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0), (0, 2, 0),
    (1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (2, 0, 0), (2, 1, 0), (3, 0, 0),
    (3, 1, 0), (0, 0, 1)]
    [(0, false), (3, true), (2, false), (0, false), (4, true), (5, false), (5, true), (2, true), (3, false),
    (4, false), (1, false), (1, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem tableThree [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : n + 2 ≤ 3 * C) (h4 : 5 * C ≤ 2 * n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (3, 0, -1), (3, 1, -1), (-2, 1, 1), (-2, 2, 1), (1, 0, 0), (1, 1, 0), (-1, 1, 1), (-1, 2, 1),
    (2, 0, 0), (2, 1, 0), (0, 0, 1)]
    [(0, false), (4, true), (5, false), (5, true), (3, true), (3, false), (2, false), (0, false), (1, false),
    (1, true), (4, false), (2, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem tableFour [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : 2 * n + 2 ≤ 5 * C) (h4 : 2 * C + 1 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (-2, 1, 1), (-2, 2, 1), (3, 0, -1), (3, 1, -1), (1, 0, 0), (1, 1, 0), (-1, 1, 1), (-1, 2, 1),
    (2, 0, 0), (2, 1, 0), (0, 0, 1)]
    [(0, false), (4, true), (5, false), (5, true), (3, true), (3, false), (2, false), (0, false), (1, true),
    (1, true), (4, true), (2, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem tableFive [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : n + 2 ≤ 2 * C) (h4 : 5 * C ≤ 3 * n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (2, 0, -1), (2, 1, -1), (-1, 1, 1), (-1, 2, 1), (1, 0, 0), (1, 1, 0), (3, 0, -1), (3, 1, -1),
    (-2, 1, 2), (-2, 2, 2), (0, 0, 1)]
    [(0, false), (0, true), (2, true), (1, true), (3, true), (3, false), (1, false), (4, true), (4, false),
    (5, false), (5, true), (2, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem tableSix [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : 3 * n + 2 ≤ 5 * C) (h4 : 3 * C + 1 ≤ 2 * n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (2, 0, -1), (2, 1, -1), (-1, 1, 1), (-1, 2, 1), (1, 0, 0), (1, 1, 0), (-2, 1, 2), (-2, 2, 2),
    (3, 0, -1), (3, 1, -1), (0, 0, 1)]
    [(0, false), (0, true), (2, true), (1, true), (3, true), (3, false), (1, true), (4, true), (4, true),
    (5, false), (5, true), (2, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem tableSeven [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : 2 * n + 2 ≤ 3 * C) (h4 : 4 * C ≤ 3 * n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (3, 0, -2), (3, 1, -2), (-1, 1, 1), (-1, 2, 1), (2, 0, -1), (2, 1, -1), (-2, 1, 2), (-2, 2, 2),
    (1, 0, 0), (1, 1, 0), (0, 0, 1)]
    [(0, false), (2, true), (5, false), (5, true), (3, false), (3, false), (1, true), (0, true), (2, true),
    (1, true), (4, false), (4, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem tableEight [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 4 ≤ K) (h2 : 4 * K + 3 ≤ n) (h3 : 3 * n + 4 ≤ 4 * C) (h4 : C + 4 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 8
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0), (-1, 3, 0), (0, 3, 0), (2, 3, 0),
    (3, 3, 0), (-1, 4, 0), (0, 4, 0), (2, 4, 0), (3, 4, 0), (0, 0, 1)]
    [(0, 1, 0), (0, 3, 0), (0, 4, 0), (-1, 3, 1), (-1, 4, 1), (3, 0, -2), (3, 1, -2), (3, 3, -2), (3, 4, -2),
    (2, 0, -1), (2, 1, -1), (2, 3, -1), (2, 4, -1), (1, 0, 0), (1, 1, 0), (0, 0, 1)]
    [(0, false), (4, true), (7, false), (7, true), (2, false), (5, false), (4, true), (0, true), (1, true),
    (2, true), (5, true), (3, true), (3, false), (1, true), (6, false), (6, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem tableNine [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : n + 4 ≤ 3 * K) (h2 : 2 * K + 3 ≤ n) (h3 : 3 * n + 4 ≤ 4 * C) (h4 : C + 4 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  listHam (by omega) ha hb hK hC 8
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-1, 3, -1), (0, 3, -1), (2, 3, -1), (3, 3, -1), (0, 1, 0), (1, 1, 0),
    (2, 1, 0), (3, 1, 0), (-1, 4, -1), (0, 4, -1), (2, 4, -1), (3, 4, -1), (0, 0, 1)]
    [(0, 1, 0), (0, 3, 0), (0, 4, 0), (-1, 3, 1), (-1, 4, 1), (3, 0, -2), (3, 1, -2), (3, 3, -2), (3, 4, -2),
    (2, 0, -1), (2, 1, -1), (2, 3, -1), (2, 4, -1), (1, 0, 0), (1, 1, 0), (0, 0, 1)]
    [(0, false), (4, true), (7, false), (7, true), (4, false), (5, false), (2, true), (0, true), (3, true),
    (3, true), (5, false), (2, false), (1, false), (1, true), (6, false), (6, false)]
    (by
      intro e
      refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
      · cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
      · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega) (by decide +kernel)
private theorem dvd_of_line {n K C : ℤ} (h : n ∣ K * C - 1) {p r q : ℤ} (hp : p * C = r * n + q) : n ∣ p - q * K := by
  obtain ⟨z, hz⟩ := h
  exact ⟨K * r - p * z, by linear_combination K * hp - p * hz⟩
private theorem small_multiple {n x : ℤ} (hn : 0 < n) (h : n ∣ x) (h1 : -(3 * n) < x) (h2 : x < 3 * n) :
    x = -(2 * n) ∨ x = -n ∨ x = 0 ∨ x = n ∨ x = 2 * n := by
  obtain ⟨w, rfl⟩ := h
  have h3 : -3 < w := by nlinarith
  have h4 : w < 3 := by nlinarith
  interval_cases w <;> omega
theorem isHamiltonian_of_coprime [NeZero n] (hn : 24 ≤ n) (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ}
    (hK : (b : ZMod n) = K * a) (hC : a = C * b) (hKC : (n : ℤ) ∣ K * C - 1) (h1 : 5 ≤ K) (h2 : 2 * K < n) (h3 : 5 ≤ C)
    (h4 : C + 5 ≤ n) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hCK : (n : ℤ) ∣ C * K - 1 := by rwa [mul_comm]
  have swap : (bicirculant {b} {0} {a}).IsHamiltonian → (bicirculant {a} {0} {b}).IsHamiltonian
      := isHamiltonian_igraph_swap (by omega)
  have hneg : (bicirculant {-b} {0} {a}).IsHamiltonian → (bicirculant {a} {0} {b}).IsHamiltonian := fun h =>
    swap (by rwa [bicirculant_neg_left] at h)
  have hK' : a = ((n : ℤ) - C : ℤ) * -b := by push_cast; rw [ZMod.natCast_self]; linear_combination hC
  have hC' : -b = ((n : ℤ) - K : ℤ) * a := by push_cast; rw [ZMod.natCast_self]; linear_combination -hK
  have line : ∀ {p r q : ℤ}, p * C = r * n + q → -(3 * (n : ℤ)) < p - q * K → p - q * K < 3 * n → _ := fun h h5 h6 =>
    small_multiple (by omega) (dvd_of_line hKC h) h5 h6
  have line' : ∀ {p r q : ℤ}, p * K = r * n + q → -(3 * (n : ℤ)) < p - q * C → p - q * C < 3 * n → _ := fun h h5 h6 =>
    small_multiple (by omega) (dvd_of_line hCK h) h5 h6
  rcases lt_or_ge (3 * C) n with c1 | c1
  · rcases lt_or_ge (3 * K) n with k1 | k1
    · exact tableOne ha hb hK hC (by omega) (by omega) (by omega) (by omega)
    · by_cases k2 : 3 * K = 1 * n + 0
      · have := line' k2 (by omega) (by omega); omega
      by_cases k3 : 3 * K = 1 * n + 1
      · have := line' k3 (by omega) (by omega); omega
      by_cases k4 : 3 * K = n + 2
      · exact swap (tableThree hb ha hC hK (by omega) (by omega) (by omega) (by omega))
      · exact tableTwo ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases c2 : 3 * C = 1 * n + 0
  · have := line c2 (by omega) (by omega); omega
  by_cases c3 : 3 * C = 1 * n + 1
  · have := line c3 (by omega) (by omega); omega
  rcases le_or_gt (5 * C) (2 * n) with c4 | c4
  · exact tableThree ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases c5 : 5 * C = 2 * n + 1
  · have := line c5 (by omega) (by omega)
    exact swap (tableTwo hb ha hC hK (by omega) (by omega) (by omega) (by omega))
  rcases lt_or_ge (2 * C) n with c6 | c6
  · exact tableFour ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases c7 : 2 * C = 1 * n + 0
  · have := line c7 (by omega) (by omega); omega
  by_cases c8 : 2 * C = 1 * n + 1
  · have := line c8 (by omega) (by omega); omega
  rcases le_or_gt (5 * C) (3 * n) with c9 | c9
  · exact tableFive ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases d1 : 5 * C = 3 * n + 1
  · have := line d1 (by omega) (by omega)
    exact hneg (tableNine hb.neg ha hK' hC' (by omega) (by omega) (by omega) (by omega))
  rcases lt_or_ge (3 * C) (2 * n) with d2 | d2
  · exact tableSix ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases d3 : 3 * C = 2 * n + 0
  · have := line d3 (by omega) (by omega); omega
  by_cases d4 : 3 * C = 2 * n + 1
  · have := line d4 (by omega) (by omega); omega
  rcases le_or_gt (4 * C) (3 * n) with d5 | d5
  · exact tableSeven ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases d6 : 4 * C = 3 * n + 1
  · have := line d6 (by omega) (by omega); omega
  by_cases d7 : 4 * C = 3 * n + 2
  · have := line d7 (by omega) (by omega); omega
  by_cases d8 : 4 * C = 3 * n + 3
  · have := line d8 (by omega) (by omega)
    exact hneg (tableSix hb.neg ha hK' hC' (by omega) (by omega) (by omega) (by omega))
  rcases le_or_gt (4 * K + 3) n with k1 | k1
  · exact tableEight ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases k2 : 4 * K = 1 * n + -2
  · have := line' k2 (by omega) (by omega); omega
  by_cases k3 : 4 * K = 1 * n + -1
  · have := line' k3 (by omega) (by omega); omega
  by_cases k4 : 3 * K = 1 * n + -1
  · have := line' k4 (by omega) (by omega); omega
  by_cases k5 : 3 * K = 1 * n + 0
  · have := line' k5 (by omega) (by omega); omega
  by_cases k6 : 3 * K = 1 * n + 1
  · have := line' k6 (by omega) (by omega); omega
  by_cases k7 : 3 * K = 1 * n + 2
  · have := line' k7 (by omega) (by omega); omega
  by_cases k8 : 3 * K = 1 * n + 3
  · have := line' k8 (by omega) (by omega); omega
  by_cases k9 : 2 * K = 1 * n + -1
  · have := line' k9 (by omega) (by omega); omega
  by_cases e0 : 2 * K = 1 * n + -2
  · have := line' e0 (by omega) (by omega); omega
  rcases lt_or_ge (3 * K) n with e1 | e1
  · exact hneg (tableSeven hb.neg ha hK' hC' (by omega) (by omega) (by omega) (by omega))
  · exact tableNine ha hb hK hC (by omega) (by omega) (by omega) (by omega)
end SimpleGraph
end
section
namespace SimpleGraph
section Route
variable {V : Type*} {G : SimpleGraph V}
def Route (G : SimpleGraph V) (u v : V) (m : ℕ) (S : Set V) : Prop :=
  ∃ p : G.Walk u v, p.length + 1 = m ∧ ∀ x ∈ S, x ∈ p.support
theorem Route.single (u : V) : Route G u u 1 {u} := ⟨.nil, rfl, by simp⟩
theorem Route.symm {u v : V} {m : ℕ} {S : Set V} (h : Route G u v m S) : Route G v u m S := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p.reverse, by simpa using h1, fun x hx => by simpa using h2 x hx⟩
theorem Route.join {u v w x : V} {m m' : ℕ} {S S' : Set V} (h : Route G u v m S) (hvw : G.Adj v w)
    (h' : Route G w x m' S') : Route G u x (m + m') (S ∪ S') := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'
  refine ⟨p.append (.cons hvw p'), by simp only [Walk.length_append, Walk.length_cons]; omega, fun y hy => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
  exact hy.elim (fun h => .inl (h2 y h)) fun h => .inr (.inr (h2' y h))
theorem Route.isHamiltonian [Fintype V] [DecidableEq V] {u v : V} {S : Set V} (h : Route G u v (Fintype.card V) S)
    (hS : ∀ x, x ∈ S)
    (huv : G.Adj v u) (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  obtain ⟨p, h1, h2⟩ := h
  have hp : p.IsHamiltonian := Walk.isHamiltonian_iff_support_get_bijective.2
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun x => List.mem_iff_get.1 (h2 x (hS x)), by simp [h1]⟩)
  exact hp.isHamiltonian_of_adj huv.symm (by omega)
theorem Route.ofList {P : Type*} (φ : P → V) {R : P → P → Prop} (hR : ∀ x y, R x y → G.Adj (φ x) (φ y)) (x : P)
    (l : List P) (h : (x :: l).IsChain R) :
    Route G (φ x) (φ (l.getLastD x)) (l.length + 1) {v | ∃ y ∈ x :: l, φ y = v} := by
  have hc : ((x :: l).map φ).IsChain G.Adj := (List.isChain_map φ).2 (h.imp hR)
  have he : ((x :: l).map φ).getLast (by simp) = φ (l.getLastD x) := by
    rw [List.getLast_map, List.getLast_eq_getLastD]
  refine ⟨(Walk.ofSupport _ (by simp) hc).copy (by simp) he, by simp, fun v hv => ?_⟩
  rw [Walk.support_copy, Walk.support_ofSupport]
  exact List.mem_map.2 hv
end Route
def Step (k : ℤ) (x y : Bool × ℤ) : Prop :=
  (x.1 ≠ y.1 ∧ x.2 = y.2) ∨
    x.1 = y.1 ∧ (y.2 = x.2 + (bif x.1 then k else 1) ∨ x.2 = y.2 + (bif x.1 then k else 1))
instance (k : ℤ) (x y : Bool × ℤ) : Decidable (Step k x y) := by unfold Step; infer_instance
def up (w : ℤ) (x : Bool × ℤ) : Bool × ℤ := (x.1, x.2 + w)
theorem Step.up {k : ℤ} {x y : Bool × ℤ} (h : Step k x y) (w : ℤ) : Step k (up w x) (up w y) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, by simp [SimpleGraph.up, h2]⟩
  · refine .inr ⟨h1, ?_⟩
    simp only [SimpleGraph.up]
    omega
variable {n : ℕ}
def place (a : ZMod n) (x : Bool × ℤ) : ZMod n ⊕ ZMod n := bif x.1 then .inr (x.2 * a) else .inl (x.2 * a)
theorem place_up (a : ZMod n) (w : ℤ) (x : Bool × ℤ) : place a (up (w * n) x) = place a x := by
  simp [place, up]
theorem place_adj [NeZero n] {a b : ZMod n} (ha : IsUnit a) {k : ℤ} (hb : b = k * a) (h1 : 0 < k) (h2 : k < n)
    (hn : 2 ≤ n) (x y : Bool × ℤ) (h : Step k x y) : (bicirculant {a} {0} {b}).Adj (place a x) (place a y) := by
  have ne : ∀ d : ℤ, 0 < d → d < n → (d : ZMod n) * a ≠ 0 := fun d h3 h4 h5 => by
    rw [ha.mul_left_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
    exact absurd (Int.le_of_dvd h3 h5) (by omega)
  obtain ⟨s, z⟩ := x
  obtain ⟨t, y⟩ := y
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain rfl : z = y := h4
    cases s <;> cases t
    · exact absurd rfl h3
    · change (z : ZMod n) * a - z * a = 0; ring
    · change (z : ZMod n) * a - z * a = 0; ring
    · exact absurd rfl h3
  · obtain rfl : s = t := h3
    cases s
    · have := ne 1 one_pos (by omega)
      change (z : ZMod n) * a ≠ y * a ∧ ((y : ZMod n) * a - z * a = a ∨ (z : ZMod n) * a - y * a = a)
      rcases h4 with h4 | h4 <;> simp only [Bool.cond_false] at h4 <;> subst h4 <;> push_cast at this ⊢
      · exact ⟨fun h => this (by linear_combination -h), .inl (by ring)⟩
      · exact ⟨fun h => this (by linear_combination h), .inr (by ring)⟩
    · have := ne k h1 h2
      change (z : ZMod n) * a ≠ y * a ∧ ((y : ZMod n) * a - z * a = b ∨ (z : ZMod n) * a - y * a = b)
      rcases h4 with h4 | h4 <;> simp only [Bool.cond_true] at h4 <;> subst h4 hb <;> push_cast at this ⊢
      · exact ⟨fun h => this (by linear_combination -h), .inl (by ring)⟩
      · exact ⟨fun h => this (by linear_combination h), .inr (by ring)⟩
theorem exists_place [NeZero n] {a : ZMod n} (ha : IsUnit a) (A : ℤ) (v : ZMod n ⊕ ZMod n) :
    ∃ s y, A ≤ y ∧ y < A + n ∧ place a (s, y) = v := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have key : ∀ x : ZMod n, ∃ y : ℤ, A ≤ y ∧ y < A + n ∧ (y : ZMod n) * a = x := fun x => by
    obtain ⟨u, rfl⟩ := ha
    refine ⟨A + (((x * (u⁻¹ : (ZMod n)ˣ)).val : ℤ) - A) % n, ?_, ?_, ?_⟩
    · have := Int.emod_nonneg (((x * (u⁻¹ : (ZMod n)ˣ)).val : ℤ) - A) hn.ne'; omega
    · have := Int.emod_lt_of_pos (((x * (u⁻¹ : (ZMod n)ˣ)).val : ℤ) - A) hn; omega
    · rw [Int.emod_def]
      push_cast
      rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
      linear_combination x * Units.inv_mul u
  rcases v with x | x <;> obtain ⟨y, h1, h2, rfl⟩ := key x
  · exact ⟨false, y, h1, h2, rfl⟩
  · exact ⟨true, y, h1, h2, rfl⟩
theorem isHamiltonian_of_list [NeZero n] {a b : ZMod n} (ha : IsUnit a) {k : ℤ} (hb : b = k * a) (w : ℤ)
    (x : Bool × ℤ) (l : List (Bool × ℤ)) (h : 0 < k ∧ k < n ∧ 2 ≤ n ∧ l.length + 1 = 2 * n ∧ (x :: l).IsChain (Step k) ∧
      Step k (l.getLastD x) (up (w * n) x) ∧
      ∀ s : Bool, ∀ y < n, ∃ z ∈ x :: l, z.1 = s ∧ z.2 % n = y) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hadj := place_adj ha hb h1 h2 h3
  have hc : Fintype.card (ZMod n ⊕ ZMod n) = l.length + 1 := by rw [Fintype.card_sum, ZMod.card]; omega
  have h8 := Route.ofList (place a) hadj x l h5
  rw [← hc] at h8
  refine h8.isHamiltonian (fun v => ?_) (by have := hadj _ _ h6; rwa [place_up] at this) (by rw [hc]; omega)
  obtain ⟨s, y, h9, h10, rfl⟩ := exists_place ha 0 v
  obtain ⟨z, hz, rfl, h12⟩ := h7 s y.toNat (by omega)
  refine ⟨z, hz, ?_⟩
  have h13 : z = up (z.2 / n * n) (z.1, y) := by
    have := Int.emod_add_mul_ediv z.2 n
    ext
    · rfl
    · simp only [up]; rw [mul_comm (z.2 / (n : ℤ))]; omega
  exact (congrArg (place a) h13).trans (place_up a _ _)
structure Strand where
  back : Bool
  first : Bool × ℤ
  rest : List (Bool × ℤ)
  tail : List (Bool × ℤ)
namespace Strand
def last (T : Strand) : Bool × ℤ := T.rest.getLastD T.first
def start (L g : ℤ) (T : Strand) : Bool × ℤ := bif T.back then up (-L - g) T.last else T.first
def stop (L g : ℤ) (T : Strand) : Bool × ℤ := bif T.back then T.first else up (-L - g) T.last
def finish (L g : ℤ) (T : Strand) : Bool × ℤ := T.tail.getLastD (T.stop L g)
def Good (k L g : ℤ) (T : Strand) : Prop :=
  (T.first :: T.rest).IsChain (Step k) ∧ Step k T.last (up L T.first) ∧ (T.stop L g :: T.tail).IsChain (Step k)
instance (k L g : ℤ) (T : Strand) : Decidable (T.Good k L g) := by unfold Good; infer_instance
def body (a : ZMod n) (L : ℤ) (q : ℕ) (T : Strand) : Set (ZMod n ⊕ ZMod n) :=
  {v | ∃ y ∈ T.first :: T.rest, ∃ j < q, place a (up (j * L) y) = v}
theorem route_body [NeZero n] {a b : ZMod n} {k L g : ℤ}
    (hadj : ∀ x y, Step k x y → (bicirculant {a} {0} {b}).Adj (place a x) (place a y)) {T : Strand} (hT : T.Good k L g)
    (q : ℕ) : Route (bicirculant {a} {0} {b}) (place a T.first) (place a (up (q * L) T.last))
      ((q + 1) * (T.rest.length + 1)) (T.body a L (q + 1)) := by
  have one : ∀ j : ℕ, Route (bicirculant {a} {0} {b}) (place a (up (j * L) T.first)) (place a (up (j * L) T.last))
      (T.rest.length + 1) {v | ∃ y ∈ T.first :: T.rest, place a (up (j * L) y) = v} := fun j =>
    Route.ofList (fun x => place a (up (j * L) x)) (fun x y h => hadj _ _ (h.up _)) T.first T.rest hT.1
  induction q with
  | zero =>
    obtain ⟨p, h1, h2⟩ := one 0
    have h0 : ∀ x : Bool × ℤ, up ((0 : ℕ) * L) x = x := fun x => by simp [up]
    rw [h0] at p
    have h3 := one 0
    rw [h0 T.first] at h3
    obtain ⟨p, h1, h2⟩ := h3
    refine ⟨p, by omega, ?_⟩
    rintro _ ⟨y, hy, j, hj, rfl⟩
    obtain rfl : j = 0 := by omega
    exact h2 _ ⟨y, hy, rfl⟩
  | succ q ih =>
    have h1 : Step k (up (q * L) T.last) (up ((q + 1 : ℕ) * L) T.first) := by
      have := hT.2.1.up (q * L)
      have h2 : up ((q + 1 : ℕ) * L) T.first = up (q * L) (up L T.first) := by
        simp only [up]; push_cast; ring_nf
      rwa [h2]
    obtain ⟨p, h2, h3⟩ := ih.join (hadj _ _ h1) (one (q + 1))
    refine ⟨p, by rw [h2]; ring, ?_⟩
    rintro _ ⟨y, hy, j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact h3 _ (.inl ⟨y, hy, j, h, rfl⟩)
    · exact h3 _ (.inr ⟨y, hy, rfl⟩)
def tailSet (a : ZMod n) (T : Strand) : Set (ZMod n ⊕ ZMod n) := {v | ∃ y ∈ T.tail, place a y = v}
theorem route [NeZero n] {a b : ZMod n} {k L g : ℤ}
    (hadj : ∀ x y, Step k x y → (bicirculant {a} {0} {b}).Adj (place a x) (place a y)) {T : Strand} (hT : T.Good k L g)
    {q : ℕ} (hq : 0 < q) (hn : (n : ℤ) = q * L + g) :
    Route (bicirculant {a} {0} {b}) (place a (T.start L g)) (place a (T.finish L g))
      (q * (T.rest.length + 1) + T.tail.length) (T.body a L q ∪ T.tailSet a) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have h1 := route_body hadj hT q
  have h2 : place a (up (q * L) T.last) = place a (up (-L - g) T.last) := by
    have h3 : up (q * L) T.last = up (1 * n) (up (-L - g) T.last) := by
      simp only [up, hn]; push_cast; ring_nf
    rw [h3, place_up]
  rw [h2] at h1
  have h3 : Route (bicirculant {a} {0} {b}) (place a (T.start L g)) (place a (T.stop L g))
      ((q + 1) * (T.rest.length + 1)) (T.body a L (q + 1)) := by
    unfold start stop
    cases T.back
    · exact h1
    · exact h1.symm
  have h4 := hT.2.2
  unfold finish tailSet
  cases ht : T.tail with
  | nil =>
    obtain ⟨p, h5, h6⟩ := h3
    exact ⟨p, h5, fun x hx => hx.elim (h6 x) (by simp)⟩
  | cons y l =>
    rw [ht, List.isChain_cons_cons] at h4
    rw [List.getLastD_cons, List.length_cons]
    exact h3.join (hadj _ _ h4.1) (Route.ofList (place a) hadj y l h4.2)
end Strand
theorem route_strands [NeZero n] {a b : ZMod n} {k L g : ℤ}
    (hadj : ∀ x y, Step k x y → (bicirculant {a} {0} {b}).Adj (place a x) (place a y))
    {q : ℕ} (hq : 0 < q) (hn : (n : ℤ) = q * L + g) (T : Strand) (l : List Strand) (h : ∀ U ∈ T :: l, U.Good k L g)
    (h' : (T :: l).IsChain fun U U' => Step k (U.finish L g) (U'.start L g)) :
    Route (bicirculant {a} {0} {b}) (place a (T.start L g)) (place a ((l.getLastD T).finish L g))
      (q * ((T :: l).map fun U => U.rest.length + 1).sum + ((T :: l).map fun U => U.tail.length).sum)
      {v | ∃ U ∈ T :: l, v ∈ U.body a L q ∪ U.tailSet a} := by
  induction l generalizing T with
  | nil =>
    obtain ⟨p, h1, h2⟩ := T.route hadj (h T (by simp)) hq hn
    refine ⟨p, h1.trans (by simp), ?_⟩
    rintro v ⟨U, hU, hv⟩
    rw [List.mem_singleton.1 hU] at hv
    exact h2 v hv
  | cons U l ih =>
    rw [List.isChain_cons_cons] at h'
    obtain ⟨p, h1, h2⟩ := (T.route hadj (h T (by simp)) hq hn).join (hadj _ _ h'.1)
      (ih U (fun U' hU' => h U' (List.mem_cons_of_mem _ hU')) h'.2)
    rw [List.getLastD_cons]
    refine ⟨p, by rw [h1]; simp only [List.map_cons, List.sum_cons]; ring, ?_⟩
    rintro v ⟨U', hU', hv⟩
    rcases List.mem_cons.1 hU' with rfl | hU'
    · exact h2 v (.inl hv)
    · exact h2 v (.inr ⟨U', hU', hv⟩)
def StrandsGood (k : ℤ) (L g A B Q : ℕ) (T : Strand) (l : List Strand) : Prop :=
  (∀ U ∈ T :: l, U.Good k L g) ∧ ((T :: l).IsChain fun U U' => Step k (U.finish L g) (U'.start L g)) ∧
  Step k ((l.getLastD T).finish L g) (T.start L g) ∧
  ((T :: l).map fun U => U.rest.length + 1).sum = 2 * L ∧ ((T :: l).map fun U => U.tail.length).sum = 2 * g ∧
  (∀ U ∈ T :: l, ∀ y ∈ U.first :: U.rest, y.2 ≤ B ∧ (g : ℤ) ≤ A + y.2) ∧
  (∀ s : Bool, ∀ r < L, ∃ U ∈ T :: l, ∃ y ∈ U.first :: U.rest, y.1 = s ∧ y.2 % L = r) ∧
  ∀ s : Bool, ∀ i < A + B, (∃ U ∈ T :: l, (s, (i : ℤ) - A) ∈ U.tail) ∨
    ∃ U ∈ T :: l, ∃ y ∈ U.first :: U.rest, y.1 = s ∧
      ∃ j < Q, y.2 + j * L = (i : ℤ) - A ∨ y.2 - (j + 1) * L - g = (i : ℤ) - A
instance (k : ℤ) (L g A B Q : ℕ) (T : Strand) (l : List Strand) : Decidable (StrandsGood k L g A B Q T l) := by
  unfold StrandsGood
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
    (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)))))) <;> infer_instance
theorem isHamiltonian_of_strands [NeZero n] {a b : ZMod n} (ha : IsUnit a) {k : ℤ} (hb : b = k * a) (h1 : 0 < k)
    (h2 : k < n) (h3 : 2 ≤ n) {L g A B Q : ℕ} (T : Strand) (l : List Strand) (h : StrandsGood k L g A B Q T l)
        (hL : 0 < L)
    {q : ℕ} (hq : 0 < q) (hQ : Q ≤ q) (hn : n = q * L + g) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  have hadj := place_adj ha hb h1 h2 h3
  have hn' : (n : ℤ) = q * L + g := by exact_mod_cast hn
  have h4 := route_strands (L := L) (g := g) hadj hq hn' T l c1 c2
  have hc : Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by rw [Fintype.card_sum, ZMod.card]; omega
  rw [c4, c5, show q * (2 * L) + 2 * g = Fintype.card (ZMod n ⊕ ZMod n) by rw [hc, hn]; ring] at h4
  refine h4.isHamiltonian (fun v => ?_) (hadj _ _ c3) (by omega)
  obtain ⟨s, y, h5, h6, rfl⟩ := exists_place ha (-A) v
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  rcases lt_or_ge y B with h7 | h7
  · have h8 : (((y + A).toNat : ℕ) : ℤ) - A = y := by omega
    rcases c8 s (y + A).toNat (by omega) with ⟨U, hU, h9⟩ | ⟨U, hU, x, hx, rfl, j, hj, h9⟩
    · rw [h8] at h9
      exact ⟨U, hU, .inr ⟨_, h9, rfl⟩⟩
    · rw [h8] at h9
      rcases h9 with h9 | h9
      · exact ⟨U, hU, .inl ⟨x, hx, j, by omega, by rw [← h9]; rfl⟩⟩
      · refine ⟨U, hU, .inl ⟨x, hx, q - (j + 1), by omega, ?_⟩⟩
        have h10 : up ((q - (j + 1) : ℕ) * L) x = up (1 * n) (x.1, y) := by
          rw [Nat.cast_sub (by omega)]
          simp only [up, hn', ← h9]
          push_cast
          ring_nf
        rw [h10, place_up]
  · obtain ⟨U, hU, x, hx, rfl, h9⟩ := c7 s (y % L).toNat (by have := Int.emod_lt_of_pos y hL'; omega)
    have h10 := Int.emod_nonneg y hL'.ne'
    obtain ⟨h11, h12⟩ := c6 U hU x hx
    obtain ⟨j, hj⟩ : (L : ℤ) ∣ y - x.2 := (Int.ModEq.dvd (show x.2 % L = y % L by omega))
    have h13 : 0 ≤ j := by nlinarith
    have h14 : j < q := by nlinarith
    refine ⟨U, hU, .inl ⟨x, hx, j.toNat, by omega, ?_⟩⟩
    have h15 : up ((j.toNat : ℕ) * L) x = (x.1, y) := by
      have : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg h13
      simp only [up, this]
      ext
      · rfl
      · simp only; linarith [mul_comm (L : ℤ) j]
    rw [h15]
end SimpleGraph
end
section
namespace SimpleGraph
variable {n : ℕ} {a b : ZMod n}
private def moves (k : ℤ) : ℕ → ℕ → Bool × ℤ → List (Bool × ℤ)
  | 0, _, _ => []
  | m + 1, c, x =>
    let y : Bool × ℤ := match c % 3 with
      | 0 => (!x.1, x.2)
      | 1 => (x.1, x.2 + bif x.1 then k else 1)
      | _ => (x.1, x.2 - bif x.1 then k else 1)
    y :: moves k m (c / 3) y
private def smallCycles : List (ℕ × ℕ × ℤ × ℕ) :=
  [(3, 1, 0, 660), (4, 1, 1, 2460), (5, 1, 0, 58440), (6, 1, 1, 199290), (6, 2, 1, 514767), (7, 1, 0, 4777500),
   (7, 2, 0, 2199936), (7, 3, 0, 4319112), (8, 1, 1, 16142520), (8, 2, 1, 16319694), (8, 3, 1, 30670788),
   (9, 1, 0, 387371280), (9, 2, 2, 178809456), (9, 3, 0, 168197160), (9, 4, 2, 351232860), (10, 1, 1, 1307544150),
   (10, 2, 1, 1348347036), (10, 3, 2, 1307544150), (10, 4, 0, 1668069642), (11, 1, 0, 31380616740),
   (11, 3, 0, 14387862360), (11, 4, 2, 22433254104), (12, 1, 1, 105911076180), (12, 2, 1, 107073514821),
   (12, 3, 1, 116371449066), (12, 4, 3, 202799861526), (12, 5, -1, 216686238213), (13, 1, 0, 2541861842520),
   (13, 2, 0, 1173163325016), (13, 3, 0, 2295634411200), (13, 4, 0, 1953148900296), (13, 5, 0, 2514475603920),
   (13, 6, 0, 2304426343656), (14, 1, 1, 8578797170610), (14, 2, 1, 8846504905683), (14, 3, 2, 8578797170610),
   (14, 4, 1, 16420397139813), (14, 5, 3, 8578797170610), (14, 6, -2, 11007691192074), (15, 1, 0, 205891096222380),
   (15, 2, 2, 95026676351376), (15, 3, 0, 95177770079826), (15, 4, 1, 148194448459725), (15, 5, 0, 89388717056436),
   (15, 6, -2, 159921939167868), (15, 7, 4, 186659542833060), (16, 1, 1, 694882570819440),
   (16, 2, 1, 702509330743068), (16, 3, 1, 874800779230560), (16, 4, 2, 1324724109863682),
   (16, 5, 3, 694882570819440), (16, 6, 3, 1312650124633308), (16, 7, 2, 1330045886930646),
   (17, 1, 0, 16677181376816160), (17, 3, 0, 7649576613781968), (17, 4, 2, 6889436617174284),
   (17, 5, 0, 11935885114459542), (17, 6, 2, 11922170633247072), (17, 7, 0, 11935885114459542),
   (18, 1, 1, 56285488236374670), (18, 2, 1, 58041918686188650), (18, 3, 2, 56285488236374670),
   (18, 4, 0, 106338321332629302), (18, 5, 2, 108190258669949151), (18, 6, 1, 146212632457335309),
   (18, 7, 1, 106318976659799385), (18, 8, -4, 72262696650424842), (19, 1, 0, 1350851714767338420),
   (19, 2, 0, 623470019518168176), (19, 3, 0, 619621234275745992), (19, 4, 2, 965678026195852932),
   (19, 5, 2, 972663968380166958), (19, 6, 4, 971277761394245784), (19, 7, 0, 1349234352311932632),
   (19, 8, 0, 1312657997050384032), (19, 9, 0, 1224673251446746632), (20, 1, 1, 4559124547146348300),
   (20, 2, 1, 4609163719005271635), (20, 3, 1, 5739569258904019020), (20, 4, 2, 8728575130873210908),
   (20, 5, 1, 8611749837038155467), (20, 6, 3, 8612297467719138435), (20, 7, 2, 8611699691100171180),
   (20, 8, 2, 8729815673768889684), (20, 9, 3, 8726431064151973053), (21, 1, 0, 109418989105361476200),
   (21, 2, 2, 50501071906851858096), (21, 3, 0, 50188048383756243360), (21, 4, 0, 78538227989079745344),
   (21, 5, 0, 45166838764436268672), (21, 6, 1, 78695395130205858369), (21, 7, 0, 47504938417021267680),
   (21, 8, 5, 79021993841448619836), (21, 9, 0, 78014295069813563844), (21, 10, 6, 99198534102744721260),
   (22, 1, 1, 369289088318854212330), (22, 2, 1, 380813028500083735137), (22, 3, 2, 369289088318854212330),
   (22, 4, 2, 704008995594743170218), (22, 5, 3, 369289088318854212330), (22, 6, 0, 707117883774759402978),
   (22, 7, 4, 369289088318854212330), (22, 8, 0, 702109193135065097538), (22, 9, 2, 704015574492027434943),
   (22, 10, 0, 473020000749388183242), (23, 1, 0, 8862938119417143148860), (23, 3, 0, 4065298657300279628040),
   (23, 4, 0, 6379695343699020224526), (23, 5, 0, 6343218796342052624538), (23, 6, 0, 6361573548301178192922),
   (23, 7, 0, 6319171555547448104688), (23, 8, 2, 6335943222426862834344), (23, 9, 0, 6361606793829932638050),
   (23, 10, 0, 6335813509563702071568), (24, 4, 0, 57024512305139553419910)]
private def SmallGood (e : ℕ × ℕ × ℤ × ℕ) : Prop :=
  let l := moves e.2.1 (2 * e.1 - 1) e.2.2.2 (false, 0)
  (0 : ℤ) < e.2.1 ∧ (e.2.1 : ℤ) < e.1 ∧ 2 ≤ e.1 ∧ l.length + 1 = 2 * e.1 ∧ ((false, 0) :: l).IsChain (Step e.2.1) ∧
    Step e.2.1 (l.getLastD (false, 0)) (up (e.2.2.1 * e.1) (false, 0)) ∧
      ∀ s : Bool, ∀ y < e.1, ∃ z ∈ (false, 0) :: l, z.1 = s ∧ z.2 % e.1 = y
private instance (e : ℕ × ℕ × ℤ × ℕ) : Decidable (SmallGood e) := by unfold SmallGood; infer_instance
private theorem smallCycles_good : ∀ e ∈ smallCycles, SmallGood e := by decide +kernel
private theorem smallCycles_all : ∀ n < 24, ∀ k < 12,
    (0 < k ∧ 2 * k < n ∧ ¬ (n % 6 = 5 ∧ (k = 2 ∨ 2 * k + 1 = n))) → ∃ e ∈ smallCycles, e.1 = n ∧ e.2.1 = k := by
        decide +kernel
private theorem small_of_mem [NeZero n] (ha : IsUnit a) {k : ℕ} (hb : b = (k : ℤ) * a)
    (h : ∃ e ∈ smallCycles, e.1 = n ∧ e.2.1 = k) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨⟨n', k', w, c⟩, he, h1, h2⟩ := h
  obtain rfl : n' = n := h1
  obtain rfl : k' = k := h2
  exact isHamiltonian_of_list ha hb w _ _ (smallCycles_good _ he)
private theorem step1_0 [NeZero n] (ha : IsUnit a) (hb : b = (1 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 1 + 0) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 1) (g := 0) (A := 0) (B := 1) (Q := 1)
    ⟨false, (false, 0), [], []⟩ [⟨true, (true, 0), [], []⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step2_0 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 0) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 0) (A := 0) (B := 9) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 2), (true, 4), (false, 4), (false, 5), (true, 5), (true, 7), (true, 9),
      (false, 9), (false, 8), (false, 7)], []⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step2_7 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 7) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 7) (A := 7) (B := 7) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 2), (true, 4), (false, 4), (false, 5)], [(false, -7), (true, -7),
      (true, -5), (false, -5), (false, -6)]⟩
    [⟨true, (false, 1), [(false, 2), (false, 3), (true, 3), (true, 5), (true, 7)], [(true, 1), (true, -1),
      (true, -3), (false, -3), (false, -4), (true, -4), (true, -2), (false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step2_2 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 6 + 2) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 2) (A := 2) (B := 5) (Q := 1)
    ⟨false, (false, 0), [(false, 1), (false, 2), (false, 3), (false, 4), (false, 5)], []⟩
    [⟨true, (true, 1), [(true, 3), (true, 5)], [(true, -1), (false, -1), (false, -2), (true, -2)]⟩, ⟨true,
      (true, 0), [(true, 2), (true, 4)], []⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step2_3 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 3) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 3) (A := 3) (B := 7) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 2), (true, 4), (false, 4), (false, 5)], [(false, -3), (true, -3),
      (true, -1), (true, 1)]⟩
    [⟨false, (false, 1), [(false, 2), (false, 3), (true, 3), (true, 5), (true, 7)], [(false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step2_4 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 6 + 4) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 4) (A := 4) (B := 5) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 2), (true, 4), (false, 4), (false, 3), (false, 2), (false, 1), (true, 1),
      (true, 3), (true, 5), (false, 5)], [(false, -4), (true, -4), (true, -2), (false, -2), (false, -3), (true, -3),
      (true, -1), (false, -1)]⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step3_0 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 0) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 0) (A := 0) (B := 8) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 4), (true, 4), (true, 7), (false, 7), (false, 8),
      (true, 8), (true, 5), (false, 5)], []⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step3_1 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 6 + 1) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 1) (A := 1) (B := 5) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 2), (false, 1), (true, 1), (true, 4), (false, 4),
      (false, 5)], []⟩
    [⟨true, (true, 2), [(true, 5)], [(true, -1), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step3_2 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 2) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 2) (A := 2) (B := 7) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 2), (true, 2), (true, 5), (false, 5), (false, 4),
      (true, 4), (true, 7), (false, 7)], [(false, -2), (true, -2), (true, 1), (false, 1)]⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step3_9 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 6 + 9) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 9) (A := 9) (B := 5) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 2), (false, 1), (true, 1), (true, 4), (false, 4),
      (false, 5)], []⟩
    [⟨true, (true, 2), [(true, 5)], [(true, -1), (true, -4), (true, -7), (false, -7), (false, -6), (false, -5),
      (false, -4), (false, -3), (true, -3), (true, -6), (true, -9), (false, -9), (false, -8), (true, -8),
      (true, -5), (true, -2), (false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step3_4 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 4) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 4) (A := 4) (B := 7) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 2), (true, 2), (true, 5), (false, 5), (false, 4),
      (true, 4), (true, 7), (false, 7)], [(false, -4), (true, -4), (true, -1), (false, -1), (false, -2), (true, -2),
      (true, 1), (false, 1)]⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step3_11 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 11) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 11) (A := 11) (B := 8) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 4), (false, 5), (true, 5), (true, 8), (false, 8),
      (false, 7)], [(false, -11), (true, -11), (true, -8), (false, -8), (false, -7), (true, -7), (true, -10)]⟩
    [⟨true, (true, 1), [(true, 4)], [(false, 1), (false, 2), (true, 2), (true, -1), (true, -4), (false, -4),
      (false, -3), (true, -3), (true, -6), (false, -6), (false, -5), (true, -5), (true, -2), (false, -2),
      (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step4_16 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 8 + 16) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 16) (A := 16) (B := 10) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 4), (false, 4), (false, 5), (true, 5), (true, 9),
      (false, 9)], [(false, -16), (true, -16), (true, -12), (false, -12), (false, -11), (true, -11), (true, -7),
      (false, -7), (false, -6), (false, -5), (false, -4), (true, -4), (true, -8), (false, -8), (false, -9),
      (false, -10), (true, -10), (true, -6), (true, -2), (true, 2)]⟩
    [⟨false, (false, 2), [(false, 3), (true, 3), (true, 7), (false, 7), (false, 6), (true, 6),
      (true, 10)], [(false, -14), (false, -13), (true, -13), (true, -9), (true, -5), (true, -1), (false, -1),
      (false, -2), (false, -3), (true, -3), (true, 1), (false, 1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step4_9 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 8 + 9) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 9) (A := 10) (B := 9) (Q := 2)
    ⟨false, (false, 0), [(false, -1), (true, -1), (true, 3), (false, 3), (false, 4), (true, 4),
      (true, 8)], [(true, -5), (false, -5), (false, -6), (false, -7), (true, -7), (true, -3), (true, 1)]⟩
    [⟨false, (false, 1), [(false, 2), (true, 2), (true, 6), (false, 6), (false, 5), (true, 5),
      (true, 9)], [(false, -8), (false, -9), (false, -10), (true, -10), (true, -6), (true, -2), (false, -2),
      (false, -3), (false, -4), (true, -4), (true, 0)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step4_2 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 8 + 2) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 2) (A := 2) (B := 7) (Q := 1)
    ⟨false, (false, 0), [(false, 1), (true, 1), (true, 5), (false, 5), (false, 4), (false, 3), (false, 2),
      (true, 2), (true, 6), (false, 6), (false, 7)], []⟩
    [⟨true, (true, 3), [(true, 7)], [(true, -1), (false, -1), (false, -2), (true, -2)]⟩, ⟨true,
      (true, 0), [(true, 4)], []⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step4_3 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 8 + 3) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 3) (A := 4) (B := 9) (Q := 2)
    ⟨false, (false, 0), [(false, -1), (true, -1), (true, 3), (false, 3), (false, 4), (true, 4),
      (true, 8)], [(true, 1)]⟩
    [⟨false, (false, 1), [(false, 2), (true, 2), (true, 6), (false, 6), (false, 5), (true, 5),
      (true, 9)], [(false, -2), (false, -3), (false, -4), (true, -4), (true, 0)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step4_12 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 8 + 12) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 12) (A := 12) (B := 7) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 4), (false, 4), (false, 3), (false, 2), (false, 1), (true, 1), (true, 5),
      (false, 5), (false, 6), (false, 7)], [(false, -12), (true, -12), (true, -8), (true, -4), (false, -4),
      (false, -5), (true, -5), (true, -1)]⟩
    [⟨false, (true, 3), [(true, 7)], [(true, -9), (false, -9), (false, -8), (false, -7), (false, -6), (true, -6),
      (true, -2)]⟩, ⟨false, (true, 2), [(true, 6)], [(true, -10), (false, -10), (false, -11), (true, -11),
      (true, -7), (true, -3), (false, -3), (false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step4_13 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 8 + 13) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 13) (A := 14) (B := 9) (Q := 2)
    ⟨false, (false, 0), [(false, -1), (true, -1), (true, 3), (false, 3), (false, 4), (true, 4),
      (true, 8)], [(true, -9), (true, -5), (false, -5), (false, -4), (false, -3), (false, -2), (true, -2),
      (true, -6), (false, -6), (false, -7), (false, -8), (false, -9), (false, -10), (true, -10), (true, -14),
      (false, -14), (false, -13), (false, -12), (false, -11), (true, -11), (true, -7), (true, -3), (true, 1)]⟩
    [⟨false, (false, 1), [(false, 2), (true, 2), (true, 6), (false, 6), (false, 5), (true, 5),
      (true, 9)], [(true, -8), (true, -4), (true, 0)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
private theorem step4_6 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 8 + 6) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 6) (A := 6) (B := 7) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 4), (false, 4), (false, 3), (false, 2), (false, 1), (true, 1), (true, 5),
      (false, 5), (false, 6), (false, 7)], [(false, -6), (true, -6), (true, -2)]⟩
    [⟨false, (true, 2), [(true, 6)], [(true, -4), (false, -4), (false, -5), (true, -5), (true, -1)]⟩, ⟨false,
      (true, 3), [(true, 7)], [(true, -3), (false, -3), (false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn
theorem isHamiltonian_of_step_le_four [NeZero n] (h24 : 24 ≤ n) (ha : IsUnit a) {k : ℕ} (hb : b = (k : ℤ) * a)
    (h0 : 0 < k)
    (h4 : k ≤ 4) (h2 : k = 2 → n % 6 ≠ 5) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  interval_cases k
  · exact step1_0 ha (by simpa using hb) (q := n) (by omega) (by omega)
  · have hb' : b = (2 : ℤ) * a := by simpa using hb
    have := h2 rfl
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4) with h | h | h | h | h
    · exact step2_0 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step2_7 ha hb' (q := n / 6 - 1) (by omega) (by omega)
    · exact step2_2 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step2_3 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step2_4 ha hb' (q := n / 6) (by omega) (by omega)
  · have hb' : b = (3 : ℤ) * a := by simpa using hb
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h
    · exact step3_0 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step3_1 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step3_2 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step3_9 ha hb' (q := n / 6 - 1) (by omega) (by omega)
    · exact step3_4 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step3_11 ha hb' (q := n / 6 - 1) (by omega) (by omega)
  · have hb' : b = (4 : ℤ) * a := by simpa using hb
    rcases eq_or_ne n 24 with rfl | h24'
    · exact small_of_mem ha hb (by decide +kernel)
    rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
        with
      h | h | h | h | h | h | h | h
    · exact step4_16 ha hb' (q := n / 8 - 2) (by omega) (by omega)
    · exact step4_9 ha hb' (q := n / 8 - 1) (by omega) (by omega)
    · exact step4_2 ha hb' (q := n / 8) (by omega) (by omega)
    · exact step4_3 ha hb' (q := n / 8) (by omega) (by omega)
    · exact step4_12 ha hb' (q := n / 8 - 1) (by omega) (by omega)
    · exact step4_13 ha hb' (q := n / 8 - 1) (by omega) (by omega)
    · exact step4_6 ha hb' (q := n / 8) (by omega) (by omega)
    ·
      obtain ⟨m, rfl⟩ : ∃ m, n = 8 * m + 7 := ⟨n / 8, by omega⟩
      have h1 : ((8 * m + 7 : ℕ) : ZMod (8 * m + 7)) = 0 := ZMod.natCast_self _
      push_cast at h1
      have h3 : a = ((2 * m + 2 : ℤ) : ZMod (8 * m + 7)) * b := by
        rw [hb']; push_cast; linear_combination (-a) * h1
      have hu : IsUnit b := by
        have : IsUnit (((2 * m + 2 : ℤ) : ZMod (8 * m + 7)) * b) := h3 ▸ ha
        exact isUnit_of_mul_isUnit_right this
      exact tableOne ha hu (K := 4) (C := 2 * m + 2) hb' h3 (by omega) (by push_cast; omega) (by omega) (by
          push_cast; omega)
theorem bicirculant_neg_right (a b : ZMod n) : bicirculant {a} {0} {-b} = bicirculant {a} {0} {b} := by
  ext (x | x) (y | y)
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · change x ≠ y ∧ (y - x = -b ∨ x - y = -b) ↔ x ≠ y ∧ (y - x = b ∨ x - y = b)
    rw [← neg_eq_iff_eq_neg, neg_sub, ← neg_eq_iff_eq_neg, neg_sub, or_comm]
theorem exists_natCast_mul [NeZero n] (ha : IsUnit a) (b : ZMod n) :
    ∃ k : ℕ, 2 * k ≤ n ∧ (b = (k : ℤ) * a ∨ b = -((k : ℤ) * a)) := by
  obtain ⟨u, rfl⟩ := ha
  have h1 : ((b * (↑u⁻¹ : ZMod n)).valMinAbs : ZMod n) * u = b := by
    rw [ZMod.coe_valMinAbs, mul_assoc, Units.inv_mul, mul_one]
  have h2 := ZMod.natAbs_valMinAbs_le (b * (↑u⁻¹ : ZMod n))
  refine ⟨(b * (↑u⁻¹ : ZMod n)).valMinAbs.natAbs, by omega, ?_⟩
  rcases Int.natAbs_eq (b * (↑u⁻¹ : ZMod n)).valMinAbs with h | h
  · left; rw [← h, h1]
  · right
    rw [← neg_mul, ← Int.cast_neg, ← h, h1]
private theorem half [NeZero n] {k : ℕ} (hb' : b ≠ -b) (h1 : 2 * k ≤ n) (h2 : b = (k : ℤ) * a ∨ b = -((k : ℤ) * a)) :
    0 < k ∧ 2 * k < n := by
  refine ⟨Nat.pos_of_ne_zero fun h => hb' ?_, lt_of_le_of_ne h1 fun h => hb' ?_⟩
  · subst h
    have : b = 0 := by simpa using h2
    rw [this, neg_zero]
  · have h3 : (2 * (k : ZMod n)) = 0 := by
      exact_mod_cast (congrArg (Nat.cast : ℕ → ZMod n) h).trans (ZMod.natCast_self n)
    rcases h2 with h2 | h2 <;> rw [h2] <;> push_cast
    · linear_combination a * h3
    · linear_combination -a * h3
private theorem sign [NeZero n] {c : ZMod n} (h : b = c ∨ b = -c) (h' : (bicirculant {a} {0} {c}).IsHamiltonian) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  rcases h with rfl | rfl
  · exact h'
  · rwa [bicirculant_neg_right]
theorem isHamiltonian_of_lt [NeZero n] (h24 : n < 24) (ha : IsUnit a) (hb' : b ≠ -b) (hne : ¬ IsExceptional n a b) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨k, hk, hk'⟩ := exists_natCast_mul ha b
  obtain ⟨hk0, hk2⟩ := half hb' hk hk'
  refine sign hk' (small_of_mem ha rfl (smallCycles_all n h24 k (by omega) ⟨hk0, hk2, fun ⟨h5, h6⟩ => hne ⟨h5, ?_⟩⟩))
  rcases h6 with rfl | h6
  · left; simpa [two_nsmul, two_mul] using hk'
  · right
    have h7 : 2 * (k : ZMod n) + 1 = 0 := by
        exact_mod_cast (congrArg (Nat.cast : ℕ → ZMod n) h6).trans (ZMod.natCast_self n)
    rcases hk' with h | h
    · right; rw [h, two_nsmul]; push_cast; linear_combination a * h7
    · left; rw [h, two_nsmul]; push_cast; linear_combination a * h7
theorem isHamiltonian_of_isUnit [NeZero n] (ha : IsUnit a) (hb : IsUnit b) (ha' : a ≠ -a) (hb' : b ≠ -b)
    (hne : ¬ IsExceptional n a b) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have n3 : 3 ≤ n := by
    rcases (by have := NeZero.pos n; omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h
    · exact absurd (Subsingleton.elim _ _) ha'
    · exact absurd (ZMod.neg_eq_self_mod_two a).symm ha'
    · exact h
  have : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨k, hk, hk'⟩ := exists_natCast_mul ha b
  obtain ⟨c, hc, hc'⟩ := exists_natCast_mul hb a
  obtain ⟨hk0, hk2⟩ := half hb' hk hk'
  obtain ⟨hc0, hc2⟩ := half ha' hc hc'
  rcases lt_or_ge n 24 with h24 | h24
  · exact isHamiltonian_of_lt h24 ha hb' hne
  rcases le_or_gt k 4 with k4 | k4
  · refine sign hk' (isHamiltonian_of_step_le_four h24 ha rfl hk0 k4 fun h h5 => hne ⟨h5, .inl ?_⟩)
    subst h; simpa [two_nsmul, two_mul] using hk'
  rcases le_or_gt c 4 with c4 | c4
  · refine isHamiltonian_igraph_swap (by omega)
      (sign hc' (isHamiltonian_of_step_le_four h24 hb rfl hc0 c4 fun h h5 => hne ⟨h5, .inr ?_⟩))
    subst h; simpa [two_nsmul, two_mul] using hc'
  refine sign hk' ?_
  have hbu : IsUnit ((k : ℤ) * a : ZMod n) := by
      rcases hk' with h | h <;> [exact h ▸ hb; exact (IsUnit.neg_iff _).1 (h ▸ hb)]
  obtain ⟨C, hC, hC5, hCn⟩ : ∃ C : ℤ, a = C * ((k : ℤ) * a) ∧ 5 ≤ C ∧ C + 5 ≤ n := by
    have h1 : a = (c : ℤ) * ((k : ℤ) * a) ∨ a = -((c : ℤ) * ((k : ℤ) * a)) := by
      rcases hc' with h | h <;> rcases hk' with h' | h' <;> rw [h'] at h
      · exact .inl h
      · exact .inr (h.trans (by ring))
      · exact .inr h
      · exact .inl (h.trans (by ring))
    rcases h1 with h | h
    · exact ⟨c, h, by omega, by omega⟩
    · refine ⟨n - c, h.trans ?_, by omega, by omega⟩
      push_cast; rw [ZMod.natCast_self]; ring
  refine isHamiltonian_of_coprime h24 ha hbu (K := k) rfl hC ?_ (by omega) (by omega) hC5 hCn
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨u, rfl⟩ := ha
  have h2 : ((k * C - 1 : ℤ) : ZMod n) * u = 0 := by push_cast at hC ⊢; linear_combination -hC
  exact (Units.mul_left_eq_zero u).1 h2
end SimpleGraph
end
section
namespace SimpleGraph
section Strip
variable {V : Type*} {G : SimpleGraph V}
theorem Route.trans {u v w : V} {m m' : ℕ} {S S' : Set V} (h : Route G u v m S) (h' : Route G v w m' S') :
    Route G u w (m + m' - 1) (S ∪ S') := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'
  refine ⟨p.append p', by rw [Walk.length_append]; omega, fun y hy => ?_⟩
  rw [Walk.mem_support_append_iff]
  exact hy.imp (h2 y) (h2' y)
theorem Route.mono {u v : V} {m : ℕ} {S S' : Set V} (h : Route G u v m S) (hS : S' ⊆ S) : Route G u v m S' := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1, fun x hx => h2 x (hS hx)⟩
theorem Route.pos {u v : V} {m : ℕ} {S : Set V} (h : Route G u v m S) : 0 < m := by
  obtain ⟨p, h1, -⟩ := h; omega
theorem Route.isHamiltonian_of_closed [Fintype V] [DecidableEq V] {u : V} {S : Set V}
    (h : Route G u u (Fintype.card V + 1) S) (hS : ∀ x, x ∈ S) (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  obtain ⟨p, h1, h2⟩ := h
  cases p with
  | nil => rw [Walk.length_nil] at h1; omega
  | cons huv q =>
    refine Route.isHamiltonian (S := Set.univ) ⟨q, by rw [Walk.length_cons] at h1; omega,
        fun x _ => ?_⟩ (fun _ => trivial)
      huv h3
    have := h2 x (hS x)
    rw [Walk.support_cons, List.mem_cons] at this
    rcases this with rfl | h
    · exact q.end_mem_support
    · exact h
def ThreeRoutes (G : SimpleGraph V) (u u' v v' w w' : V) (M : ℕ) (S : Set V) : Prop :=
  ∃ m₁ m₂ m₃ S₁ S₂ S₃, Route G u u' m₁ S₁ ∧ Route G v v' m₂ S₂ ∧ Route G w w' m₃ S₃ ∧ m₁ + m₂ + m₃ = M ∧
    S ⊆ S₁ ∪ S₂ ∪ S₃
theorem strip {P : ℕ → ℕ → V} {row : ℕ → Set V} {m : ℕ} (hP : ∀ c < 3, ∀ j, G.Adj (P c j) (P c (j + 1)))
    (hrow : ∀ j, ∀ c < 2, Route G (P c j) (P (c + 1) j) m (row j ∪ {P c j, P (c + 1) j})) (i : ℕ) :
    ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 (4 * i + 1)) (P 0 (4 * i + 1)) (P 1 (4 * i + 1)) ((4 * i + 2) * (m + 1))
      {v | ∃ j < 4 * i + 2, v ∈ row j ∨ ∃ c < 3, P c j = v} ∧
    ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 0 (4 * i + 3)) (P 1 (4 * i + 3)) (P 2 (4 * i + 3)) ((4 * i + 4) * (m + 1))
      {v | ∃ j < 4 * i + 4, v ∈ row j ∨ ∃ c < 3, P c j = v} := by
  have up1 : ∀ l, ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 l) (P 0 l) (P 1 l) ((l + 1) * (m + 1))
      {v | ∃ j < l + 1, v ∈ row j ∨ ∃ c < 3, P c j = v} →
      ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 0 (l + 2)) (P 1 (l + 2)) (P 2 (l + 2)) ((l + 3) * (m + 1))
      {v | ∃ j < l + 3, v ∈ row j ∨ ∃ c < 3, P c j = v} := by
    rintro l ⟨m₁, m₂, m₃, S₁, S₂, S₃, h1, h2, h3, h4, h5⟩
    refine ⟨_, _, _, _, _, _, h1, ((((h2.join (hP 2 (by omega) l) (hrow (l + 1) 1 (by omega)).symm).join
      (hP 1 (by omega) l).symm h3.symm).join (hP 0 (by omega) l) (.single _)).join (hP 0 (by
          omega) (l + 1)) (.single _)),
      hrow (l + 2) 1 (by omega), by
        have h6 : (l + 3) * (m + 1) = (l + 1) * (m + 1) + 2 * m + 2 := by ring
        rw [h6, ← h4]; ring, ?_⟩
    rintro v ⟨j, hj, hv⟩
    rcases (by omega : j < l + 1 ∨ j = l + 1 ∨ j = l + 2) with hj | rfl | rfl
    · rcases h5 ⟨j, hj, hv⟩ with (h | h) | h <;> simp [h]
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
  have up2 : ∀ l, ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 0 l) (P 1 l) (P 2 l) ((l + 1) * (m + 1))
      {v | ∃ j < l + 1, v ∈ row j ∨ ∃ c < 3, P c j = v} →
      ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 (l + 2)) (P 0 (l + 2)) (P 1 (l + 2)) ((l + 3) * (m + 1))
      {v | ∃ j < l + 3, v ∈ row j ∨ ∃ c < 3, P c j = v} := by
    rintro l ⟨m₁, m₂, m₃, S₁, S₂, S₃, h1, h2, h3, h4, h5⟩
    refine ⟨_, _, _, _, _, _, h1, ((((h2.join (hP 0 (by omega) l) (hrow (l + 1) 0 (by omega))).join
      (hP 1 (by omega) l).symm h3).join (hP 2 (by omega) l) (.single _)).join (hP 2 (by omega) (l + 1)) (.single _)),
      hrow (l + 2) 0 (by omega), by
        have h6 : (l + 3) * (m + 1) = (l + 1) * (m + 1) + 2 * m + 2 := by ring
        rw [h6, ← h4]; ring, ?_⟩
    rintro v ⟨j, hj, hv⟩
    rcases (by omega : j < l + 1 ∨ j = l + 1 ∨ j = l + 2) with hj | rfl | rfl
    · rcases h5 ⟨j, hj, hv⟩ with (h | h) | h <;> simp [h]
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
  have h0 : ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 1) (P 0 1) (P 1 1) ((1 + 1) * (m + 1))
      {v | ∃ j < 1 + 1, v ∈ row j ∨ ∃ c < 3, P c j = v} := by
    refine ⟨_, _, _, _, _, _, hrow 0 0 (by omega), (Route.single _).join (hP 2 (by omega) 0) (.single _),
      hrow 1 0 (by omega), by ring, ?_⟩
    rintro v ⟨j, hj, hv⟩
    interval_cases j
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
  have key : ∀ i, ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 (4 * i + 1)) (P 0 (4 * i + 1)) (P 1 (4 * i + 1))
      ((4 * i + 2) * (m + 1)) {v | ∃ j < 4 * i + 2, v ∈ row j ∨ ∃ c < 3, P c j = v} := fun i => by
    induction i with
    | zero => exact h0
    | succ i ih => exact up2 _ (up1 _ ih)
  exact ⟨key i, up1 _ (key i)⟩
end Strip
variable {n : ℕ} {a b : ZMod n}
theorem route_outer (ha : a ≠ 0) (y : ZMod n) (m : ℕ) :
    Route (bicirculant {a} {0} {b}) (.inl y) (.inl (y + m • a)) (m + 1) {v | ∃ i ≤ m, v = .inl (y + i • a)} := by
  induction m with
  | zero =>
    rw [zero_smul, add_zero]
    refine (Route.single _).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    simp [Nat.le_zero.1 hi]
  | succ m ih =>
    have h : (bicirculant {a} {0} {b}).Adj (.inl (y + m • a)) (.inl (y + (m + 1) • a)) := by
      change y + m • a ≠ y + (m + 1) • a ∧ (y + (m + 1) • a - (y + m • a) = a ∨ _)
      refine ⟨fun h => ha ?_, .inl (by rw [succ_nsmul]; abel)⟩
      rw [succ_nsmul] at h; simpa using h
    refine (ih.join h (.single _)).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.le_succ_iff.1 hi with h | rfl
    · exact .inl ⟨i, h, rfl⟩
    · exact .inr rfl
theorem route_inner (hb : b ≠ 0) (y : ZMod n) (m : ℕ) :
    Route (bicirculant {a} {0} {b}) (.inr y) (.inr (y + m • b)) (m + 1) {v | ∃ i ≤ m, v = .inr (y + i • b)} := by
  induction m with
  | zero =>
    rw [zero_smul, add_zero]
    refine (Route.single _).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    simp [Nat.le_zero.1 hi]
  | succ m ih =>
    have h : (bicirculant {a} {0} {b}).Adj (.inr (y + m • b)) (.inr (y + (m + 1) • b)) := by
      change y + m • b ≠ y + (m + 1) • b ∧ (y + (m + 1) • b - (y + m • b) = b ∨ _)
      refine ⟨fun h => hb ?_, .inl (by rw [succ_nsmul]; abel)⟩
      rw [succ_nsmul] at h; simpa using h
    refine (ih.join h (.single _)).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.le_succ_iff.1 hi with h | rfl
    · exact .inl ⟨i, h, rfl⟩
    · exact .inr rfl
theorem adj_inner (hb : b ≠ 0) (y : ZMod n) : (bicirculant {a} {0} {b}).Adj (.inr y) (.inr (y + b)) :=
  ⟨fun h => hb (by simpa using h), .inl (by simp)⟩
theorem adj_spoke (y : ZMod n) : (bicirculant {a} {0} {b}).Adj (.inl y) (.inr y) := sub_self y
theorem route_row [NeZero n] (ha : a ≠ 0) (y : ZMod n) :
    Route (bicirculant {a} {0} {b}) (.inr y) (.inr (y + a)) (addOrderOf a + 2)
      ({v | ∃ i : ℕ, v = .inl (y + i • a)} ∪ {.inr y, .inr (y + a)}) := by
  have hs : 0 < addOrderOf a := addOrderOf_pos a
  have h := route_outer (b := b) ha (y + a) (addOrderOf a - 1)
  have h1 : y + a + (addOrderOf a - 1) • a = y := by
    rw [add_assoc, ← succ_nsmul', Nat.sub_add_cancel hs, addOrderOf_nsmul_eq_zero, add_zero]
  rw [h1] at h
  have h2 := ((Route.single _).join (adj_spoke y).symm h.symm).join (adj_spoke (b := b) (y + a)) (.single _)
  obtain ⟨p, h3, h4⟩ := h2
  refine ⟨p, by omega, ?_⟩
  rintro v (⟨i, rfl⟩ | rfl | rfl)
  · refine h4 _ (.inl (.inr ⟨(i + (addOrderOf a - 1)) % addOrderOf a,
      by have := Nat.mod_lt (i + (addOrderOf a - 1)) hs; omega, ?_⟩))
    rw [mod_addOrderOf_nsmul, add_nsmul, add_assoc, add_comm a, add_assoc, ← succ_nsmul, Nat.sub_add_cancel hs,
      addOrderOf_nsmul_eq_zero, add_zero]
  · exact h4 _ (.inl (.inl rfl))
  · exact h4 _ (.inr rfl)
theorem exists_grid [NeZero n] (hab : AddSubgroup.closure {a, b} = ⊤) (z : ZMod n) :
    ∃ i j : ℕ, j < (AddSubgroup.zmultiples a).index ∧ z = i • a + j • b := by
  set H := AddSubgroup.zmultiples a
  have hz : z ∈ AddSubgroup.closure {a, b} := hab ▸ AddSubgroup.mem_top z
  obtain ⟨x, y, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz
  have hpos : (0 : ℤ) < H.index := by exact_mod_cast Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have h1 : H.index • b ∈ H := AddSubgroup.nsmul_index_mem H b
  have h2 : (x • a + y • b) - (y % H.index).toNat • b ∈ H := by
    have h3 : (x • a + y • b) - (y % H.index).toNat • b = x • a + (y / H.index) • (H.index • b) := by
      rw [← natCast_zsmul _ (y % H.index).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), Int.emod_def,
          sub_smul,
        ← natCast_zsmul b H.index, smul_smul, mul_comm (y / _)]
      abel
    rw [h3]
    exact H.add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples a) x) (AddSubgroup.zsmul_mem _ h1 _)
  obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
  have hs : (0 : ℤ) < addOrderOf a := by exact_mod_cast addOrderOf_pos a
  refine ⟨(i % addOrderOf a).toNat, (y % H.index).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos y hpos
    have := Int.emod_nonneg y hpos.ne'
    omega
  · rw [← natCast_zsmul a, Int.toNat_of_nonneg (Int.emod_nonneg _ hs.ne'), mod_addOrderOf_zsmul, hi]
    abel
theorem addOrderOf_mul_index [NeZero n] (a : ZMod n) : addOrderOf a * (AddSubgroup.zmultiples a).index = n := by
  rw [← Nat.card_zmultiples, AddSubgroup.card_mul_index, Nat.card_zmod]
theorem isHamiltonian_of_even_index [NeZero n] (hb : IsUnit b) (ha : a ≠ -a)
    (ht : Even (AddSubgroup.zmultiples a).index) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  wlog hC : ∃ C : ℕ, 2 * C ≤ n ∧ a = (C : ℤ) * b generalizing a with H
  · obtain ⟨C, h1, h2⟩ := exists_natCast_mul hb a
    have h3 : a = -((C : ℤ) * b) := h2.resolve_left fun h => hC ⟨C, h1, h⟩
    have h4 := H (a := -a) (by rwa [neg_neg, ne_comm]) (by
        rwa [AddSubgroup.zmultiples_neg]) ⟨C, h1, by rw [h3, neg_neg]⟩
    rwa [bicirculant_neg_left] at h4
  obtain ⟨C, hC2, hC⟩ := hC
  have hCb : a = C • b := by rw [hC, nsmul_eq_mul]; push_cast; rfl
  have hnb : n • b = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha (by rw [hCb, smul_zero, neg_zero])
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (by rw [neg_zero])
  have hC0 : 0 < C := Nat.pos_of_ne_zero (by rintro rfl; exact ha0 (by rw [hCb, zero_smul]))
  have hC2' : 2 * C < n := lt_of_le_of_ne hC2 fun h => ha (by
    rw [eq_neg_iff_add_eq_zero, ← two_nsmul, hCb, smul_smul, h, hnb])
  set t := (AddSubgroup.zmultiples a).index with ht'
  have ht0 : 0 < t := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hord : addOrderOf b = n := by
    obtain ⟨u, rfl⟩ := hb
    refine (addOrderOf_eq_iff (NeZero.pos n)).2 ⟨hnb, fun m hm hm0 h => ?_⟩
    rw [nsmul_eq_mul, Units.mul_left_eq_zero, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hm0 h) (by omega)
  have hst := addOrderOf_mul_index a
  rw [← ht'] at hst
  have htC : t ∣ C := by
    have h1 : addOrderOf a = n / n.gcd C := by rw [hCb, addOrderOf_nsmul' b hC0.ne', hord]
    have h2 : n.gcd C * addOrderOf a = n := by rw [h1]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h3 : t = n.gcd C := by
      have := addOrderOf_pos a
      exact Nat.eq_of_mul_eq_mul_left this (by rw [hst, mul_comm, h2])
    rw [h3]; exact Nat.gcd_dvd_right _ _
  have htn : t ∣ n := ⟨addOrderOf a, by rw [mul_comm, hst]⟩
  have hCt : t ≤ C := Nat.le_of_dvd hC0 htC
  have hCn : 2 * C + t ≤ n := by
    have : t ≤ n - 2 * C := Nat.le_of_dvd (by omega) ((Nat.dvd_sub htn (Dvd.dvd.mul_left htC 2)))
    omega
  have hab : AddSubgroup.closure {a, b} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨u, rfl⟩ := hb
    refine AddSubgroup.mem_closure_pair.2 ⟨0, ((z * (↑u⁻¹ : ZMod n)).val : ℤ), ?_⟩
    rw [zero_smul, zero_add, natCast_zsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
  let P : ℕ → ℕ → ZMod n ⊕ ZMod n := fun c j => .inr ((c * C + j) • b)
  let row : ℕ → Set (ZMod n ⊕ ZMod n) := fun j => {v | ∃ i : ℕ, v = .inl (j • b + i • a)}
  have hP : ∀ c < 3, ∀ j, (bicirculant {a} {0} {b}).Adj (P c j) (P c (j + 1)) := fun c _ j => by
    have := adj_inner (a := a) hb0 ((c * C + j) • b)
    rwa [← succ_nsmul] at this
  have hrow : ∀ j, ∀ c < 2, Route (bicirculant {a} {0} {b}) (P c j) (P (c + 1) j) (addOrderOf a + 2)
      (row j ∪ {P c j, P (c + 1) j}) := fun j c _ => by
    have h1 := route_row (b := b) ha0 ((c * C + j) • b)
    have h2 : (c * C + j) • b + a = ((c + 1) * C + j) • b := by
      rw [hCb, ← add_nsmul]; congr 1; ring
    rw [h2] at h1
    refine h1.mono (Set.union_subset_union_left _ ?_)
    rintro _ ⟨i, rfl⟩
    have hs := addOrderOf_pos a
    refine ⟨i + (addOrderOf a - 1) * c, ?_⟩
    have h3 : c • a + ((addOrderOf a - 1) * c) • a = 0 := by
      rw [← add_nsmul, show c + (addOrderOf a - 1) * c = c * addOrderOf a by
        obtain ⟨s, hs'⟩ : ∃ s, addOrderOf a = s + 1 := ⟨addOrderOf a - 1, by omega⟩
        rw [hs']; simp only [Nat.add_sub_cancel]; ring, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
    have h4 : (c * C + j) • b = c • a + j • b := by rw [add_nsmul, mul_nsmul', ← hCb]
    rw [h4, add_nsmul, show c • a + j • b + (i • a + ((addOrderOf a - 1) * c) • a) =
      j • b + i • a + (c • a + ((addOrderOf a - 1) * c) • a) by abel, h3, add_zero]
  have link : ∀ c m, t - 1 + m = C → Route (bicirculant {a} {0} {b}) (P c (t - 1)) (P (c + 1) 0) (m + 1)
      {v | ∃ i ≤ m, v = .inr ((c * C + (t - 1) + i) • b)} := fun c m hm => by
    have h1 := route_inner (a := a) hb0 ((c * C + (t - 1)) • b) m
    simp only [← add_nsmul] at h1
    rwa [show c * C + (t - 1) + m = (c + 1) * C + 0 by rw [← hm]; ring] at h1
  have link2 : Route (bicirculant {a} {0} {b}) (P 2 (t - 1)) (P 0 0) (n - (2 * C + (t - 1)) + 1)
      {v | ∃ i ≤ n - (2 * C + (t - 1)), v = .inr ((2 * C + (t - 1) + i) • b)} := by
    have h1 := route_inner (a := a) hb0 ((2 * C + (t - 1)) • b) (n - (2 * C + (t - 1)))
    simp only [← add_nsmul] at h1
    rw [show 2 * C + (t - 1) + (n - (2 * C + (t - 1))) = n by omega, hnb] at h1
    simpa [P] using h1
  have hc : Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by rw [Fintype.card_sum, ZMod.card]; omega
  have cover : ∀ v : ZMod n ⊕ ZMod n, (∃ j < t, v ∈ row j ∨ ∃ c < 3, P c j = v) ∨
      (∃ c < 2, ∃ i ≤ C - (t - 1), v = .inr ((c * C + (t - 1) + i) • b)) ∨
      ∃ i ≤ n - (2 * C + (t - 1)), v = .inr ((2 * C + (t - 1) + i) • b) := by
    rintro (z | z)
    · obtain ⟨i, j, hj, rfl⟩ := exists_grid hab z
      exact .inl ⟨j, hj, .inl ⟨i, by rw [add_comm]⟩⟩
    · obtain ⟨v, hv, rfl⟩ : ∃ v < n, z = v • b := by
        obtain ⟨u, rfl⟩ := hb
        refine ⟨(z * (↑u⁻¹ : ZMod n)).val, ZMod.val_lt _, ?_⟩
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
      rcases lt_or_ge v C with h1 | h1
      · rcases lt_or_ge v t with h2 | h2
        · exact .inl ⟨v, h2, .inr ⟨0, by omega, by simp [P]⟩⟩
        · exact .inr (.inl ⟨0, by omega, v - (t - 1), by omega, by congr 2; omega⟩)
      rcases lt_or_ge v (2 * C) with h3 | h3
      · rcases lt_or_ge v (C + t) with h2 | h2
        · exact .inl ⟨v - C, by omega, .inr ⟨1, by omega, by change Sum.inr _ = _; congr 2; omega⟩⟩
        · exact .inr (.inl ⟨1, by omega, v - (C + (t - 1)), by omega, by congr 2; omega⟩)
      rcases lt_or_ge v (2 * C + t) with h2 | h2
      · exact .inl ⟨v - 2 * C, by omega, .inr ⟨2, by omega, by change Sum.inr _ = _; congr 2; omega⟩⟩
      · exact .inr (.inr ⟨v - (2 * C + (t - 1)), by omega, by congr 2; omega⟩)
  have l0 := link 0 (C - (t - 1)) (by omega)
  have l1 := link 1 (C - (t - 1)) (by omega)
  have hcount : ∀ m₁ m₂ m₃ : ℕ, 0 < m₁ → 0 < m₂ → 0 < m₃ → m₁ + m₂ + m₃ = t * (addOrderOf a + 2 + 1) →
      m₁ + m₂ + m₃ + (C - (t - 1) + 1) + (C - (t - 1) + 1) + (n - (2 * C + (t - 1)) + 1) - 6 = 2 * n
          := fun _ _ _ _ _ _ h => by
    have h1 : t * (addOrderOf a + 2 + 1) = addOrderOf a * t + 3 * t := by ring
    rw [hst] at h1
    omega
  obtain ⟨k, hk⟩ := ht
  rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
  · obtain ⟨m₁, m₂, m₃, S₁, S₂, S₃, r1, r2, r3, h4, h5⟩ := (strip hP hrow (i - 1)).2
    have e1 : 4 * (i - 1) + 3 = t - 1 := by omega
    have e2 : 4 * (i - 1) + 4 = t := by omega
    rw [e1] at r2 r3
    rw [e2] at h4 h5
    have h6 := hcount _ _ _ r1.pos r2.pos r3.pos h4
    have h7 := ((((r1.symm.trans link2.symm).trans r3.symm).trans l1).trans r2).trans l0
    refine Route.isHamiltonian_of_closed (u := P 1 0) (S := Set.univ) ?_ (fun _ => trivial) (by omega)
    obtain ⟨p, h8, h9⟩ := h7
    refine ⟨p, by omega, fun v _ => ?_⟩
    rcases cover v with h | ⟨c, hc, h⟩ | h
    · rcases h5 h with (h | h) | h <;> exact h9 v (by simp [h])
    · interval_cases c
      · exact h9 v (.inr h)
      · exact h9 v (.inl (.inl (.inr h)))
    · exact h9 v (.inl (.inl (.inl (.inl (.inr h)))))
  · obtain ⟨m₁, m₂, m₃, S₁, S₂, S₃, r1, r2, r3, h4, h5⟩ := (strip hP hrow i).1
    have e1 : 4 * i + 1 = t - 1 := by omega
    have e2 : 4 * i + 2 = t := by omega
    rw [e1] at r2 r3
    rw [e2] at h4 h5
    have h6 := hcount _ _ _ r1.pos r2.pos r3.pos h4
    have h7 := ((((r1.symm.trans link2.symm).trans r2.symm).trans l1.symm).trans r3.symm).trans l0
    refine Route.isHamiltonian_of_closed (u := P 1 0) (S := Set.univ) ?_ (fun _ => trivial) (by omega)
    obtain ⟨p, h8, h9⟩ := h7
    refine ⟨p, by omega, fun v _ => ?_⟩
    rcases cover v with h | ⟨c, hc, h⟩ | h
    · rcases h5 h with (h | h) | h <;> exact h9 v (by simp [h])
    · interval_cases c
      · exact h9 v (.inr h)
      · exact h9 v (.inl (.inl (.inr h)))
    · exact h9 v (.inl (.inl (.inl (.inl (.inr h)))))
end SimpleGraph
end
section
namespace SimpleGraph
theorem isHamiltonian_of_isCycles {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} (hle : H ≤ G)
    (hc : ∀ v, (H.neighborSet v).ncard = 2) {v : V} (hconn : ∀ w, H.Reachable w v) : G.IsHamiltonian := by
  have h1 : H.IsCycles := fun w _ => hc w
  have h2 : (H.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hc v]; omega)
  obtain ⟨p, hp, hs⟩ := h1.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (c
      := H.connectedComponentMk v) rfl h2
  have h3 : p.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨hp, fun w => ?_⟩
    rw [← Walk.mem_verts_toSubgraph, hs]
    exact ConnectedComponent.sound (hconn w)
  refine fun _ => ⟨v, p.mapLe hle, ?_⟩
  exact h3.map (f := Hom.ofLE hle) Function.bijective_id
structure GridPattern where
  W : ℕ
  T : ℕ
  ρ : ℕ → ℕ
  ρ' : ℕ → ℕ
  τ : ℕ → ℕ
  τ' : ℕ → ℕ
  O : ℕ → ℕ → Bool
  I : ℕ → ℕ → Bool
namespace GridPattern
variable (P : GridPattern)
def Ol (c l : ℕ) : Bool := if c = 0 then P.O (P.W - 1) (P.τ' l) else P.O (c - 1) l
def Id (c l : ℕ) : Bool := if l = 0 then P.I (P.ρ' c) (P.T - 1) else P.I c (l - 1)
def right (c l : ℕ) : ℕ × ℕ := if c + 1 < P.W then (c + 1, l) else (0, P.τ l)
def up (c l : ℕ) : ℕ × ℕ := if l + 1 < P.T then (c, l + 1) else (P.ρ c, 0)
inductive Link : Bool × ℕ × ℕ → Bool × ℕ × ℕ → Prop
  | outer {c l : ℕ} : c < P.W → l < P.T → P.O c l = false → Link (false, c, l) (false, P.right c l)
  | inner {c l : ℕ} : c < P.W → l < P.T → P.I c l = false → Link (true, c, l) (true, P.up c l)
  | spoke {c l : ℕ} : c < P.W → l < P.T → (P.O c l || P.Ol c l) = true → Link (false, c, l) (true, c, l)
abbrev Linked : Bool × ℕ × ℕ → Bool × ℕ × ℕ → Prop := Relation.EqvGen P.Link
structure Good : Prop where
  posW : 0 < P.W
  posT : 0 < P.T
  ρ_lt : ∀ c < P.W, P.ρ c < P.W
  τ_lt : ∀ l < P.T, P.τ l < P.T
  two : ∀ c < P.W, ∀ l < P.T, (P.O c l && P.Ol c l) = false ∧ (P.I c l && P.Id c l) = false ∧
    (P.O c l || P.Ol c l) = (P.I c l || P.Id c l)
  linked : ∀ e, ∀ c < P.W, ∀ l < P.T, P.Linked (e, c, l) (false, 0, 0)
variable {P}
theorem Linked.trans {x y z : Bool × ℕ × ℕ} (h : P.Linked x y) (h' : P.Linked y z) : P.Linked x z :=
  Relation.EqvGen.trans _ _ _ h h'
theorem Linked.symm {x y : Bool × ℕ × ℕ} (h : P.Linked x y) : P.Linked y x := Relation.EqvGen.symm _ _ h
theorem Linked.refl (x : Bool × ℕ × ℕ) : P.Linked x x := Relation.EqvGen.refl _
theorem linked_outer {c l : ℕ} (hc : c + 1 < P.W) (hl : l < P.T) (h : P.O c l = false) :
    P.Linked (false, c, l) (false, c + 1, l) := by
  have := Link.outer (P := P) (by omega : c < P.W) hl h
  rw [right, if_pos hc] at this
  exact .rel _ _ this
theorem linked_inner {c l : ℕ} (hc : c < P.W) (hl : l + 1 < P.T) (h : P.I c l = false) :
    P.Linked (true, c, l) (true, c, l + 1) := by
  have := Link.inner (P := P) hc (by omega : l < P.T) h
  rw [up, if_pos hl] at this
  exact .rel _ _ this
theorem linked_spoke {c l : ℕ} (hc : c < P.W) (hl : l < P.T) (h : (P.O c l || P.Ol c l) = true) :
    P.Linked (false, c, l) (true, c, l) := .rel _ _ (.spoke hc hl h)
theorem linked_row {l z : ℕ} (hl : l < P.T) (hτ : P.τ l = l) (h : ∀ c < P.W, P.O c l = true → c = z) {c c' : ℕ}
    (hc : c < P.W) (hc' : c' < P.W) : P.Linked (false, c, l) (false, c', l) := by
  have run : ∀ m c, c + m < P.W → (z < c ∨ c + m ≤ z) → P.Linked (false, c, l) (false, c + m, l) := fun m => by
    induction m with
    | zero => exact fun c _ _ => .refl _
    | succ m ih =>
      intro c h1 h2
      refine (ih c (by omega) (by omega)).trans (linked_outer (by omega) hl ?_)
      by_contra h3
      have := h (c + m) (by omega) (by simpa using h3)
      omega
  have low : ∀ c < P.W, c ≤ z → P.Linked (false, 0, l) (false, c, l) := fun c h1 h2 => by
    simpa using run c 0 (by omega) (.inr (by omega))
  have wrap : z < P.W - 1 → P.Linked (false, P.W - 1, l) (false, 0, l) := fun h1 => by
    have h2 : P.O (P.W - 1) l = false := by
      by_contra h3
      have := h (P.W - 1) (by omega) (by simpa using h3)
      omega
    have := Link.outer (P := P) (by omega : P.W - 1 < P.W) hl h2
    rw [right, if_neg (by omega), hτ] at this
    exact .rel _ _ this
  have all : ∀ c < P.W, P.Linked (false, 0, l) (false, c, l) := fun c h1 => by
    rcases le_or_gt c z with h2 | h2
    · exact low c h1 h2
    · have h3 := run (P.W - 1 - c) c (by omega) (.inl h2)
      rw [show c + (P.W - 1 - c) = P.W - 1 by omega] at h3
      exact ((h3.trans (wrap (by omega)))).symm
  exact (all c hc).symm.trans (all c' hc')
def nbrs (P : GridPattern) (x : Bool × ℕ × ℕ) : List (Bool × ℕ × ℕ) :=
  bif x.1 then
    (bif P.I x.2.1 x.2.2 then [] else [(true, P.up x.2.1 x.2.2)]) ++
    (bif P.Id x.2.1 x.2.2 then [(false, x.2)] else
      [(true, if x.2.2 = 0 then (P.ρ' x.2.1, P.T - 1) else (x.2.1, x.2.2 - 1))]) ++
    (bif P.I x.2.1 x.2.2 then [(false, x.2)] else [])
  else
    (bif P.O x.2.1 x.2.2 then [] else [(false, P.right x.2.1 x.2.2)]) ++
    (bif P.Ol x.2.1 x.2.2 then [(true, x.2)] else
      [(false, if x.2.1 = 0 then (P.W - 1, P.τ' x.2.2) else (x.2.1 - 1, x.2.2))]) ++
    (bif P.O x.2.1 x.2.2 then [(true, x.2)] else [])
def trace (P : GridPattern) : ℕ → Bool × ℕ × ℕ → Bool × ℕ × ℕ → List (Bool × ℕ × ℕ)
  | 0, _, x => [x]
  | m + 1, y, x => x :: trace P m x (((P.nbrs x).filter (· ≠ y)).headD x)
def Met (P : GridPattern) (c l : ℕ) : Prop :=
  (false, c, l) ∈ P.trace (2 * (P.W * P.T)) (true, 0, 0) (false, 0, 0) ∧
    (true, c, l) ∈ P.trace (2 * (P.W * P.T)) (true, 0, 0) (false, 0, 0)
instance (P : GridPattern) (c l : ℕ) : Decidable (P.Met c l) := by unfold Met; infer_instance
def Check (P : GridPattern) : Prop :=
  0 < P.W ∧ 0 < P.T ∧ (∀ c < P.W, P.ρ c < P.W ∧ P.ρ' c < P.W ∧ P.ρ (P.ρ' c) = c) ∧
  (∀ l < P.T, P.τ l < P.T ∧ P.τ' l < P.T ∧ P.τ (P.τ' l) = l) ∧
  (∀ c < P.W, ∀ l < P.T, (P.O c l && P.Ol c l) = false ∧ (P.I c l && P.Id c l) = false ∧
    (P.O c l || P.Ol c l) = (P.I c l || P.Id c l)) ∧
  ∀ c < P.W, ∀ l < P.T, P.Met c l
instance (P : GridPattern) : Decidable P.Check := by
  unfold Check
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
    (@instDecidableAnd _ _ ?_ ?_)))) <;> infer_instance
theorem good_of_check (h : P.Check) : P.Good := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have key : ∀ x : Bool × ℕ × ℕ, x.2.1 < P.W → x.2.2 < P.T → ∀ y ∈ P.nbrs x,
      (y.2.1 < P.W ∧ y.2.2 < P.T) ∧ P.Linked x y := by
    rintro ⟨e, c, l⟩ (hc : c < P.W) (hl : l < P.T) y hy
    have hrc : (P.right c l).1 < P.W ∧ (P.right c l).2 < P.T := by
      unfold right; split_ifs with h
      · exact ⟨h, hl⟩
      · exact ⟨h1, (h4 l hl).1⟩
    have hup : (P.up c l).1 < P.W ∧ (P.up c l).2 < P.T := by
      unfold up; split_ifs with h
      · exact ⟨hc, h⟩
      · exact ⟨(h3 c hc).1, h2⟩
    cases e
    · simp only [nbrs, Bool.cond_false, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · cases h : P.O c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.not_mem_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨hrc, .rel _ _ (.outer hc hl h)⟩
      · cases h : P.Ol c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.mem_singleton] at hy
        · subst hy
          rcases Nat.eq_zero_or_pos c with rfl | h0
          · rw [if_pos rfl]
            have h7 : P.O (P.W - 1) (P.τ' l) = false := by simpa [Ol] using h
            refine ⟨⟨by change P.W - 1 < P.W; omega, (h4 l hl).2.1⟩, Linked.symm (.rel _ _ ?_)⟩
            have := Link.outer (P := P) (by omega : P.W - 1 < P.W) (h4 l hl).2.1 h7
            rwa [right, if_neg (by omega), (h4 l hl).2.2] at this
          · rw [if_neg h0.ne']
            have h7 : P.O (c - 1) l = false := by simpa [Ol, h0.ne'] using h
            refine ⟨⟨by change c - 1 < P.W; omega, hl⟩, ?_⟩
            have := linked_outer (P := P) (by omega : c - 1 + 1 < P.W) hl h7
            rw [Nat.sub_add_cancel h0] at this
            exact this.symm
        · subst hy
          exact ⟨⟨hc, hl⟩, linked_spoke hc hl (by simp [h])⟩
      · cases h : P.O c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.not_mem_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨⟨hc, hl⟩, linked_spoke hc hl (by simp [h])⟩
    · have hsp := (h5 c hc l hl).2.2
      simp only [nbrs, Bool.cond_true, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · cases h : P.I c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.not_mem_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨hup, .rel _ _ (.inner hc hl h)⟩
      · cases h : P.Id c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.mem_singleton] at hy
        · subst hy
          rcases Nat.eq_zero_or_pos l with rfl | h0
          · rw [if_pos rfl]
            have h7 : P.I (P.ρ' c) (P.T - 1) = false := by simpa [Id] using h
            refine ⟨⟨(h3 c hc).2.1, by change P.T - 1 < P.T; omega⟩, Linked.symm (.rel _ _ ?_)⟩
            have := Link.inner (P := P) (h3 c hc).2.1 (by omega : P.T - 1 < P.T) h7
            rwa [up, if_neg (by omega), (h3 c hc).2.2] at this
          · rw [if_neg h0.ne']
            have h7 : P.I c (l - 1) = false := by simpa [Id, h0.ne'] using h
            refine ⟨⟨hc, by change l - 1 < P.T; omega⟩, ?_⟩
            have := linked_inner (P := P) hc (by omega : l - 1 + 1 < P.T) h7
            rw [Nat.sub_add_cancel h0] at this
            exact this.symm
        · subst hy
          exact ⟨⟨hc, hl⟩, (linked_spoke hc hl (by rw [hsp, h, Bool.or_true])).symm⟩
      · cases h : P.I c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.not_mem_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨⟨hc, hl⟩, (linked_spoke hc hl (by rw [hsp, h, Bool.true_or])).symm⟩
  have tr : ∀ m (y x : Bool × ℕ × ℕ), x.2.1 < P.W → x.2.2 < P.T → ∀ z ∈ P.trace m y x, P.Linked x z := fun m => by
    induction m with
    | zero => intro y x _ _ z hz; rw [trace, List.mem_singleton] at hz; subst hz; exact .refl _
    | succ m ih =>
      intro y x hx hx' z hz
      rw [trace, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact .refl _
      cases h : (P.nbrs x).filter (· ≠ y) with
      | nil => rw [h] at hz; exact ih _ _ hx hx' z hz
      | cons w t =>
        rw [h] at hz
        have h7 : w ∈ P.nbrs x := (List.mem_filter.1 (h ▸ List.mem_cons_self)).1
        obtain ⟨⟨h8, h9⟩, h10⟩ := key x hx hx' w h7
        exact h10.trans (ih _ _ h8 h9 z hz)
  exact ⟨h1, h2, fun c hc => (h3 c hc).1, fun l hl => (h4 l hl).1, h5, fun e c hc l hl =>
    (tr _ _ _ (show 0 < P.W from h1) (show 0 < P.T from h2) _ (by
        cases e; exacts [(h6 c hc l hl).1, (h6 c hc l hl).2])).symm⟩
end GridPattern
section Lift
variable {n : ℕ} {a b : ZMod n}
def keptGraph (a b : ZMod n) (O I : ZMod n → Prop) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj
    | .inl x, .inl y => x ≠ y ∧ ((y = x + a ∧ ¬ O x) ∨ (x = y + a ∧ ¬ O y))
    | .inr x, .inr y => x ≠ y ∧ ((y = x + b ∧ ¬ I x) ∨ (x = y + b ∧ ¬ I y))
    | .inl x, .inr y => x = y ∧ (O x ∨ O (x - a))
    | .inr x, .inl y => x = y ∧ (O x ∨ O (x - a))
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
    · obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | x) h <;> exact h.1 rfl⟩
theorem keptGraph_le (O I : ZMod n → Prop) : keptGraph a b O I ≤ bicirculant {a} {0} {b} := by
  rintro (x | x) (y | y) h
  · refine ⟨h.1, h.2.imp (fun h => ?_) fun h => ?_⟩ <;> simp [h.1]
  · obtain ⟨rfl, -⟩ := h; exact sub_self x
  · obtain ⟨rfl, -⟩ := h; exact sub_self x
  · refine ⟨h.1, h.2.imp (fun h => ?_) fun h => ?_⟩ <;> simp [h.1]
theorem ncard_neighborSet_keptGraph {O I : ZMod n → Prop} (ha : a ≠ -a) (hb : b ≠ -b)
    (h : ∀ x, ¬ (O x ∧ O (x - a)) ∧ ¬ (I x ∧ I (x - b)) ∧ (O x ∨ O (x - a) ↔ I x ∨ I (x - b))) (v : ZMod n ⊕ ZMod n) :
    ((keptGraph a b O I).neighborSet v).ncard = 2 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha neg_zero.symm
  have hb0 : b ≠ 0 := by rintro rfl; exact hb neg_zero.symm
  have ha2 : ∀ x : ZMod n, x + a ≠ x - a := fun x h => ha (by rw [sub_eq_add_neg] at h; exact add_left_cancel h)
  have hb2 : ∀ x : ZMod n, x + b ≠ x - b := fun x h => hb (by rw [sub_eq_add_neg] at h; exact add_left_cancel h)
  rcases v with x | x
  · obtain ⟨h1, -, -⟩ := h x
    by_cases h3 : O x
    · have h4 : ¬ O (x - a) := fun h => h1 ⟨h3, h⟩
      have : (keptGraph a b O I).neighborSet (.inl x) = {.inl (x - a), .inr x} := by
        ext (y | y)
        · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
          constructor
          · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
            · exact absurd h3 h
            · rw [h]; abel
          · rintro rfl
            exact ⟨fun h => ha0 (sub_eq_self.1 h.symm), .inr ⟨by abel, h4⟩⟩
        · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, false_or]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, .inl h3⟩⟩
      rw [this, Set.ncard_pair (by simp)]
    · by_cases h4 : O (x - a)
      · have : (keptGraph a b O I).neighborSet (.inl x) = {.inl (x + a), .inr x} := by
          ext (y | y)
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
              or_false]
            constructor
            · rintro ⟨-, ⟨h, -⟩ | ⟨h, h5⟩⟩
              · exact h
              · exact absurd (by rwa [show x - a = y by rw [h]; abel] at h4) h5
            · rintro rfl
              exact ⟨by simpa [eq_comm] using ha0, .inl ⟨rfl, h3⟩⟩
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq,
              false_or]
            exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, .inr h4⟩⟩
        rw [this, Set.ncard_pair (by simp)]
      · have : (keptGraph a b O I).neighborSet (.inl x) = {.inl (x + a), .inl (x - a)} := by
          ext (y | y)
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
            constructor
            · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
              · exact .inl h
              · right; rw [h]; abel
            · rintro (rfl | rfl)
              · exact ⟨by simpa [eq_comm] using ha0, .inl ⟨rfl, h3⟩⟩
              · exact ⟨fun h => ha0 (sub_eq_self.1 h.symm), .inr ⟨by abel, h4⟩⟩
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
            exact fun h => h.2.elim h3 h4
        rw [this, Set.ncard_pair (by simpa using ha2 x)]
  · obtain ⟨-, h1, h2⟩ := h x
    by_cases h3 : I x
    · have h4 : ¬ I (x - b) := fun h => h1 ⟨h3, h⟩
      have : (keptGraph a b O I).neighborSet (.inr x) = {.inr (x - b), .inl x} := by
        ext (y | y)
        · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, false_or]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h2.2 (.inl h3)⟩⟩
        · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, or_false]
          constructor
          · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
            · exact absurd h3 h
            · rw [h]; abel
          · rintro rfl
            exact ⟨fun h => hb0 (sub_eq_self.1 h.symm), .inr ⟨by abel, h4⟩⟩
      rw [this, Set.ncard_pair (by simp)]
    · by_cases h4 : I (x - b)
      · have : (keptGraph a b O I).neighborSet (.inr x) = {.inr (x + b), .inl x} := by
          ext (y | y)
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
              false_or]
            exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h2.2 (.inr h4)⟩⟩
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq,
              or_false]
            constructor
            · rintro ⟨-, ⟨h, -⟩ | ⟨h, h5⟩⟩
              · exact h
              · exact absurd (by rwa [show x - b = y by rw [h]; abel] at h4) h5
            · rintro rfl
              exact ⟨by simpa [eq_comm] using hb0, .inl ⟨rfl, h3⟩⟩
        rw [this, Set.ncard_pair (by simp)]
      · have : (keptGraph a b O I).neighborSet (.inr x) = {.inr (x + b), .inr (x - b)} := by
          ext (y | y)
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
            exact fun h => (h2.1 h.2).elim h3 h4
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq]
            constructor
            · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
              · exact .inl h
              · right; rw [h]; abel
            · rintro (rfl | rfl)
              · exact ⟨by simpa [eq_comm] using hb0, .inl ⟨rfl, h3⟩⟩
              · exact ⟨fun h => hb0 (sub_eq_self.1 h.symm), .inr ⟨by abel, h4⟩⟩
        rw [this, Set.ncard_pair (by simpa using hb2 x)]
def gridNote (a b : ZMod n) (c l : ℕ) : ZMod n := c • a + l • b
structure GridPattern.Fits (P : GridPattern) (a b : ZMod n) : Prop where
  inj : ∀ c < P.W, ∀ l < P.T, ∀ c' < P.W, ∀ l' < P.T, gridNote a b c l = gridNote a b c' l' → c = c' ∧ l = l'
  row : ∀ l < P.T, ∃ j : ℕ, gridNote a b (P.W - 1) l + (j + 1) • a = gridNote a b 0 (P.τ l) ∧
    ∀ i < j, ∀ c < P.W, ∀ l' < P.T, gridNote a b (P.W - 1) l + (i + 1) • a ≠ gridNote a b c l'
  col : ∀ c < P.W, ∃ j : ℕ, gridNote a b c (P.T - 1) + (j + 1) • b = gridNote a b (P.ρ c) 0 ∧
    ∀ i < j, ∀ c' < P.W, ∀ l < P.T, gridNote a b c (P.T - 1) + (i + 1) • b ≠ gridNote a b c' l
  meetRow : ∀ x : ZMod n, ∃ i : ℕ, ∃ c < P.W, ∃ l < P.T, x + i • a = gridNote a b c l
  meetCol : ∀ x : ZMod n, ∃ i : ℕ, ∃ c < P.W, ∃ l < P.T, x + i • b = gridNote a b c l
  wrapRow : (∀ l < P.T, P.O (P.W - 1) l = false ∧ P.O (P.W - 1) (P.τ' l) = false) ∨
    ∀ l < P.T, P.τ' l < P.T ∧ gridNote a b (P.W - 1) (P.τ' l) + a = gridNote a b 0 l
  wrapCol : (∀ c < P.W, P.I c (P.T - 1) = false ∧ P.I (P.ρ' c) (P.T - 1) = false) ∨
    ∀ c < P.W, P.ρ' c < P.W ∧ gridNote a b (P.ρ' c) (P.T - 1) + b = gridNote a b c 0
theorem GridPattern.Good.isHamiltonian [NeZero n] {P : GridPattern} (hP : P.Good) (ha : a ≠ -a) (hb : b ≠ -b)
    (hF : P.Fits a b) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hW := hP.posW
  have hT := hP.posT
  let O : ZMod n → Prop := fun x => ∃ c < P.W, ∃ l < P.T, x = gridNote a b c l ∧ P.O c l = true
  let I : ZMod n → Prop := fun x => ∃ c < P.W, ∃ l < P.T, x = gridNote a b c l ∧ P.I c l = true
  have hO : ∀ c < P.W, ∀ l < P.T, (O (gridNote a b c l) ↔ P.O c l = true) := fun c hc l hl =>
    ⟨fun ⟨c', hc', l', hl', h, h'⟩ => by obtain ⟨rfl, rfl⟩ := hF.inj _ hc _ hl _ hc' _ hl' h; exact h',
      fun h => ⟨c, hc, l, hl, rfl, h⟩⟩
  have hI : ∀ c < P.W, ∀ l < P.T, (I (gridNote a b c l) ↔ P.I c l = true) := fun c hc l hl =>
    ⟨fun ⟨c', hc', l', hl', h, h'⟩ => by obtain ⟨rfl, rfl⟩ := hF.inj _ hc _ hl _ hc' _ hl' h; exact h',
      fun h => ⟨c, hc, l, hl, rfl, h⟩⟩
  have hr : ∀ c l, gridNote a b (c + 1) l = gridNote a b c l + a := fun c l => by
    unfold gridNote; rw [succ_nsmul]; abel
  have hu : ∀ c l, gridNote a b c (l + 1) = gridNote a b c l + b := fun c l => by
    unfold gridNote; rw [succ_nsmul]; abel
  have hOl : ∀ c < P.W, ∀ l < P.T, (O (gridNote a b c l - a) ↔ P.Ol c l = true) := fun c hc l hl => by
    rcases Nat.eq_zero_or_pos c with rfl | h0
    · rw [GridPattern.Ol, if_pos rfl]
      rcases hF.wrapRow with h | h
      · rw [(h l hl).2]
        refine iff_of_false ?_ (by simp)
        rintro ⟨c', hc', l', hl', h1, h2⟩
        rw [sub_eq_iff_eq_add, ← hr] at h1
        rcases Nat.lt_or_ge (c' + 1) P.W with h3 | h3
        · have := (hF.inj _ hc _ hl _ h3 _ hl' h1).1; omega
        · obtain rfl : c' = P.W - 1 := by omega
          rw [(h l' hl').1] at h2; exact absurd h2 (by simp)
      · obtain ⟨h1, h2⟩ := h l hl
        rw [← h2, add_sub_cancel_right, hO _ (by omega) _ h1]
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [hr, add_sub_cancel_right, hO _ (by omega) _ hl, GridPattern.Ol, if_neg (by omega), Nat.add_sub_cancel]
  have hId : ∀ c < P.W, ∀ l < P.T, (I (gridNote a b c l - b) ↔ P.Id c l = true) := fun c hc l hl => by
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · rw [GridPattern.Id, if_pos rfl]
      rcases hF.wrapCol with h | h
      · rw [(h c hc).2]
        refine iff_of_false ?_ (by simp)
        rintro ⟨c', hc', l', hl', h1, h2⟩
        rw [sub_eq_iff_eq_add, ← hu] at h1
        rcases Nat.lt_or_ge (l' + 1) P.T with h3 | h3
        · have := (hF.inj _ hc _ hl _ hc' _ h3 h1).2; omega
        · obtain rfl : l' = P.T - 1 := by omega
          rw [(h c' hc').1] at h2; exact absurd h2 (by simp)
      · obtain ⟨h1, h2⟩ := h c hc
        rw [← h2, add_sub_cancel_right, hI _ h1 _ (by omega)]
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [hu, add_sub_cancel_right, hI _ hc _ (by omega), GridPattern.Id, if_neg (by omega), Nat.add_sub_cancel]
  have htwo : ∀ x, ¬ (O x ∧ O (x - a)) ∧ ¬ (I x ∧ I (x - b)) ∧ (O x ∨ O (x - a) ↔ I x ∨ I (x - b)) := fun x => by
    by_cases hx : ∃ c < P.W, ∃ l < P.T, x = gridNote a b c l
    · obtain ⟨c, hc, l, hl, rfl⟩ := hx
      rw [hO c hc l hl, hI c hc l hl, hOl c hc l hl, hId c hc l hl]
      have := hP.two c hc l hl
      revert this
      cases P.O c l <;> cases P.Ol c l <;> cases P.I c l <;> cases P.Id c l <;> simp
    · have h1 : ¬ O x := fun ⟨c, hc, l, hl, h, _⟩ => hx ⟨c, hc, l, hl, h⟩
      have h2 : ¬ I x := fun ⟨c, hc, l, hl, h, _⟩ => hx ⟨c, hc, l, hl, h⟩
      have h3 : ¬ O (x - a) := by
        rintro ⟨c, hc, l, hl, h, h'⟩
        rw [sub_eq_iff_eq_add, ← hr] at h
        rcases Nat.lt_or_ge (c + 1) P.W with h4 | h4
        · exact hx ⟨_, h4, l, hl, h⟩
        obtain rfl : c = P.W - 1 := by omega
        obtain ⟨j, hj, hj'⟩ := hF.row l hl
        rcases hF.wrapRow with h5 | h5
        · rw [(h5 l hl).1] at h'; exact absurd h' (by simp)
        ·
          rcases Nat.eq_zero_or_pos j with rfl | h6
          · refine hx ⟨0, hW, P.τ l, hP.τ_lt l hl, ?_⟩
            rw [h, hr, ← hj, zero_add, one_smul]
          · have h7 : ∀ l₁ < P.T, ∃ l₂ < P.T, P.τ' l₂ = l₁ := by
              have hinj : Set.InjOn P.τ' (Finset.range P.T : Set ℕ) := fun l₁ h1 l₂ h2 h3 => by
                have h4 := (h5 l₁ (by simpa using h1)).2
                rw [h3, (h5 l₂ (by simpa using h2)).2] at h4
                exact ((hF.inj 0 hW _ (by simpa using h2) 0 hW _ (by simpa using h1) h4).2).symm
              have hmaps : ∀ l₁ ∈ Finset.range P.T, P.τ' l₁ ∈ Finset.range P.T := fun l₁ h1 => by
                simpa using (h5 l₁ (by simpa using h1)).1
              have := Finset.surjOn_of_injOn_of_card_le P.τ' hmaps hinj le_rfl
              intro l₁ h1
              obtain ⟨l₂, h2, h3⟩ := this (by simpa using h1 : l₁ ∈ (Finset.range P.T : Set ℕ))
              exact ⟨l₂, by simpa using h2, h3⟩
            obtain ⟨l₂, h8, rfl⟩ := h7 l hl
            exact hx ⟨0, hW, l₂, h8, by rw [h, hr, (h5 l₂ h8).2]⟩
      have h4 : ¬ I (x - b) := by
        rintro ⟨c, hc, l, hl, h, h'⟩
        rw [sub_eq_iff_eq_add, ← hu] at h
        rcases Nat.lt_or_ge (l + 1) P.T with h4 | h4
        · exact hx ⟨c, hc, _, h4, h⟩
        obtain rfl : l = P.T - 1 := by omega
        rcases hF.wrapCol with h5 | h5
        · rw [(h5 c hc).1] at h'; exact absurd h' (by simp)
        · have h7 : ∀ c₁ < P.W, ∃ c₂ < P.W, P.ρ' c₂ = c₁ := by
            have hinj : Set.InjOn P.ρ' (Finset.range P.W : Set ℕ) := fun c₁ h1 c₂ h2 h3 => by
              have h4 := (h5 c₁ (by simpa using h1)).2
              rw [h3, (h5 c₂ (by simpa using h2)).2] at h4
              exact ((hF.inj _ (by simpa using h2) 0 hT _ (by simpa using h1) 0 hT h4).1).symm
            have hmaps : ∀ c₁ ∈ Finset.range P.W, P.ρ' c₁ ∈ Finset.range P.W := fun c₁ h1 => by
              simpa using (h5 c₁ (by simpa using h1)).1
            have := Finset.surjOn_of_injOn_of_card_le P.ρ' hmaps hinj le_rfl
            intro c₁ h1
            obtain ⟨c₂, h2, h3⟩ := this (by simpa using h1 : c₁ ∈ (Finset.range P.W : Set ℕ))
            exact ⟨c₂, by simpa using h2, h3⟩
          obtain ⟨c₂, h8, rfl⟩ := h7 c hc
          exact hx ⟨c₂, h8, 0, hT, by rw [h, hu, (h5 c₂ h8).2]⟩
      exact ⟨fun h => h1 h.1, fun h => h2 h.1, iff_of_false (fun h => h.elim h1 h3) fun h => h.elim h2 h4⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact ha neg_zero.symm
  have hb0 : b ≠ 0 := by rintro rfl; exact hb neg_zero.symm
  let G := keptGraph a b O I
  let v : Bool × ℕ × ℕ → ZMod n ⊕ ZMod n := fun x => bif x.1 then .inr (gridNote a b x.2.1 x.2.2) else
    .inl (gridNote a b x.2.1 x.2.2)
  have stepO : ∀ x, ¬ O x → G.Reachable (.inl x) (.inl (x + a)) := fun x hx =>
    Adj.reachable ⟨by simpa using ha0, .inl ⟨rfl, hx⟩⟩
  have stepI : ∀ x, ¬ I x → G.Reachable (.inr x) (.inr (x + b)) := fun x hx =>
    Adj.reachable ⟨by simpa using hb0, .inl ⟨rfl, hx⟩⟩
  have runO : ∀ x (j : ℕ), (∀ i < j, ¬ O (x + i • a)) → G.Reachable (.inl x) (.inl (x + j • a)) := fun x j => by
    induction j with
    | zero => intro _; rw [zero_smul, add_zero]
    | succ j ih =>
      intro h
      refine (ih fun i hi => h i (by omega)).trans ?_
      have := stepO _ (h j (by omega))
      rwa [add_assoc, ← succ_nsmul] at this
  have runI : ∀ x (j : ℕ), (∀ i < j, ¬ I (x + i • b)) → G.Reachable (.inr x) (.inr (x + j • b)) := fun x j => by
    induction j with
    | zero => intro _; rw [zero_smul, add_zero]
    | succ j ih =>
      intro h
      refine (ih fun i hi => h i (by omega)).trans ?_
      have := stepI _ (h j (by omega))
      rwa [add_assoc, ← succ_nsmul] at this
  have hlink : ∀ x y, P.Link x y → G.Reachable (v x) (v y) := by
    rintro _ _ (@⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩)
    · have h' : ¬ O (gridNote a b c l) := by rw [hO c hc l hl, h]; simp
      unfold GridPattern.right
      split_ifs with h1
      · have := stepO _ h'
        rwa [← hr] at this
      · obtain rfl : c = P.W - 1 := by omega
        obtain ⟨j, hj, hj'⟩ := hF.row l hl
        change G.Reachable (.inl _) (.inl (gridNote a b 0 (P.τ l)))
        rw [← hj]
        refine runO _ _ fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | h2
        · rwa [zero_smul, add_zero]
        · rintro ⟨c', hc', l', hl', h3, -⟩
          refine hj' (i - 1) (by omega) c' hc' l' hl' ?_
          rwa [Nat.sub_add_cancel h2]
    · have h' : ¬ I (gridNote a b c l) := by rw [hI c hc l hl, h]; simp
      unfold GridPattern.up
      split_ifs with h1
      · have := stepI _ h'
        rwa [← hu] at this
      · obtain rfl : l = P.T - 1 := by omega
        obtain ⟨j, hj, hj'⟩ := hF.col c hc
        change G.Reachable (.inr _) (.inr (gridNote a b (P.ρ c) 0))
        rw [← hj]
        refine runI _ _ fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | h2
        · rwa [zero_smul, add_zero]
        · rintro ⟨c', hc', l', hl', h3, -⟩
          refine hj' (i - 1) (by omega) c' hc' l' hl' ?_
          rwa [Nat.sub_add_cancel h2]
    · refine Adj.reachable ⟨rfl, ?_⟩
      rw [hO c hc l hl, hOl c hc l hl]
      simpa using h
  have hlinked : ∀ x y, P.Linked x y → G.Reachable (v x) (v y) := fun x y h => by
    induction h with
    | rel x y h => exact hlink x y h
    | refl x => exact .refl _
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans h'
  refine isHamiltonian_of_isCycles (keptGraph_le O I) (ncard_neighborSet_keptGraph ha hb htwo) (v := v (false, 0, 0)) ?_
  classical
  rintro (x | x)
  · have h1 := hF.meetRow x
    obtain ⟨c, hc, l, hl, h⟩ := Nat.find_spec h1
    have h2 : G.Reachable (.inl x) (.inl (x + Nat.find h1 • a)) := runO _ _ fun i hi ⟨c', hc', l', hl', h3, _⟩ =>
      Nat.find_min h1 hi ⟨c', hc', l', hl', h3⟩
    rw [h] at h2
    exact h2.trans (hlinked (false, c, l) _ (hP.linked false c hc l hl))
  · have h1 := hF.meetCol x
    obtain ⟨c, hc, l, hl, h⟩ := Nat.find_spec h1
    have h2 : G.Reachable (.inr x) (.inr (x + Nat.find h1 • b)) := runI _ _ fun i hi ⟨c', hc', l', hl', h3, _⟩ =>
      Nat.find_min h1 hi ⟨c', hc', l', hl', h3⟩
    rw [h] at h2
    exact h2.trans (hlinked (true, c, l) _ (hP.linked true c hc l hl))
end Lift
end SimpleGraph
end
section
namespace SimpleGraph
variable {n : ℕ} {a b : ZMod n} {t t' N V : ℕ}
structure Frame (a b : ZMod n) (t t' N V : ℕ) : Prop where
  posT : 0 < t
  posT' : 0 < t'
  posN : 0 < N
  card : n = t * t' * N
  row : ∀ c l c' l' : ℕ, c • a + l • b = c' • a + l' • b → l ≡ l' [MOD t]
  col : ∀ c l c' l' : ℕ, c • a + l • b = c' • a + l' • b → c ≡ c' [MOD t']
  ordA : addOrderOf a = t' * N
  ordB : addOrderOf b = t * N
  rel : t' • a = (t * V) • b
  lt : V < N
  coprime : V.Coprime N
  cop : t.Coprime t'
  span : AddSubgroup.closure {a, b} = ⊤
  idxA : (AddSubgroup.zmultiples a).index = t
  idxB : (AddSubgroup.zmultiples b).index = t'
private theorem index_dvd_val [NeZero n] (a : ZMod n) : (AddSubgroup.zmultiples a).index ∣ a.val := by
  have h1 := addOrderOf_mul_index a
  have h2 : addOrderOf a = n / n.gcd a.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact ZMod.addOrderOf_coe _ (NeZero.ne n)
  have h3 : addOrderOf a * n.gcd a.val = n := by rw [h2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  rw [Nat.eq_of_mul_eq_mul_left (addOrderOf_pos a) (h1.trans h3.symm)]
  exact Nat.gcd_dvd_right _ _
private theorem row_aux [NeZero n] (hab : AddSubgroup.closure {a, b} = ⊤) {c l c' l' : ℕ}
    (h : c • a + l • b = c' • a + l' • b) : l ≡ l' [MOD (AddSubgroup.zmultiples a).index] := by
  set t := (AddSubgroup.zmultiples a).index
  have ht : t ∣ n := ⟨_, (addOrderOf_mul_index a).symm.trans (mul_comm _ _)⟩
  let f := ZMod.castHom ht (ZMod t)
  have ha : f a = 0 := by
    rw [← ZMod.natCast_zmod_val a, map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 (index_dvd_val a)
  obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 (hab ▸ AddSubgroup.mem_top (1 : ZMod n))
  have h1 : (j : ZMod t) * f b = 1 := by
    have := congrArg f hij
    rw [map_add, map_zsmul, map_zsmul, ha, smul_zero, zero_add, map_one, zsmul_eq_mul] at this
    exact this
  have h2 : (l : ZMod t) * f b = l' * f b := by
    have := congrArg f h
    rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, ha, smul_zero, smul_zero, zero_add, zero_add,
      nsmul_eq_mul, nsmul_eq_mul] at this
    exact this
  refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
  linear_combination (j : ZMod t) * h2 + (l' - l : ZMod t) * h1
theorem exists_frame [NeZero n] (hab : AddSubgroup.closure {a, b} = ⊤) :
    ∃ N V, Frame a b (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index N V := by
  set t := (AddSubgroup.zmultiples a).index with ht
  set t' := (AddSubgroup.zmultiples b).index with ht'
  have h1 := addOrderOf_mul_index a
  have h2 := addOrderOf_mul_index b
  rw [← ht] at h1
  rw [← ht'] at h2
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have t0 : 0 < t := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have t0' : 0 < t' := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hba : AddSubgroup.closure {b, a} = ⊤ := by rwa [Set.pair_comm]
  have hrow : ∀ c l c' l' : ℕ, c • a + l • b = c' • a + l' • b → l ≡ l' [MOD t] := fun _ _ _ _ h => row_aux hab h
  have hcol : ∀ c l c' l' : ℕ, c • a + l • b = c' • a + l' • b → c ≡ c' [MOD t'] := fun _ _ _ _ h =>
    row_aux hba (by rwa [add_comm, add_comm (_ • b)])
  have hd : t.Coprime t' := by
    have hdn : t.gcd t' ∣ n := (Nat.gcd_dvd_left _ _).trans ⟨_, (h1.symm.trans (mul_comm _ _))⟩
    let f := ZMod.castHom hdn (ZMod (t.gcd t'))
    have ha : f a = 0 := by
      rw [← ZMod.natCast_zmod_val a, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 ((Nat.gcd_dvd_left _ _).trans (index_dvd_val a))
    have hb : f b = 0 := by
      rw [← ZMod.natCast_zmod_val b, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 ((Nat.gcd_dvd_right _ _).trans (index_dvd_val b))
    obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 (hab ▸ AddSubgroup.mem_top (1 : ZMod n))
    have h3 : ((1 : ℕ) : ZMod (t.gcd t')) = 0 := by
      have := congrArg f hij
      rw [map_add, map_zsmul, map_zsmul, ha, hb, smul_zero, smul_zero, zero_add, map_one] at this
      rw [Nat.cast_one]; exact this.symm
    exact Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff _ _).1 h3)
  obtain ⟨N, hN⟩ : t * t' ∣ n := hd.mul_dvd_of_dvd_of_dvd ⟨_, (h1.symm.trans (mul_comm _ _))⟩ ⟨_,
      (h2.symm.trans (mul_comm _ _))⟩
  have hN0 : 0 < N := by rcases Nat.eq_zero_or_pos N with rfl | h; · omega
                         · exact h
  have oA : addOrderOf a = t' * N := Nat.eq_of_mul_eq_mul_right t0 (by rw [h1]; nlinarith)
  have oB : addOrderOf b = t * N := Nat.eq_of_mul_eq_mul_right t0' (by rw [h2]; nlinarith)
  obtain ⟨m, hm, hm'⟩ : ∃ m < t * N, m • b = t' • a := by
    have h3 : t' • a ∈ AddSubgroup.zmultiples b := AddSubgroup.nsmul_index_mem _ a
    classical
    rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at h3
    obtain ⟨m, h4, h5⟩ := h3
    exact ⟨m, by rwa [Finset.mem_range, oB] at h4, h5⟩
  obtain ⟨V, rfl⟩ : t ∣ m := by
    have := hrow 0 m t' 0 (by rw [zero_smul, zero_smul, zero_add, add_zero, hm'])
    exact (Nat.modEq_zero_iff_dvd).1 this
  refine ⟨N, V, t0, t0', hN0, hN, hrow, hcol, oA, oB, hm'.symm, Nat.lt_of_mul_lt_mul_left hm, ?_, hd, hab, rfl, rfl⟩
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_left V N
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right V N
  set g := V.gcd N with hg
  have h3 : (y * t') • a = 0 := by
    have h4 : y * (t * V) = x * (t * N) := by
      calc y * (t * V) = y * (t * (g * x)) := by rw [← hx]
        _ = x * (t * (g * y)) := by ring
        _ = x * (t * N) := by rw [← hy]
    rw [mul_smul, ← hm', ← mul_smul, h4, mul_smul, ← oB,
      addOrderOf_nsmul_eq_zero, smul_zero]
  have h4 := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (by
      rintro rfl; omega)) t0') (addOrderOf_dvd_of_nsmul_eq_zero h3)
  rw [oA] at h4
  have h5 : N ≤ y := by rw [mul_comm] at h4; exact Nat.le_of_mul_le_mul_right h4 t0'
  have h6 : g * y ≤ 1 * y := by omega
  have h7 : g ≤ 1 := Nat.le_of_mul_le_mul_right h6 (by omega)
  have h8 : 0 < g := Nat.gcd_pos_of_pos_right _ hN0
  change g = 1
  omega
namespace Frame
theorem hit (F : Frame a b t t' N V) {pos : ℕ → ℕ} {c c' k : ℕ} (hc : pos c ≡ c / t' * V [MOD N])
    (hc' : pos c' ≡ c' / t' * V [MOD N]) :
    c • a + (k * t) • b = c' • a ↔ c % t' = c' % t' ∧ pos c + k ≡ pos c' [MOD N] := by
  have key : ∀ d : ℕ, d • a = (d % t') • a + (d / t' * V * t) • b := fun d => by
    conv_lhs => rw [← Nat.mod_add_div d t', add_smul, mul_comm t', mul_smul, F.rel, ← mul_smul]
    rw [show d / t' * (t * V) = d / t' * V * t by ring]
  have h1 : c % t' = c' % t' → (c • a + (k * t) • b = c' • a ↔ pos c + k ≡ pos c' [MOD N]) := fun h => by
    rw [key c, key c', h, add_assoc, add_right_inj, ← add_smul, ← add_mul, nsmul_eq_nsmul_iff_modEq, F.ordB,
        mul_comm t N]
    rw [Nat.ModEq.mul_right_cancel_iff' F.posT.ne']
    exact ⟨fun h => ((hc.add_right k).trans h).trans hc'.symm, fun h => ((hc.add_right k).symm.trans h).trans hc'⟩
  refine ⟨fun h => ?_, fun h => (h1 h.1).2 h.2⟩
  have h2 : c % t' = c' % t' := F.col c (k * t) c' 0 (by rw [h, zero_smul, add_zero])
  exact ⟨h2, (h1 h2).1 h⟩
theorem inj (F : Frame a b t t' N V) {W : ℕ} (hW : W ≤ t' * N) {c l c' l' : ℕ} (hc : c < W) (hl : l < t) (hc' : c' < W)
    (hl' : l' < t) (h : gridNote a b c l = gridNote a b c' l') : c = c' ∧ l = l' := by
  have h1 : l = l' := Nat.ModEq.eq_of_lt_of_lt (F.row c l c' l' h) hl hl'
  subst h1
  have h2 : c • a = c' • a := add_right_cancel h
  rw [nsmul_eq_nsmul_iff_modEq, F.ordA] at h2
  exact ⟨h2.eq_of_lt_of_lt (by omega) (by omega), rfl⟩
theorem back [NeZero n] (a x y : ZMod n) (i : ℕ) (h : x = i • a + y) : ∃ i' : ℕ, x + i' • a = y := by
  refine ⟨i * (n - 1), ?_⟩
  have h1 : i * (n - 1) + i = n * i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp; ring
  rw [h, add_right_comm, ← add_smul, add_comm i, h1, mul_smul, nsmul_eq_mul n, ZMod.natCast_self, zero_mul, zero_add]
theorem fits [NeZero n] (F : Frame a b t t' N V) {P : GridPattern} (pos : ℕ → ℕ) (hT : P.T = t) (hWs : P.W ≤ t' * N)
    (hWt : t' ≤ P.W) (hτ : ∀ l < P.T, P.τ l = l ∧ P.τ' l = l)
    (hpos : ∀ c < P.W, pos c < N ∧ pos c ≡ c / t' * V [MOD N])
    (hρ : ∀ c < P.W, ∃ k, 0 < k ∧ P.ρ c < P.W ∧ P.ρ c % t' = c % t' ∧
      (pos c + k = pos (P.ρ c) ∨ pos c + k = pos (P.ρ c) + N) ∧
      ∀ c' < P.W, c' % t' = c % t' → ¬ (pos c < pos c' ∧ pos c' < pos c + k) ∧ ¬ pos c' + N < pos c + k)
    (hO : (∀ l < P.T, P.O (P.W - 1) l = false) ∨ P.W = t' * N)
    (hI : (∀ c < P.W, P.I c (P.T - 1) = false ∧ P.I (P.ρ' c) (P.T - 1) = false) ∨
      ∀ c < P.W, P.ρ' c < P.W ∧ P.ρ' c • a + t • b = c • a) : P.Fits a b := by
  have ht := F.posT
  have ht' := F.posT'
  have hN := F.posN
  have inj : ∀ c < P.W, ∀ l < P.T, ∀ c' < P.W, ∀ l' < P.T, gridNote a b c l = gridNote a b c' l' → c = c' ∧ l = l' :=
    fun c hc l hl c' hc' l' hl' h => F.inj hWs hc (hT ▸ hl) hc' (hT ▸ hl') h
  have turn : (t' * N) • a = 0 := by rw [← F.ordA]; exact addOrderOf_nsmul_eq_zero a
  refine ⟨inj, fun l hl => ⟨t' * N - P.W, ?_, fun i hi c hc l' hl' h => ?_⟩, fun c hc => ?_, fun x => ?_, fun x => ?_,
      ?_, ?_⟩
  · rw [(hτ l hl).1]
    unfold gridNote
    rw [add_right_comm, ← add_smul, show P.W - 1 + (t' * N - P.W + 1) = t' * N by omega, turn, zero_smul]
  · have h1 : gridNote a b (P.W - 1 + (i + 1)) l = gridNote a b c l' := by
      rw [← h]; unfold gridNote; rw [add_smul, add_right_comm]
    have := F.inj (W := t' * N) le_rfl (by omega) (hT ▸ hl) (by omega) (hT ▸ hl') h1
    omega
  · obtain ⟨k, hk, hc1, hc2, hc3, hc4⟩ := hρ c hc
    have p1 := hpos c hc
    have p2 := hpos _ hc1
    have hkN : k ≤ N := by have := (hc4 c hc rfl).2; omega
    have hkt : (k - 1) * t + t = k * t := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp; ring
    refine ⟨(k - 1) * t, ?_, fun i hi c' hc' l hl h => ?_⟩
    · have h1 : c • a + (k * t) • b = P.ρ c • a := (F.hit p1.2 p2.2).2 ⟨hc2.symm, by
        rcases hc3 with h | h
        · rw [h]
        · rw [h]; exact (Nat.add_mod_right _ _)⟩
      unfold gridNote
      rw [zero_smul, add_zero, ← h1, add_assoc, ← add_smul, show P.T - 1 + ((k - 1) * t + 1) = k * t by omega]
    ·
      have h1 : c • a + (t + i) • b = c' • a + l • b := by
        have h2 : gridNote a b c (P.T - 1) + (i + 1) • b = c • a + (t + i) • b := by
          unfold gridNote; rw [add_assoc, ← add_smul, show P.T - 1 + (i + 1) = t + i by omega]
        exact h2.symm.trans h
      have h2 : l ≤ t + i := by omega
      obtain ⟨k', hk'⟩ := (Nat.modEq_iff_dvd' h2).1 (F.row _ _ _ _ h1).symm
      have h3 : t + i = k' * t + l := by rw [mul_comm]; omega
      rw [h3, add_smul, ← add_assoc] at h1
      obtain ⟨h4, h5⟩ := (F.hit p1.2 (hpos c' hc').2).1 (add_right_cancel h1)
      have h6 : 0 < k' := by rcases Nat.eq_zero_or_pos k' with rfl | h; · omega
                             · exact h
      have h7 : k' < k := by
        by_contra h
        have : k * t ≤ k' * t := Nat.mul_le_mul_right _ (by omega)
        omega
      have h8 := hc4 c' hc' h4.symm
      have p3 := (hpos c' hc').1
      have h9 : pos c + k' = pos c' ∨ pos c + k' = pos c' + N := by
        rcases lt_or_ge (pos c + k') N with h | h
        · exact .inl (h5.eq_of_lt_of_lt h p3)
        · right
          have : (pos c + k' - N) ≡ pos c' [MOD N] := by
            refine Nat.ModEq.trans ?_ h5
            conv_rhs => rw [← Nat.sub_add_cancel h]
            exact (Nat.add_mod_right _ _).symm
          have := this.eq_of_lt_of_lt (by omega) p3
          omega
      omega
  · obtain ⟨i, j, hj, h⟩ := exists_grid F.span x
    obtain ⟨i', h'⟩ := back a x (j • b) i h
    exact ⟨i', 0, by omega, j, by rw [hT, ← F.idxA]; exact hj, by rw [h']; unfold gridNote; rw [zero_smul, zero_add]⟩
  · obtain ⟨i, j, hj, h⟩ := exists_grid (a := b) (b := a) (by rw [Set.pair_comm]; exact F.span) x
    obtain ⟨i', h'⟩ := back b x (j • a) i h
    rw [F.idxB] at hj
    exact ⟨i', j, by omega, 0, by omega, by rw [h']; unfold gridNote; rw [zero_smul, add_zero]⟩
  · rcases hO with h | h
    · exact .inl fun l hl => ⟨h l hl, by rw [(hτ l hl).2]; exact h l hl⟩
    · refine .inr fun l hl => ?_
      rw [(hτ l hl).2]
      refine ⟨hl, ?_⟩
      unfold gridNote
      rw [add_right_comm, ← succ_nsmul, show P.W - 1 + 1 = t' * N by have := Nat.mul_pos ht' hN; omega, turn, zero_smul]
  · refine hI.imp id fun h c hc => ⟨(h c hc).1, ?_⟩
    have := (h c hc).2
    unfold gridNote
    rw [add_assoc, ← succ_nsmul, show P.T - 1 + 1 = t by omega, this, zero_smul, add_zero]
end Frame
end SimpleGraph
end
section
namespace SimpleGraph.GridPattern
variable {P : GridPattern}
def lift (q m j : ℕ) : ℕ := if j ≤ q then j else j + m
def insert (P : GridPattern) (q m : ℕ) (O I : ℕ → ℕ → Bool) : GridPattern where
  W := P.W
  T := P.T + m
  ρ := P.ρ
  ρ' := P.ρ'
  τ l := if l ≤ q then lift q m (P.τ l) else if l ≤ q + m then l else lift q m (P.τ (l - m))
  τ' l := if l ≤ q then lift q m (P.τ' l) else if l ≤ q + m then l else lift q m (P.τ' (l - m))
  O c l := if l ≤ q then P.O c l else if l ≤ q + m then O c (l - (q + 1)) else P.O c (l - m)
  I c l := if l ≤ q then P.I c l else if l ≤ q + m then I c (l - (q + 1)) else P.I c (l - m)
section
variable {q m : ℕ} {O I : ℕ → ℕ → Bool}
theorem lift_of_le {j : ℕ} (h : j ≤ q) : lift q m j = j := if_pos h
theorem lift_of_lt {j : ℕ} (h : q < j) : lift q m j = j + m := if_neg (by omega)
theorem insert_O_lift (c l : ℕ) : (P.insert q m O I).O c (lift q m l) = P.O c l := by
  rcases le_or_gt l q with h | h
  · simp [insert, lift_of_le h, h]
  · simp [insert, lift_of_lt h, show ¬ l + m ≤ q by omega, show ¬ l ≤ q by omega]
theorem insert_I_lift (c l : ℕ) : (P.insert q m O I).I c (lift q m l) = P.I c l := by
  rcases le_or_gt l q with h | h
  · simp [insert, lift_of_le h, h]
  · simp [insert, lift_of_lt h, show ¬ l + m ≤ q by omega, show ¬ l ≤ q by omega]
theorem insert_τ_lift (l : ℕ) : (P.insert q m O I).τ (lift q m l) = lift q m (P.τ l) := by
  rcases le_or_gt l q with h | h
  · simp [insert, lift_of_le h, h]
  · simp [insert, lift_of_lt h, show ¬ l + m ≤ q by omega, show ¬ l ≤ q by omega]
theorem insert_τ'_lift (l : ℕ) : (P.insert q m O I).τ' (lift q m l) = lift q m (P.τ' l) := by
  rcases le_or_gt l q with h | h
  · simp [insert, lift_of_le h, h]
  · simp [insert, lift_of_lt h, show ¬ l + m ≤ q by omega, show ¬ l ≤ q by omega]
theorem insert_O_new (c : ℕ) {i : ℕ} (hi : i < m) : (P.insert q m O I).O c (q + 1 + i) = O c i := by
  simp [insert, show ¬ q + 1 + i ≤ q by omega, show q + 1 + i ≤ q + m by omega]
theorem insert_I_new (c : ℕ) {i : ℕ} (hi : i < m) : (P.insert q m O I).I c (q + 1 + i) = I c i := by
  simp [insert, show ¬ q + 1 + i ≤ q by omega, show q + 1 + i ≤ q + m by omega]
theorem insert_τ_new {i : ℕ} (hi : i < m) : (P.insert q m O I).τ (q + 1 + i) = q + 1 + i := by
  simp [insert, show ¬ q + 1 + i ≤ q by omega, show q + 1 + i ≤ q + m by omega]
theorem insert_τ'_new {i : ℕ} (hi : i < m) : (P.insert q m O I).τ' (q + 1 + i) = q + 1 + i := by
  simp [insert, show ¬ q + 1 + i ≤ q by omega, show q + 1 + i ≤ q + m by omega]
theorem insert_Ol_lift (c l : ℕ) : (P.insert q m O I).Ol c (lift q m l) = P.Ol c l := by
  unfold Ol
  split_ifs with h
  · rw [insert_τ'_lift, insert_O_lift]; rfl
  · exact insert_O_lift _ _
theorem row_cases {l : ℕ} (hl : l < P.T + m) (hq : q < P.T) :
    (∃ j < P.T, l = lift q m j) ∨ ∃ i < m, l = q + 1 + i := by
  rcases le_or_gt l q with h | h
  · exact .inl ⟨l, by omega, (lift_of_le h).symm⟩
  rcases le_or_gt l (q + m) with h' | h'
  · exact .inr ⟨l - (q + 1), by omega, by omega⟩
  · exact .inl ⟨l - m, by omega, by rw [lift_of_lt (by omega)]; omega⟩
theorem lift_lt {j : ℕ} (hj : j < P.T) : lift q m j < P.T + m := by unfold lift; split_ifs <;> omega
theorem insert_Id_lift (hm : 0 < m) (hq : q + 1 < P.T) (htop : ∀ c < P.W,
    I c (m - 1) = P.I c q) {c l : ℕ} (hc : c < P.W) :
    (P.insert q m O I).Id c (lift q m l) = P.Id c l := by
  rcases Nat.eq_zero_or_pos l with rfl | h0
  · rw [lift_of_le (Nat.zero_le q)]
    simp only [Id, ite_true]
    have : (P.insert q m O I).T - 1 = lift q m (P.T - 1) := by
      rw [lift_of_lt (by omega)]; change P.T + m - 1 = _; omega
    rw [this]
    exact insert_I_lift _ _
  rcases lt_trichotomy l (q + 1) with h | rfl | h
  · rw [lift_of_le (by omega), Id, Id, if_neg h0.ne', if_neg h0.ne', ← lift_of_le (m := m) (by
      omega : l - 1 ≤ q),
      insert_I_lift, lift_of_le (by omega)]
  · rw [lift_of_lt (by omega), Id, Id, if_neg (by omega), if_neg (by omega),
      show q + 1 + m - 1 = q + 1 + (m - 1) by omega, insert_I_new _ (by omega), htop c hc, Nat.add_sub_cancel]
  · rw [lift_of_lt (by omega), Id, Id, if_neg (by omega), if_neg (by omega),
      show l + m - 1 = lift q m (l - 1) by rw [lift_of_lt (by omega)]; omega, insert_I_lift]
theorem Good.insert (hP : P.Good) (hm : 0 < m) (hq : q + 1 < P.T) (htop : ∀ c < P.W, I c (m - 1) = P.I c q)
    (htwo : ∀ c < P.W, ∀ i < m,
      (O c i && (if c = 0 then O (P.W - 1) i else O (c - 1) i)) = false ∧
      (I c i && (if i = 0 then P.I c q else I c (i - 1))) = false ∧
      (O c i || (if c = 0 then O (P.W - 1) i else O (c - 1) i)) = (I c i || (if i = 0 then P.I c q else I c (i - 1))))
    (hthrough : ∀ c < P.W, P.I c q = false → (P.insert q m O I).Linked (true, c, q) (true, c, q + 1 + m))
    (hnew : ∀ e, ∀ c < P.W, ∀ i < m, ∃ e', ∃ c' < P.W, ∃ l < P.T,
      (P.insert q m O I).Linked (e, c, q + 1 + i) (e', c', lift q m l)) :
    (P.insert q m O I).Good := by
  have hT : (P.insert q m O I).T = P.T + m := rfl
  have hW : (P.insert q m O I).W = P.W := rfl
  have hlink : ∀ x y, P.Linked x y → (P.insert q m O I).Linked (x.1, x.2.1, lift q m x.2.2) (y.1, y.2.1,
      lift q m y.2.2) := by
    intro x y h
    induction h with
    | refl x => exact .refl _
    | symm x y _ h => exact Linked.symm h
    | trans x y z _ _ h h' => exact Linked.trans h h'
    | rel x y h =>
      rcases h with @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩
      · have := Link.outer (P := P.insert q m O I) hc (lift_lt hl) (by rw [insert_O_lift]; exact h)
        unfold right at this ⊢
        rw [hW, insert_τ_lift] at this
        split_ifs at this ⊢ <;> exact .rel _ _ this
      · rcases eq_or_ne l q with rfl | hlq
        · have h1 := hthrough c hc h
          unfold up
          rw [if_pos hq]
          change (P.insert l m O I).Linked (true, c, lift l m l) (true, c, lift l m (l + 1))
          rwa [lift_of_le le_rfl, lift_of_lt (by omega)]
        · have := Link.inner (P := P.insert q m O I) hc (lift_lt hl) (by rw [insert_I_lift]; exact h)
          unfold up at this ⊢
          rw [hT] at this
          have h2 : lift q m l + 1 < P.T + m ↔ l + 1 < P.T := by unfold lift; split_ifs <;> omega
          have h3 : lift q m l + 1 = lift q m (l + 1) := by unfold lift; split_ifs <;> omega
          have h4 : lift q m 0 = 0 := lift_of_le (Nat.zero_le q)
          by_cases h5 : l + 1 < P.T
          · rw [if_pos (h2.2 h5), h3] at this
            rw [if_pos h5]
            exact .rel _ _ this
          · rw [if_neg (mt h2.1 h5)] at this
            rw [if_neg h5]
            change (P.insert q m O I).Linked (true, c, lift q m l) (true, P.ρ c, lift q m 0)
            rw [h4]
            exact .rel _ _ this
      · exact .rel _ _ (.spoke hc (lift_lt hl) (by rw [insert_O_lift, insert_Ol_lift]; exact h))
  refine ⟨hP.posW, by rw [hT]; omega, hP.ρ_lt, fun l hl => ?_, fun c hc l hl => ?_, fun e c hc l hl => ?_⟩
  · rcases row_cases (by rwa [hT] at hl) (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_τ_lift]; exact lift_lt (hP.τ_lt j hj)
    · rw [insert_τ_new hi]; exact hl
  · rcases row_cases (by rwa [hT] at hl) (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_O_lift, insert_Ol_lift, insert_I_lift, insert_Id_lift hm hq htop hc]
      exact hP.two c hc j hj
    · have h1 : (P.insert q m O I).Ol c (q + 1 + i) = if c = 0 then O (P.W - 1) i else O (c - 1) i := by
        unfold Ol
        rw [insert_τ'_new hi, insert_O_new _ hi, insert_O_new _ hi]; rfl
      have h2 : (P.insert q m O I).Id c (q + 1 + i) = if i = 0 then P.I c q else I c (i - 1) := by
        unfold Id
        rw [if_neg (by omega)]
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [if_pos rfl, show q + 1 + 0 - 1 = lift q m q by rw [lift_of_le le_rfl]; omega, insert_I_lift]
        · rw [if_neg h0.ne', show q + 1 + i - 1 = q + 1 + (i - 1) by omega, insert_I_new _ (by omega)]
      rw [insert_O_new _ hi, insert_I_new _ hi, h1, h2]
      exact htwo c hc i hi
  · have old : ∀ e, ∀ c < P.W, ∀ j < P.T, (P.insert q m O I).Linked (e, c, lift q m j) (false, 0, 0) :=
      fun e c hc j hj => by
        have := hlink _ _ (hP.linked e c hc j hj)
        rwa [show lift q m 0 = 0 from lift_of_le (Nat.zero_le q)] at this
    rcases row_cases (by rwa [hT] at hl) (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact old e c hc j hj
    · obtain ⟨e', c', hc', l', hl', h⟩ := hnew e c hc i hi
      exact h.trans (old e' c' hc' l' hl')
end
def fourO (x c i : ℕ) : Bool := if i = 0 ∨ i = 3 then c = x else c + 1 = x
def fourI (x c i : ℕ) : Bool := if i = 1 then c + 1 = x ∨ c = x else if i = 3 then c = x ∨ c = x + 1 else false
theorem Good.four (hP : P.Good) {q x : ℕ} (hx : 1 ≤ x) (hxW : x + 1 < P.W) (hq : q + 1 < P.T)
    (h : ∀ c < P.W, P.I c q = decide (c = x ∨ c = x + 1)) : (P.insert q 4 (fourO x) (fourI x)).Good := by
  obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  set Q := P.insert q 4 (fourO (x + 1)) (fourI (x + 1)) with hQ
  have hT : Q.T = P.T + 4 := rfl
  have hW : Q.W = P.W := rfl
  have row : ∀ i < 4, ∀ c < P.W, ∀ c' < P.W, Q.Linked (false, c, q + 1 + i) (false, c', q + 1 + i) :=
    fun i hi c hc c' hc' => by
      refine linked_row (z := if i = 0 ∨ i = 3 then x + 1 else x) (show q + 1 + i < P.T + 4 by omega) (insert_τ_new hi)
        (fun c _ h1 => ?_) hc hc'
      rw [insert_O_new _ hi, fourO] at h1
      split_ifs at h1 ⊢ <;> simpa using h1
  have spoke : ∀ i < 4, ∀ c < P.W, (c = (if i = 0 ∨ i = 3 then x + 1 else x) ∨ c =
      (if i = 0 ∨ i = 3 then x + 1 else x) + 1) →
      Q.Linked (false, c, q + 1 + i) (true, c, q + 1 + i) := fun i hi c hc h1 => by
    refine linked_spoke hc (by omega) ?_
    unfold Ol
    rw [insert_τ'_new hi, insert_O_new _ hi, insert_O_new _ hi, insert_O_new _ hi]
    unfold fourO
    split_ifs at h1 ⊢ <;> simp <;> omega
  have line : ∀ i < 4, ∀ c < P.W, fourI (x + 1) c i = false → Q.Linked (true, c, q + 1 + i) (true, c, q + 1 + i + 1) :=
    fun i hi c hc h1 => linked_inner hc (by omega) (by rw [insert_I_new _ hi]; exact h1)
  have foot : ∀ c < P.W, P.I c q = false → Q.Linked (true, c, q) (true, c, q + 1) := fun c hc h1 =>
    linked_inner hc (by omega) (by
      have h2 := insert_I_lift (P := P) (q := q) (m := 4) (O := fourO (x + 1)) (I := fourI (x + 1)) c q
      rw [lift_of_le le_rfl] at h2; exact h2.trans h1)
  have s00 := spoke 0 (by omega) (x + 1) (by omega) (by simp)
  have s01 := spoke 0 (by omega) (x + 2) (by omega) (by simp)
  have s10 := spoke 1 (by omega) x (by omega) (by simp)
  have s11 := spoke 1 (by omega) (x + 1) (by omega) (by simp)
  have s20 := spoke 2 (by omega) x (by omega) (by simp)
  have s21 := spoke 2 (by omega) (x + 1) (by omega) (by simp)
  have s30 := spoke 3 (by omega) (x + 1) (by omega) (by simp)
  have s31 := spoke 3 (by omega) (x + 2) (by omega) (by simp)
  have l0 : ∀ c < P.W, Q.Linked (true, c, q + 1 + 0) (true, c, q + 1 + 1) := fun c hc => line 0 (by omega) c hc (by
      simp [fourI])
  have l2 : ∀ c < P.W, Q.Linked (true, c, q + 1 + 2) (true, c, q + 1 + 3) := fun c hc => line 2 (by omega) c hc (by
      simp [fourI])
  have l1 : ∀ c < P.W, c ≠ x → c ≠ x + 1 → Q.Linked (true, c, q + 1 + 1) (true, c, q + 1 + 2) := fun c hc h1 h2 =>
    line 1 (by omega) c hc (by simp [fourI]; omega)
  have l3 : ∀ c < P.W, c ≠ x + 1 → c ≠ x + 2 → Q.Linked (true, c, q + 1 + 3) (true, c, q + 1 + 4) := fun c hc h1 h2 =>
    line 3 (by omega) c hc (by simp [fourI]; omega)
  have r01 : Q.Linked (false, x + 1, q + 1 + 0) (false, x + 1, q + 1 + 1) :=
    (s00.trans (l0 _ (by omega))).trans s11.symm
  have r23 : Q.Linked (false, x + 1, q + 1 + 2) (false, x + 1, q + 1 + 3) :=
    (s21.trans (l2 _ (by omega))).trans s30.symm
  have r03 : Q.Linked (false, x + 2, q + 1 + 0) (false, x + 2, q + 1 + 3) :=
    (((s01.trans (l0 _ (by omega))).trans (l1 _ (by omega) (by omega) (by omega))).trans (l2 _ (by
        omega))).trans s31.symm
  have hub : ∀ i < 4, ∀ c < P.W, Q.Linked (false, c, q + 1 + i) (false, 0, q + 1 + 0) := fun i hi c hc => by
    have g0 := row 0 (by omega) (x + 1) (by omega) 0 (by omega)
    have g3 : Q.Linked (false, x + 2, q + 1 + 3) (false, 0, q + 1 + 0) :=
      r03.symm.trans (row 0 (by omega) (x + 2) (by omega) 0 (by omega))
    interval_cases i
    · exact row 0 (by omega) c hc 0 (by omega)
    · exact (row 1 (by omega) c hc (x + 1) (by omega)).trans (r01.symm.trans g0)
    · exact (row 2 (by omega) c hc (x + 1) (by omega)).trans
        (r23.trans ((row 3 (by omega) (x + 1) (by omega) (x + 2) (by omega)).trans g3))
    · exact (row 3 (by omega) c hc (x + 2) (by omega)).trans g3
  have down : Q.Linked (false, 0, q + 1 + 0) (true, x, q) :=
    (((foot x (by omega) (by rw [h x (by omega)]; simp; omega)).trans (l0 x (by omega))).trans
      (s10.symm.trans (hub 1 (by omega) x (by omega)))).symm
  refine hP.insert (by omega) hq (fun c hc => ?_) (fun c hc i hi => ?_) (fun c hc h1 => ?_) (fun e c hc i hi => ?_)
  · rw [h c hc]; simp [fourI]
  · rw [h c hc]
    interval_cases i <;> rcases c with _ | c <;> refine ⟨?_, ?_, ?_⟩ <;> rw [Bool.eq_iff_iff] <;>
      simp [fourO, fourI] <;> omega
  ·
    rw [h c hc] at h1
    have h2 : c ≠ x + 1 ∧ c ≠ x + 2 := by simpa using h1
    rcases eq_or_ne c x with rfl | h3
    · exact ((down.symm.trans (hub 2 (by omega) c hc).symm).trans s20).trans ((l2 c hc).trans (l3 c hc h2.1 h2.2))
    · exact ((((foot c hc (by rw [h c hc]; simpa using h2)).trans (l0 c hc)).trans (l1 c hc h3 h2.1)).trans
        (l2 c hc)).trans
        (l3 c hc h2.1 h2.2)
  · have far : ∀ i < 4, ∀ c < P.W, ∃ e', ∃ c' < P.W, ∃ l < P.T, Q.Linked (true, c, q + 1 + i) (e', c', lift q 4 l) := by
      intro i hi c hc
      have via : Q.Linked (true, c, q + 1 + i) (false, 0, q + 1 + 0) →
          ∃ e', ∃ c' < P.W, ∃ l < P.T, Q.Linked (true, c, q + 1 + i) (e', c', lift q 4 l) := fun h1 =>
        ⟨true, x, by omega, q, by omega, by rw [lift_of_le le_rfl]; exact h1.trans down⟩
      by_cases h2 : c = x ∨ c = x + 1 ∨ c = x + 2
      · refine via ?_
        rcases h2 with rfl | rfl | rfl <;> interval_cases i
        · exact (l0 _ hc).trans (s10.symm.trans (hub 1 (by omega) _ hc))
        · exact s10.symm.trans (hub 1 (by omega) _ hc)
        · exact s20.symm.trans (hub 2 (by omega) _ hc)
        · exact (l2 _ hc).symm.trans (s20.symm.trans (hub 2 (by omega) _ hc))
        · exact s00.symm.trans (hub 0 (by omega) _ hc)
        · exact s11.symm.trans (hub 1 (by omega) _ hc)
        · exact s21.symm.trans (hub 2 (by omega) _ hc)
        · exact s30.symm.trans (hub 3 (by omega) _ hc)
        · exact s01.symm.trans (hub 0 (by omega) _ hc)
        · exact (l0 _ hc).symm.trans (s01.symm.trans (hub 0 (by omega) _ hc))
        · exact (l2 _ hc).trans (s31.symm.trans (hub 3 (by omega) _ hc))
        · exact s31.symm.trans (hub 3 (by omega) _ hc)
      · have f := foot c hc (by rw [h c hc]; simp; omega)
        refine ⟨true, c, hc, q, by omega, ?_⟩
        rw [lift_of_le le_rfl]
        interval_cases i
        · exact f.symm
        · exact (f.trans (l0 c hc)).symm
        · exact ((f.trans (l0 c hc)).trans (l1 c hc (by omega) (by omega))).symm
        · exact (((f.trans (l0 c hc)).trans (l1 c hc (by omega) (by omega))).trans (l2 c hc)).symm
    cases e
    · exact ⟨true, x, by omega, q, by omega, by rw [lift_of_le le_rfl]; exact (hub i hi c hc).trans down⟩
    · exact far i hi c hc
theorem Good.two_rows (hP : P.Good) (hW3 : P.W = 3) {q : ℕ} (hq : q + 1 < P.T) (h : ∀ c < 3, P.I c q = decide (c = 1)) :
    (P.insert q 2 (fun c _ => c = 1) (fun c i => if i = 0 then c = 2 else c = 1)).Good := by
  set O : ℕ → ℕ → Bool := fun c _ => c = 1
  set I : ℕ → ℕ → Bool := fun c i => if i = 0 then c = 2 else c = 1
  set Q := P.insert q 2 O I with hQ
  have hT : Q.T = P.T + 2 := rfl
  have hW : Q.W = 3 := hW3
  have row : ∀ i < 2, ∀ c < 3, ∀ c' < 3, Q.Linked (false, c, q + 1 + i) (false, c', q + 1 + i) :=
    fun i hi c hc c' hc' => by
      refine linked_row (z := 1) (show q + 1 + i < P.T + 2 by omega) (insert_τ_new hi) (fun c _ h1 => ?_)
        (show c < P.W by omega) (show c' < P.W by omega)
      rw [insert_O_new _ hi] at h1
      simpa [O] using h1
  have spoke : ∀ i < 2, ∀ c < 3, c ≠ 0 → Q.Linked (false, c, q + 1 + i) (true, c, q + 1 + i) := fun i hi c hc h1 => by
    refine linked_spoke (by omega) (by omega) ?_
    unfold Ol
    rw [insert_τ'_new hi, insert_O_new _ hi, insert_O_new _ hi, insert_O_new _ hi, if_neg h1]
    simp only [O, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have line : ∀ i < 2, ∀ c < 3, I c i = false → Q.Linked (true, c, q + 1 + i) (true, c, q + 1 + i + 1) :=
    fun i hi c hc h1 => linked_inner (by omega) (by omega) (by rw [insert_I_new _ hi]; exact h1)
  have foot : ∀ c < 3, c ≠ 1 → Q.Linked (true, c, q) (true, c, q + 1) := fun c hc h1 =>
    linked_inner (by omega) (by omega) (by
      have h2 := insert_I_lift (P := P) (q := q) (m := 2) (O := O) (I := I) c q
      rw [lift_of_le le_rfl] at h2; exact h2.trans (by rw [h c hc]; simpa using h1))
  have f0 := foot 0 (by omega) (by omega)
  have f2 := foot 2 (by omega) (by omega)
  have a0 : Q.Linked (true, 0, q + 1 + 0) (true, 0, q + 1 + 1) := line 0 (by omega) 0 (by omega) (by simp [I])
  have a1 : Q.Linked (true, 1, q + 1 + 0) (true, 1, q + 1 + 1) := line 0 (by omega) 1 (by omega) (by simp [I])
  have b0 : Q.Linked (true, 0, q + 1 + 1) (true, 0, q + 1 + 2) := line 1 (by omega) 0 (by omega) (by simp [I])
  have b2 : Q.Linked (true, 2, q + 1 + 1) (true, 2, q + 1 + 2) := line 1 (by omega) 2 (by omega) (by simp [I])
  have s01 := spoke 0 (by omega) 1 (by omega) (by omega)
  have s02 := spoke 0 (by omega) 2 (by omega) (by omega)
  have s11 := spoke 1 (by omega) 1 (by omega) (by omega)
  have s12 := spoke 1 (by omega) 2 (by omega) (by omega)
  have r0 : ∀ c < 3, Q.Linked (false, c, q + 1 + 0) (true, 2, q) := fun c hc =>
    ((row 0 (by omega) c hc 2 (by omega)).trans s02).trans f2.symm
  have r1 : ∀ c < 3, Q.Linked (false, c, q + 1 + 1) (true, 2, q) := fun c hc =>
    (((row 1 (by omega) c hc 1 (by omega)).trans s11).trans a1.symm).trans (s01.symm.trans (r0 1 (by omega)))
  refine hP.insert (by omega) hq (fun c hc => ?_) (fun c hc i hi => ?_) (fun c hc h1 => ?_) (fun e c hc i hi => ?_)
  · rw [h c (by omega)]; simp [I]
  · rw [h c (by omega), hW3]
    rw [hW3] at hc
    interval_cases c <;> interval_cases i <;> decide
  · rw [hW3] at hc
    rw [h c hc] at h1
    have h2 : c ≠ 1 := by simpa using h1
    interval_cases c
    · exact (f0.trans a0).trans b0
    · exact absurd rfl h2
    · exact (r1 2 (by omega)).symm.trans (s12.trans b2)
  · rw [hW3] at hc ⊢
    have two : ∀ {x}, Q.Linked x (true, 2, q) → ∃ e', ∃ c' < 3, ∃ l < P.T, Q.Linked x (e', c', lift q 2 l) := fun h1 =>
      ⟨true, 2, by omega, q, by omega, by rw [lift_of_le le_rfl]; exact h1⟩
    have zero : ∀ {x}, Q.Linked x (true, 0, q) → ∃ e', ∃ c' < 3, ∃ l < P.T, Q.Linked x (e', c', lift q 2 l) := fun h1 =>
      ⟨true, 0, by omega, q, by omega, by rw [lift_of_le le_rfl]; exact h1⟩
    cases e
    · interval_cases i
      · exact two (r0 c hc)
      · exact two (r1 c hc)
    · interval_cases i <;> interval_cases c
      · exact zero f0.symm
      · exact two (s01.symm.trans (r0 1 (by omega)))
      · exact two (s02.symm.trans (r0 2 (by omega)))
      · exact zero (f0.trans a0).symm
      · exact two (s11.symm.trans (r1 1 (by omega)))
      · exact two (s12.symm.trans (r1 2 (by omega)))
def transpose (P : GridPattern) : GridPattern where
  W := P.T
  T := P.W
  ρ := P.τ
  ρ' := P.τ'
  τ := P.ρ
  τ' := P.ρ'
  O c l := P.I l c
  I c l := P.O l c
theorem Good.transpose (hP : P.Good) : P.transpose.Good := by
  have hOl : ∀ c l, P.transpose.Ol c l = P.Id l c := fun c l => rfl
  have hId : ∀ c l, P.transpose.Id c l = P.Ol l c := fun c l => rfl
  have hlink : ∀ x y, P.Linked x y → P.transpose.Linked (!x.1, x.2.2, x.2.1) (!y.1, y.2.2, y.2.1) := by
    intro x y h
    induction h with
    | refl x => exact .refl _
    | symm x y _ h => exact Linked.symm h
    | trans x y z _ _ h h' => exact Linked.trans h h'
    | rel x y h =>
      rcases h with @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩
      · have := Link.inner (P := P.transpose) hl hc h
        unfold up at this
        unfold right
        change P.transpose.Link _ (true, if c + 1 < P.W then (l, c + 1) else (P.τ l, 0)) at this
        split_ifs at this ⊢ <;> exact .rel _ _ this
      · have := Link.outer (P := P.transpose) hl hc h
        unfold right at this
        unfold up
        change P.transpose.Link _ (false, if l + 1 < P.T then (l + 1, c) else (0, P.ρ c)) at this
        split_ifs at this ⊢ <;> exact .rel _ _ this
      · refine Linked.symm (.rel _ _ (.spoke hl hc ?_))
        rw [hOl]
        change (P.I c l || P.Id c l) = true
        rw [← (hP.two c hc l hl).2.2]; exact h
  refine ⟨hP.posT, hP.posW, hP.τ_lt, hP.ρ_lt, fun c hc l hl => ?_, fun e c hc l hl => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hP.two l hl c hc
    exact ⟨h2, h1, h3.symm⟩
  ·
    have h1 := hlink _ _ (hP.linked (!e) l hl c hc)
    have h2 := hlink _ _ (hP.linked true 0 hP.posW 0 hP.posT)
    rw [Bool.not_not] at h1
    exact Linked.trans h1 (Linked.symm h2)
end SimpleGraph.GridPattern
end
section
namespace SimpleGraph
namespace GridPattern
structure Shape (P : GridPattern) (W T : ℕ) (ρ ρ' : ℕ → ℕ) : Prop where
  good : P.Good
  W_eq : P.W = W
  T_eq : P.T = T
  τ : ∀ l < T, P.τ l = l ∧ P.τ' l = l
  ρ : ∀ c < W, P.ρ c = ρ c ∧ P.ρ' c = ρ' c
def Right (P : GridPattern) : Prop := ∀ l < P.T, P.O (P.W - 1) l = false
def Top (P : GridPattern) : Prop := ∀ c < P.W, P.I c (P.T - 1) = false
def RowPair (P : GridPattern) (x q : ℕ) : Prop :=
  1 ≤ x ∧ x + 1 < P.W ∧ q + 1 < P.T ∧ ∀ c < P.W, P.I c q = decide (c = x ∨ c = x + 1)
def ColPair (P : GridPattern) (p y : ℕ) : Prop :=
  1 ≤ y ∧ y + 1 < P.T ∧ p + 1 < P.W ∧ ∀ l < P.T, P.O p l = decide (l = y ∨ l = y + 1)
instance (P : GridPattern) : Decidable P.Right := by unfold Right; infer_instance
instance (P : GridPattern) : Decidable P.Top := by unfold Top; infer_instance
instance (P : GridPattern) (x q : ℕ) : Decidable (P.RowPair x q) := by unfold RowPair; infer_instance
instance (P : GridPattern) (p y : ℕ) : Decidable (P.ColPair p y) := by unfold ColPair; infer_instance
variable {P : GridPattern} {W T : ℕ} {ρ ρ' : ℕ → ℕ}
theorem Shape.congr {σ σ' : ℕ → ℕ} (h : Shape P W T ρ ρ') (h' : ∀ c < W, ρ c = σ c ∧ ρ' c = σ' c) : Shape P W T σ σ' :=
  ⟨h.good, h.W_eq, h.T_eq, h.τ, fun c hc => ⟨(h.ρ c hc).1.trans (h' c hc).1, (h.ρ c hc).2.trans (h' c hc).2⟩⟩
private theorem shape_insert {q m : ℕ} {O I : ℕ → ℕ → Bool} (h : Shape P W T ρ ρ') (hq : q < P.T)
    (hg : (P.insert q m O I).Good) : Shape (P.insert q m O I) W (T + m) ρ ρ' := by
  refine ⟨hg, h.W_eq, congrArg (· + m) h.T_eq, fun l hl => ?_, h.ρ⟩
  rcases row_cases (P := P) (by rw [h.T_eq]; exact hl) hq with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [insert_τ_lift, insert_τ'_lift, (h.τ j (h.T_eq ▸ hj)).1, (h.τ j (h.T_eq ▸ hj)).2]; exact ⟨rfl, rfl⟩
  · exact ⟨insert_τ_new hi, insert_τ'_new hi⟩
theorem Shape.row_step (h : Shape P W T ρ ρ') {x q : ℕ} (hr : RowPair P x q) :
    ∃ Q, Shape Q W (T + 4) ρ ρ' ∧ RowPair Q x q ∧ (Right P → Right Q) ∧ (Top P → Top Q) ∧
      ∀ p y, ColPair P p y → p ≠ x → p + 1 ≠ x → q ≠ y → ∃ y', q ≠ y' ∧ ColPair Q p y' := by
  obtain ⟨hx, hxW, hq, hI⟩ := hr
  refine ⟨P.insert q 4 (fourO x) (fourI x), shape_insert h (by omega) (h.good.four hx hxW hq hI),
    ⟨hx, hxW, by change q + 1 < P.T + 4; omega, fun c hc => ?_⟩, fun hR l hl => ?_, fun hT c hc => ?_,
        fun p y hp h1 h2 h3 => ?_⟩
  · have := insert_I_lift (P := P) (q := q) (m := 4) (O := fourO x) (I := fourI x) c q
    rw [lift_of_le le_rfl] at this
    rw [this]; exact hI c hc
  · change (P.insert q 4 (fourO x) (fourI x)).O (P.W - 1) l = false
    rcases row_cases (P := P) hl (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_O_lift]; exact hR j hj
    · rw [insert_O_new _ hi]; unfold fourO; split_ifs <;> simp <;> omega
  · have : (P.insert q 4 (fourO x) (fourI x)).T - 1 = lift q 4 (P.T - 1) := by
      rw [lift_of_lt (by omega)]; change P.T + 4 - 1 = _; omega
    rw [this, insert_I_lift]; exact hT c hc
  · obtain ⟨hy, hy', hpW, hO⟩ := hp
    refine ⟨lift q 4 y, by unfold lift; split_ifs <;> omega, by unfold lift; split_ifs <;> omega, ?_, hpW,
        fun l hl => ?_⟩
    · change _ < P.T + 4; unfold lift; split_ifs <;> omega
    rcases row_cases (P := P) hl (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_O_lift, hO j hj, decide_eq_decide]; unfold lift; split_ifs <;> omega
    · rw [insert_O_new _ hi, Bool.eq_iff_iff]; unfold fourO lift; split_ifs <;> simp <;> omega
def conj (p : ℕ) (ρ : ℕ → ℕ) (c : ℕ) : ℕ
    := if c ≤ p then lift p 4 (ρ c) else if c ≤ p + 4 then c else lift p 4 (ρ (c - 4))
theorem Shape.col_step (h : Shape P W T ρ ρ') {p y : ℕ} (hc : ColPair P p y) :
    ∃ Q, Shape Q (W + 4) T (conj p ρ) (conj p ρ') ∧ ColPair Q p y ∧ (Right P → Right Q) ∧ (Top P → Top Q) := by
  obtain ⟨hy, hyT, hp, hO⟩ := hc
  have hp' : p < P.transpose.T := by change p < P.W; omega
  have hW := h.W_eq
  refine ⟨(P.transpose.insert p 4 (fourO y) (fourI y)).transpose,
    ⟨(h.good.transpose.four hy hyT hp hO).transpose, congrArg (· + 4) h.W_eq, h.T_eq, h.τ, fun c hc => ?_⟩,
    ⟨hy, hyT, by change p + 1 < P.W + 4; omega, fun l hl => ?_⟩, fun hR l hl => ?_, fun hT c hc => ?_⟩
  · change (if c ≤ p then lift p 4 (P.ρ c) else if c ≤ p + 4 then c else lift p 4 (P.ρ (c - 4))) = _ ∧
      (if c ≤ p then lift p 4 (P.ρ' c) else if c ≤ p + 4 then c else lift p 4 (P.ρ' (c - 4))) = _
    unfold conj
    split_ifs with h1 h2
    · rw [(h.ρ c (by omega)).1, (h.ρ c (by omega)).2]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [(h.ρ (c - 4) (by omega)).1, (h.ρ (c - 4) (by omega)).2]; exact ⟨rfl, rfl⟩
  · have := insert_I_lift (P := P.transpose) (q := p) (m := 4) (O := fourO y) (I := fourI y) l p
    rw [lift_of_le le_rfl] at this
    exact this.trans (hO l hl)
  · change (P.transpose.insert p 4 (fourO y) (fourI y)).I l (P.W + 4 - 1) = false
    rw [show P.W + 4 - 1 = lift p 4 (P.W - 1) by rw [lift_of_lt (by omega)]; omega, insert_I_lift]
    exact hR l hl
  · change (P.transpose.insert p 4 (fourO y) (fourI y)).O (P.T - 1) c = false
    rcases row_cases (P := P.transpose) hc hp' with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_O_lift]; exact hT j hj
    · rw [insert_O_new _ hi]; unfold fourO; split_ifs <;> simp <;> omega
theorem Shape.tall (h : Shape P W T ρ ρ') {x q : ℕ} (hr : RowPair P x q) (m : ℕ) :
    ∃ Q, Shape Q W (T + 4 * m) ρ ρ' ∧ RowPair Q x q ∧ (Right P → Right Q) ∧ (Top P → Top Q) ∧
      ∀ p y, ColPair P p y → p ≠ x → p + 1 ≠ x → q ≠ y → ∃ y', q ≠ y' ∧ ColPair Q p y' := by
  induction m with
  | zero => exact ⟨P, h, hr, id, id, fun p y hp _ _ h3 => ⟨y, h3, hp⟩⟩
  | succ m ih =>
    obtain ⟨Q, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨Q', h1', h2', h3', h4', h5'⟩ := h1.row_step h2
    refine ⟨Q', h1', h2', h3' ∘ h3, h4' ∘ h4, fun p y hp e1 e2 e3 => ?_⟩
    obtain ⟨y', e4, hp'⟩ := h5 p y hp e1 e2 e3
    exact h5' p y' hp' e1 e2 e4
theorem Shape.wide {R : ℕ → ℕ → ℕ} (h : Shape P W T (R 0) (R 0)) {p y : ℕ} (hc : ColPair P p y)
    (hR : ∀ k, ∀ c < W + 4 * k + 4, conj p (R k) c = R (k + 1) c) (k : ℕ) :
    ∃ Q, Shape Q (W + 4 * k) T (R k) (R k) ∧ ColPair Q p y ∧ (Right P → Right Q) ∧ (Top P → Top Q) := by
  induction k with
  | zero => exact ⟨P, h, hc, id, id⟩
  | succ k ih =>
    obtain ⟨Q, h1, h2, h3, h4⟩ := ih
    obtain ⟨Q', h1', h2', h3', h4'⟩ := h1.col_step h2
    exact ⟨Q', h1'.congr fun c hc => ⟨hR k c hc, hR k c hc⟩, h2', h3' ∘ h3, h4' ∘ h4⟩
theorem conj_id (p c : ℕ) : conj p id c = c := by unfold conj lift; simp only [id]; split_ifs <;> omega
def drawn (rows : List (List ℕ)) (W : ℕ) (ρ ρ' : ℕ → ℕ) : GridPattern where
  W := W
  T := rows.length
  ρ := ρ
  ρ' := ρ'
  τ l := l
  τ' l := l
  O c l := decide ((rows.getD l []).getD c 0 % 2 = 1)
  I c l := decide ((rows.getD l []).getD c 0 / 2 = 1)
theorem shape_drawn {rows : List (List ℕ)} (h : (drawn rows W ρ ρ').Check) (hT : rows.length = T) :
    Shape (drawn rows W ρ ρ') W T ρ ρ' :=
  ⟨good_of_check h, rfl, hT, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
private theorem grow (rows : List (List ℕ)) {W T x q p y : ℕ}
    (h : (drawn rows W id id).Check ∧ rows.length = T ∧ Right (drawn rows W id id) ∧ Top (drawn rows W id id) ∧
      RowPair (drawn rows W id id) x q ∧ ColPair (drawn rows W id id) p y ∧ p ≠ x ∧ p + 1 ≠ x ∧ q ≠ y) (m k : ℕ) :
    ∃ P, Shape P (W + 4 * k) (T + 4 * m) id id ∧ Right P ∧ Top P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨Q, s, -, r, t, c⟩ := (shape_drawn h1 h2).tall h5 m
  obtain ⟨y', -, c'⟩ := c p y h6 h7 h8 h9
  obtain ⟨Q', s', -, r', t'⟩ := s.wide (R := fun _ => id) c' (fun _ c _ => conj_id p c) k
  exact ⟨Q', s', r' (r h3), t' (t h4)⟩
private theorem big4x5 (m k : ℕ) : ∃ P, Shape P (4 + 4 * k) (5 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0], [0, 3, 2, 0], [0, 1, 0,
      0]] (W := 4) (T := 5) (x := 2) (q := 0) (p := 0) (y := 1) (by decide +kernel) m k
private theorem big4x7 (m k : ℕ) : ∃ P, Shape P (4 + 4 * k) (7 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 3, 2], [0, 0, 1, 0], [0, 3, 2, 0], [0, 1, 0, 0], [0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0,
      0]] (W := 4) (T := 7) (x := 2) (q := 0) (p := 0) (y := 5) (by decide +kernel) m k
private theorem big6x5 (m k : ℕ) : ∃ P, Shape P (6 + 4 * k) (5 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 0, 3, 2], [0, 0, 0, 0, 1, 0], [0, 0, 3, 2, 0, 0], [3, 2, 1, 0, 3, 2], [1, 0, 0, 0, 1,
      0]] (W := 6) (T := 5) (x := 4) (q := 0) (p := 0) (y := 3) (by decide +kernel) m k
private theorem big6x7 (m k : ℕ) : ∃ P, Shape P (6 + 4 * k) (7 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 0, 3, 2], [0, 0, 0, 0, 1, 0], [0, 0, 0, 3, 2, 0], [0, 0, 0, 1, 0, 0], [0, 0, 3, 2, 0, 0], [3, 2, 1, 0,
      0, 0], [1, 0, 0, 0, 0, 0]] (W := 6) (T := 7) (x := 4) (q := 0) (p := 0) (y := 5) (by decide +kernel) m k
private theorem big5x5 (m k : ℕ) : ∃ P, Shape P (5 + 4 * k) (5 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 3, 2], [0, 0, 0, 1, 0], [0, 0, 3, 2, 0], [3, 2, 1, 0, 0], [1, 0, 0, 0,
      0]] (W := 5) (T := 5) (x := 3) (q := 0) (p := 0) (y := 3) (by decide +kernel) m k
private theorem big5x7 (m k : ℕ) : ∃ P, Shape P (5 + 4 * k) (7 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 3, 2], [0, 0, 0, 1, 0], [0, 0, 3, 2, 0], [3, 2, 1, 0, 0], [1, 0, 0, 0, 0], [0, 3, 2, 0, 0], [0, 1, 0,
      0, 0]] (W := 5) (T := 7) (x := 3) (q := 0) (p := 0) (y := 3) (by decide +kernel) m k
private theorem big7x7 (m k : ℕ) : ∃ P, Shape P (7 + 4 * k) (7 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 0, 0, 3, 2], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 3, 2, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 3, 2, 0, 0,
      0], [3, 2, 1, 0, 0, 3, 2], [1, 0, 0, 0, 0, 1, 0]] (W := 7) (T := 7) (x := 5) (q := 0) (p := 0) (y := 5) (by
          decide +kernel) m k
def win (W t c : ℕ) : ℕ := if c + t < W then c + t else if c < t then c else c - t
theorem conj_win {p W t c : ℕ} (h1 : W ≤ p + 1 + t) (h2 : p + 1 ≤ t) (h3 : c < W + 4) :
    conj p (win W t) c = win (W + 4) (t + 4) c := by
  unfold conj win lift; split_ifs <;> omega
private theorem broad (rows : List (List ℕ)) {W t p y : ℕ}
    (h : (drawn rows W (win W t) (win W t)).Check ∧ rows.length = 3 ∧ Right (drawn rows W (win W t) (win W t)) ∧
      Top (drawn rows W (win W t) (win W t)) ∧ ColPair (drawn rows W (win W t)
          (win W t)) p y ∧ W ≤ p + 1 + t ∧ p + 1 ≤ t)
    (k : ℕ) : ∃ P, Shape P (W + 4 * k) 3 (win (W + 4 * k) (t + 4 * k)) (win (W + 4 * k)
        (t + 4 * k)) ∧ Right P ∧ Top P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨Q, s, -, r, t⟩ := (shape_drawn h1 h2).wide (R := fun k => win (W + 4 * k) (t + 4 * k)) h5
    (fun k c hc => conj_win (by omega) (by omega) hc) k
  exact ⟨Q, s, r h3, t h4⟩
private theorem broad8x5 (k : ℕ) : ∃ P, Shape P (8 + 4 * k) 3 (win (8 + 4 * k) (5 + 4 * k))
    (win (8 + 4 * k) (5 + 4 * k)) ∧ Right P ∧ Top P :=
  broad [[0, 0, 0, 0, 0, 0, 3, 2], [3, 2, 0, 3, 2, 0, 1, 0], [1, 0, 0, 1, 0, 0, 0,
      0]] (W := 8) (t := 5) (p := 3) (y := 1) (by decide +kernel) k
private theorem broad8x6 (k : ℕ) : ∃ P, Shape P (8 + 4 * k) 3 (win (8 + 4 * k) (6 + 4 * k))
    (win (8 + 4 * k) (6 + 4 * k)) ∧ Right P ∧ Top P :=
  broad [[0, 0, 0, 0, 3, 2, 0, 0], [3, 2, 3, 2, 1, 0, 3, 2], [1, 0, 1, 0, 0, 0, 1,
      0]] (W := 8) (t := 6) (p := 2) (y := 1) (by decide +kernel) k
private theorem broad11x7 (k : ℕ) : ∃ P, Shape P (11 + 4 * k) 3 (win (11 + 4 * k) (7 + 4 * k))
    (win (11 + 4 * k) (7 + 4 * k)) ∧ Right P ∧ Top P :=
  broad [[0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0], [3, 2, 3, 2, 3, 2, 1, 0, 0, 3, 2], [1, 0, 1, 0, 1, 0, 0, 0, 0, 1,
      0]] (W := 11) (t := 7) (p := 4) (y := 1)
  (by decide +kernel) k
private theorem high (rows : List (List ℕ)) {T : ℕ} (ρ ρ' : ℕ → ℕ)
    (h : (drawn rows 4 ρ ρ').Check ∧ rows.length = T ∧ Right (drawn rows 4 ρ ρ') ∧ Top (drawn rows 4 ρ ρ') ∧
      RowPair (drawn rows 4 ρ ρ') 2 0) (m : ℕ) : ∃ P, Shape P 4 (T + 4 * m) ρ ρ' ∧ Right P ∧ Top P := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨Q, s, -, r, t, -⟩ := (shape_drawn h1 h2).tall h5 m
  exact ⟨Q, s, r h3, t h4⟩
def ofL (L : List ℕ) (c : ℕ) : ℕ := L.getD c 0
private theorem Shape.pairs (h : Shape P 3 T ρ ρ') {q : ℕ} (hq : q + 1 < T) (hr : ∀ c < 3,
    P.I c q = decide (c = 1)) (m : ℕ) :
    ∃ Q, Shape Q 3 (T + 2 * m) ρ ρ' := by
  suffices H : ∃ Q, Shape Q 3 (T + 2 * m) ρ ρ' ∧ ∀ c < 3, Q.I c q = decide (c = 1) from H.imp fun _ h => h.1
  induction m with
  | zero => exact ⟨P, h, hr⟩
  | succ m ih =>
    obtain ⟨Q, h1, h2⟩ := ih
    have h3 : q + 1 < Q.T := by rw [h1.T_eq]; omega
    have h4 := shape_insert h1 (by omega) (h1.good.two_rows h1.W_eq h3 h2)
    refine ⟨_, h4, fun c hc => ?_⟩
    have := insert_I_lift (P := Q) (q := q) (m := 2) (O := fun c _ => decide (c = 1))
      (I := fun c i => if i = 0 then decide (c = 2) else decide (c = 1)) c q
    rw [lift_of_le le_rfl] at this
    refine Eq.trans ?_ (this.trans (h2 c hc))
    congr 1
private theorem three_even (m : ℕ) : ∃ P, Shape P 3 (6 + 4 * m) id id := by
  have h : (drawn [[0, 3, 2], [0, 1, 0], [3, 2, 0], [1, 0, 0], [2, 0, 3], [0, 0,
      1]] 3 id id).Check ∧ RowPair (drawn [[0, 3, 2], [0, 1, 0], [3, 2, 0], [1, 0, 0], [2, 0, 3], [0, 0,
          1]] 3 id id) 1 0 := by
    decide +kernel
  obtain ⟨Q, s, -⟩ := (shape_drawn (T := 6) h.1 rfl).tall h.2 m
  exact ⟨Q, s⟩
private theorem three_odd (m : ℕ) : ∃ P, Shape P 3 (5 + 2 * m) id id := by
  have h : (drawn [[1, 2, 0], [0, 1, 2], [0, 3, 0], [0, 1, 2], [2, 0, 1]] 3 id id).Check ∧
      ∀ c < 3, (drawn [[1, 2, 0], [0, 1, 2], [0, 3, 0], [0, 1, 2], [2, 0, 1]] 3 id id).I c 2 = decide (c = 1) := by
          decide +kernel
  exact (shape_drawn (T := 5) h.1 rfl).pairs (q := 2) (by omega) h.2 m
private theorem three_turn (m : ℕ) : ∃ P, Shape P 3 (5 + 2 * m) (ofL [1, 2, 0]) (ofL [2, 0, 1]) := by
  have h : (drawn [[1, 2, 0], [0, 1, 2], [0, 3, 0], [3, 0, 0], [0, 0, 3]] 3 (ofL [1, 2, 0]) (ofL [2, 0, 1])).Check ∧
      ∀ c < 3, (drawn [[1, 2, 0], [0, 1, 2], [0, 3, 0], [3, 0, 0], [0, 0, 3]] 3 (ofL [1, 2, 0]) (ofL [2, 0,
          1])).I c 2 = decide (c = 1) := by decide +kernel
  exact (shape_drawn (T := 5) h.1 rfl).pairs (q := 2) (by omega) h.2 m
end GridPattern
open GridPattern
variable {n : ℕ} {a b : ZMod n} {t t' N V : ℕ}
namespace Frame
theorem ham_eq [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) {P : GridPattern}
    (h : Shape P t' t id id)
    (hP : (Right P ∧ Top P) ∨ N = 1) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.posN
  have hW := h.W_eq
  have hT := h.T_eq
  have hρ : ∀ c < P.W, P.ρ c = c ∧ P.ρ' c = c := fun c hc => h.ρ c (hW ▸ hc)
  refine h.good.isHamiltonian ha hb (F.fits (fun _ => 0) hT (by rw [hW]; exact Nat.le_mul_of_pos_right _ hN) hW.ge
    (fun l hl => h.τ l (hT ▸ hl)) (fun c hc => ⟨hN, ?_⟩) (fun c hc => ⟨N, hN, ?_, ?_, .inr rfl,
        fun c' _ _ => ?_⟩) ?_ ?_)
  · rw [Nat.div_eq_of_lt (hW ▸ hc), zero_mul]
  · rw [(hρ c hc).1]; exact hc
  · rw [(hρ c hc).1]
  · simp
  · exact hP.imp (fun h => h.1) fun h => by rw [hW, h, mul_one]
  · refine hP.imp (fun h c hc => ⟨h.2 c hc, by rw [(hρ c hc).2]; exact h.2 c hc⟩) fun h c hc => ?_
    rw [(hρ c hc).2]
    refine ⟨hc, ?_⟩
    have : t • b = 0 := by rw [← mul_one t, ← h, ← F.ordB]; exact addOrderOf_nsmul_eq_zero b
    rw [this, add_zero]
theorem ham_win [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) {P : GridPattern} {W : ℕ} (h1 : t' ≤ W)
    (h2 : W ≤ 2 * t') (hN : 2 ≤ N) (h : Shape P W t (win W t') (win W t')) (hR : Right P) (hU : Top P) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hW := h.W_eq
  have hT := h.T_eq
  have ht' := F.posT'
  have hV : 0 < V := by
    rcases Nat.eq_zero_or_pos V with rfl | h
    · have := F.coprime; rw [Nat.coprime_zero_left] at this; omega
    · exact h
  have hVN := F.lt
  have low : ∀ c < t', c / t' = 0 ∧ c % t' = c := fun c hc => ⟨Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc⟩
  have hi : ∀ c, t' ≤ c → c < W → c / t' = 1 ∧ c % t' = c - t' := fun c h3 h4 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [Nat.add_div_left _ ht', Nat.add_mod_left]
    have := low d (by omega)
    rw [this.1, this.2]; omega
  have hρ : ∀ c < P.W, P.ρ c = win W t' c ∧ P.ρ' c = win W t' c := fun c hc => h.ρ c (hW ▸ hc)
  have hlt : ∀ c < W, win W t' c < W := fun c hc => by unfold win; split_ifs <;> omega
  refine h.good.isHamiltonian ha hb (F.fits (fun c => if c < t' then 0 else V) hT
    (by rw [hW]; nlinarith) (by omega) (fun l hl => h.τ l (hT ▸ hl)) (fun c hc => ?_) (fun c hc => ?_) (.inl hR)
    (.inl fun c hc => ⟨hU c hc, hU _ (by rw [(hρ c hc).2, hW]; exact hlt c (hW ▸ hc))⟩))
  · split_ifs with h3
    · rw [(low c h3).1, zero_mul]; exact ⟨by omega, rfl⟩
    · rw [(hi c (by omega) (by omega)).1, one_mul]; exact ⟨hVN, rfl⟩
  · rw [(hρ c hc).1, hW]
    rw [hW] at hc
    have cls : ∀ c' < W, c' % t' = c % t' → c' = c ∨ c' = c + t' ∨ c' + t' = c := fun c' h3 h4 => by
      rcases lt_or_ge c t' with h5 | h5 <;> rcases lt_or_ge c' t' with h6 | h6
      · rw [(low _ h5).2, (low _ h6).2] at h4; omega
      · rw [(low _ h5).2, (hi _ h6 h3).2] at h4; omega
      · rw [(hi _ h5 hc).2, (low _ h6).2] at h4; omega
      · rw [(hi _ h5 hc).2, (hi _ h6 h3).2] at h4; omega
    unfold win
    by_cases h3 : c + t' < W
    · refine ⟨V, hV, ?_, ?_, ?_, fun c' h4 h5 => ?_⟩
      · rw [if_pos h3]; exact h3
      · rw [if_pos h3, Nat.add_mod_right]
      · rw [if_pos h3, if_pos (by omega), if_neg (by omega)]; omega
      · split_ifs <;> omega
    · by_cases h4 : c < t'
      · refine ⟨N, by omega, ?_, ?_, ?_, fun c' h5 h6 => ?_⟩
        · rw [if_neg h3, if_pos h4]; exact hc
        · rw [if_neg h3, if_pos h4]
        · rw [if_neg h3, if_pos h4]; exact .inr (by rw [if_pos h4, if_pos h4])
        · have := cls c' h5 h6
          split_ifs <;> omega
      · refine ⟨N - V, by omega, ?_, ?_, ?_, fun c' h5 h6 => ?_⟩
        · rw [if_neg h3, if_neg h4]; omega
        · rw [if_neg h3, if_neg h4, (hi c (by omega) hc).2, (low _ (by omega)).2]
        · rw [if_neg h3, if_neg h4, if_neg h4, if_pos (by omega)]; omega
        · split_ifs <;> omega
theorem ham_pos [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) {P : GridPattern} {W : ℕ} {ρ ρ' : ℕ → ℕ}
    (h : Shape P W t ρ ρ') (pos : ℕ → ℕ) (h1 : t' ≤ W) (h2 : W ≤ t' * N)
    (hpos : ∀ c < W, pos c < N ∧ (pos c = c / t' * V ∨ pos c + N = c / t' * V ∨ pos c + 2 * N = c / t' * V))
    (hρ : ∀ c < W, ρ c < W ∧ ρ' c < W ∧ ρ c % t' = c % t' ∧ ∀ c' < W, c' % t' = c % t' →
      (pos c < pos (ρ c) → ¬ (pos c < pos c' ∧ pos c' < pos (ρ c))) ∧
      (pos (ρ c) ≤ pos c → ¬ pos c < pos c' ∧ ¬ pos c' < pos (ρ c)))
    (hP : (Right P ∧ Top P) ∨ (W = t' * N ∧ ∀ c < W, ρ' c • a + t • b = c • a)) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hW := h.W_eq
  have hT := h.T_eq
  subst hW
  refine h.good.isHamiltonian ha hb (F.fits pos hT h2 h1 (fun l hl => h.τ l (hT ▸ hl)) (fun c hc => ?_)
      (fun c hc => ?_) ?_ ?_)
  · obtain ⟨h3, h4 | h4 | h4⟩ := hpos c hc
    · exact ⟨h3, by rw [h4]⟩
    · exact ⟨h3, by rw [← h4]; exact (Nat.add_mod_right _ _).symm⟩
    · exact ⟨h3, by rw [← h4]; exact (Nat.add_mul_mod_self_right _ _ _).symm⟩
  · obtain ⟨h3, -, h4, h5⟩ := hρ c hc
    rw [(h.ρ c hc).1]
    have h6 := (hpos c hc).1
    rcases lt_or_ge (pos c) (pos (ρ c)) with h7 | h7
    · refine ⟨pos (ρ c) - pos c, by omega, h3, h4, .inl (by omega), fun c' hc' hcc => ?_⟩
      have := (h5 c' hc' hcc).1 h7
      have := (hpos _ h3).1
      omega
    · refine ⟨pos (ρ c) + N - pos c, by omega, h3, h4, .inr (by omega), fun c' hc' hcc => ?_⟩
      have := (h5 c' hc' hcc).2 h7
      omega
  · exact hP.imp (fun h => h.1) fun h => h.1
  · refine hP.imp (fun h' c hc => ⟨h'.2 c hc, h'.2 _ ?_⟩) fun h' c hc => ?_
    · rw [(h.ρ c hc).2]; exact ⟨(hρ c hc).2.1, h'.2 c hc⟩
    · rw [(h.ρ c hc).2]; exact (hρ c hc).2.1
theorem two_le [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) : 3 ≤ t' * N := by
  by_contra h
  have h1 := Nat.mul_pos F.posT' F.posN
  have h2 : (t' * N) • a = 0 := by rw [← F.ordA]; exact addOrderOf_nsmul_eq_zero a
  refine ha ?_
  rcases (by omega : t' * N = 1 ∨ t' * N = 2) with h3 | h3 <;> rw [h3] at h2
  · rw [one_smul] at h2; rw [h2, neg_zero]
  · rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
private theorem ham_big_aux [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1)
    (h5 : 5 ≤ t)
    (h4 : 4 ≤ t') (hne : ¬ (t % 4 = 1 ∧ t' % 4 = 3)) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have fin : ∀ {W T : ℕ}, W ≤ t' → T ≤ t → t' % 4 = W % 4 → t % 4 = T % 4 →
      (∀ m k, ∃ P, Shape P (W + 4 * k) (T + 4 * m) id id ∧ Right P ∧ Top P) → (bicirculant {a} {0} {b}).IsHamiltonian :=
    fun {W T} e1 e2 e3 e4 h => by
      obtain ⟨P, hP, hR, hU⟩ := h ((t - T) / 4) ((t' - W) / 4)
      rw [show W + 4 * ((t' - W) / 4) = t' by omega, show T + 4 * ((t - T) / 4) = t by omega] at hP
      exact F.ham_eq ha hb hP (.inl ⟨hR, hU⟩)
  rcases (by omega : t % 4 = 1 ∨ t % 4 = 3) with h1 | h1 <;>
    rcases (by omega : t' % 4 = 0 ∨ t' % 4 = 1 ∨ t' % 4 = 2 ∨ t' % 4 = 3) with h2 | h2 | h2 | h2
  · exact fin (by omega) (by omega) (by omega) (by omega) big4x5
  · exact fin (by omega) (by omega) (by omega) (by omega) big5x5
  · exact fin (by omega) (by omega) (by omega) (by omega) big6x5
  · exact absurd ⟨h1, h2⟩ hne
  · exact fin (by omega) (by omega) (by omega) (by omega) big4x7
  · exact fin (by omega) (by omega) (by omega) (by omega) big5x7
  · exact fin (by omega) (by omega) (by omega) (by omega) big6x7
  · exact fin (by omega) (by omega) (by omega) (by omega) big7x7
theorem size [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) : 2 ≤ n := by
  have := F.two_le ha
  have h1 := F.posT
  rw [F.card, mul_assoc]
  exact (by omega : 2 ≤ t' * N).trans (Nat.le_mul_of_pos_left _ h1)
theorem swap [NeZero n] (F : Frame a b t t' N V) : ∃ V', Frame b a t' t N V' := by
  obtain ⟨N', V', F'⟩ := exists_frame (a := b) (b := a) (by rw [Set.pair_comm]; exact F.span)
  rw [F.idxA, F.idxB] at F'
  have h := F.card.symm.trans F'.card
  rw [mul_comm t'] at h
  obtain rfl := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos F.posT F.posT') h
  exact ⟨V', F'⟩
private theorem ham_big [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1) (h5 : 5 ≤ t)
    (h4 : 4 ≤ t') : (bicirculant {a} {0} {b}).IsHamiltonian := by
  by_cases h : t % 4 = 1 ∧ t' % 4 = 3
  · obtain ⟨V', F'⟩ := F.swap
    exact isHamiltonian_igraph_swap (F.size ha) (F'.ham_big_aux hb ha (by omega) (by omega) (by omega) (by omega))
  · exact F.ham_big_aux ha hb ho h5 h4 h
private theorem ham_two [NeZero n] (F : Frame a b t 2 N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1) (h3 : 3 ≤ t) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.two_le ha
  have hV := F.lt
  have hc := F.coprime
  rcases (by omega : t = 3 ∨ (5 ≤ t ∧ t % 4 = 1) ∨ (7 ≤ t ∧ t % 4 = 3)) with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
  · rcases (by omega : N = 2 ∨ 3 ≤ N) with rfl | hN'
    ·
      obtain rfl : V = 1 := by
        rcases (by omega : V = 0 ∨ V = 1) with rfl | rfl
        · exact absurd hc (by decide)
        · rfl
      have h1 : (drawn [[1, 0, 3, 2], [3, 2, 1, 0], [1, 0, 3, 2]] 4 (ofL [2, 3, 0, 1]) (ofL [2, 3, 0, 1])).Check := by
          decide +kernel
      have h2 : 3 • b = 2 • a := F.rel.symm
      have h4 : 4 • a = 0 := by rw [show 4 = 2 * 2 from rfl, ← F.ordA]; exact addOrderOf_nsmul_eq_zero a
      refine F.ham_pos ha hb (shape_drawn (T := 3) h1 rfl) (fun c => c / 2) (by omega) (by
          omega) (fun c hc => ⟨by omega, by omega⟩)
        (fun c hc => by
          interval_cases c <;> refine ⟨by decide, by decide, by decide, fun c' hc' h => ?_⟩ <;> interval_cases c' <;>
            revert h <;> decide) (.inr ⟨rfl, fun c hc => ?_⟩)
      rw [h2, ← add_smul]
      interval_cases c
      · exact h4.trans (zero_smul _ _).symm
      · change (3 + 2) • a = 1 • a
        rw [show 3 + 2 = 4 + 1 from rfl, add_smul, h4, zero_add]
      · rfl
      · rfl
    · have hV2 : 2 * V ≠ N := fun h => by
        have : V ∣ 1 := by rw [← hc]; exact Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
        have := Nat.le_of_dvd one_pos this
        omega
      have hV0 : 0 < V := by
        rcases Nat.eq_zero_or_pos V with rfl | h
        · rw [Nat.coprime_zero_left] at hc; omega
        · exact h
      rcases lt_or_gt_of_ne hV2 with h | h
      · have h1 : (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [2, 3, 4, 5, 0,
          1]) (ofL [4, 5, 0, 1, 2, 3])).Check ∧
          Right (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [2, 3, 4, 5, 0, 1]) (ofL [4,
              5, 0, 1, 2, 3])) ∧
          Top (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [2, 3, 4, 5, 0, 1]) (ofL [4, 5,
              0, 1, 2, 3])) := by decide +kernel
        refine F.ham_pos ha hb (shape_drawn (T := 3) h1.1 rfl) (ofL [0, 0, V, V, 2 * V, 2 * V]) (by omega) (by omega)
          (fun c hc => ?_) (fun c hc => ?_) (.inl h1.2)
        · interval_cases c <;> simp [ofL] <;> omega
        · refine ⟨?_, ?_, ?_, fun c' hc' h2 => ?_⟩
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> interval_cases c' <;> simp [ofL] at h2 ⊢ <;> omega
      · have h1 : (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [4, 5, 0, 1, 2,
          3]) (ofL [2, 3, 4, 5, 0, 1])).Check ∧
          Right (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [4, 5, 0, 1, 2, 3]) (ofL [2,
              3, 4, 5, 0, 1])) ∧
          Top (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [4, 5, 0, 1, 2, 3]) (ofL [2, 3,
              4, 5, 0, 1])) := by decide +kernel
        refine F.ham_pos ha hb (shape_drawn (T := 3) h1.1 rfl) (ofL [0, 0, V, V, 2 * V - N, 2 * V - N]) (by omega) (by
            omega)
          (fun c hc => ?_) (fun c hc => ?_) (.inl h1.2)
        · interval_cases c <;> simp [ofL] <;> omega
        · refine ⟨?_, ?_, ?_, fun c' hc' h2 => ?_⟩
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> interval_cases c' <;> simp [ofL] at h2 ⊢ <;> omega
  · obtain ⟨P, hP, hR, hU⟩ := high [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0], [0, 3, 2, 0], [0, 1, 0,
      0]] (T := 5) (win 4 2) (win 4 2) (by decide +kernel) ((t - 5) / 4)
    rw [show 5 + 4 * ((t - 5) / 4) = t by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) (by omega) hP hR hU
  · obtain ⟨P, hP, hR, hU⟩ := high [[0, 0, 3, 2], [0, 0, 1, 0], [0, 3, 2, 0], [0, 1, 0, 0], [3, 2, 0, 0], [1, 0, 3, 2],
      [0, 0, 1, 0]] (T := 7) (win 4 2) (win 4 2) (by decide +kernel)
      ((t - 7) / 4)
    rw [show 7 + 4 * ((t - 7) / 4) = t by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) (by omega) hP hR hU
private theorem small13 [NeZero n] (F : Frame a b 3 1 N V) (ha : a ≠ -a) (hb : b ≠ -b) (h2 : 2 ≤ V)
    (hN : 3 * V + 2 ≤ N) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  let P : GridPattern := { drawn [[0, 0, 3, 2], [0, 0, 1, 0], [3, 2, 3, 2], [1, 0, 1, 0]] 4 (ofL [1, 2, 3, 0]) (ofL [3,
      0, 1, 2]) with
    τ := ofL [3, 1, 2, 0], τ' := ofL [3, 1, 2, 0] }
  have hP : P.Check ∧ Right P ∧ Top P := by decide +kernel
  have hab : a = (3 * V) • b := by rw [← F.rel, one_smul]
  have oA : addOrderOf a = N := by rw [F.ordA, one_mul]
  have nA : N • a = 0 := by rw [← oA]; exact addOrderOf_nsmul_eq_zero a
  have nB : (3 * N) • b = 0 := by rw [← F.ordB]; exact addOrderOf_nsmul_eq_zero b
  obtain ⟨u, hu, hub⟩ : ∃ u < N, u • a = 3 • b := by
    have h3 : 3 • b ∈ AddSubgroup.zmultiples a := by rw [← F.idxA]; exact AddSubgroup.nsmul_index_mem _ b
    classical
    rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at h3
    obtain ⟨u, h4, h5⟩ := h3
    exact ⟨u, by rwa [Finset.mem_range, oA] at h4, h5⟩
  have note : ∀ c l, gridNote a b c l = (3 * V * c + l) • b := fun c l => by
    unfold gridNote; rw [hab, ← mul_smul, ← add_smul, mul_comm c]
  have eqb : ∀ {x y : ℕ}, x • b = y • b → x < 3 * N → y < 3 * N → x = y := fun h hx hy => by
    rw [nsmul_eq_nsmul_iff_modEq, F.ordB] at h; exact h.eq_of_lt_of_lt hx hy
  have eqa : ∀ {x y : ℕ}, x • a = y • a → x < N → y < N → x = y := fun h hx hy => by
    rw [nsmul_eq_nsmul_iff_modEq, oA] at h; exact h.eq_of_lt_of_lt hx hy
  have inj : ∀ c < 4, ∀ l < 4, ∀ c' < 4, ∀ l' < 4, gridNote a b c l = gridNote a b c' l' → c = c' ∧ l = l' :=
    fun c hc l hl c' hc' l' hl' h => by
      rw [note, note] at h
      interval_cases c <;> interval_cases c' <;> have := eqb h (by omega) (by omega) <;> omega
  have three : ∀ c, gridNote a b c 3 = (c + u) • a := fun c => by unfold gridNote; rw [← hub, ← add_smul]
  have zero : ∀ c, gridNote a b c 0 = c • a := fun c => by unfold gridNote; rw [zero_smul, add_zero]
  have u4 : 4 ≤ u := by
    by_contra h
    have := inj u (by omega) 0 (by omega) 0 (by omega) 3 (by omega) (by rw [zero, three, zero_add])
    omega
  have uN : u + 4 ≤ N := by
    by_contra h
    have := inj 0 (by omega) 0 (by omega) (N - u) (by omega) 3 (by omega)
      (by rw [zero, three, show N - u + u = N by omega, nA, zero_smul])
    omega
  have fA : ∀ {l l' : ℕ} {x y : ℕ}, x • a + l • b = y • a + l' • b → l % 3 = l' % 3 := fun h => F.row _ _ _ _ h
  refine (good_of_check hP.1).isHamiltonian ha hb ⟨inj, fun l hl => ?_, fun c hc => ?_, fun x => ?_, fun x => ?_,
    .inl fun l hl => ⟨hP.2.1 l hl, ?_⟩, .inl fun c hc => ⟨hP.2.2 c hc, ?_⟩⟩
  · change l < 4 at hl
    change ∃ j : ℕ, gridNote a b 3 l + (j + 1) • a = gridNote a b 0 (ofL [3, 1, 2, 0] l) ∧
      ∀ i < j, ∀ c < 4, ∀ l' < 4, gridNote a b 3 l + (i + 1) • a ≠ gridNote a b c l'
    have mid : ∀ l, 1 ≤ l → l ≤ 2 → ∃ j : ℕ, gridNote a b 3 l + (j + 1) • a = gridNote a b 0 l ∧
        ∀ i < j, ∀ c < 4, ∀ l' < 4, gridNote a b 3 l + (i + 1) • a ≠ gridNote a b c l' := fun l h3 h4 => by
      refine ⟨N - 4, ?_, fun i hi c hc l' hl' h => ?_⟩
      · unfold gridNote
        rw [add_right_comm, ← add_smul, show 3 + (N - 4 + 1) = N by omega, nA, zero_smul]
      · unfold gridNote at h
        rw [add_right_comm, ← add_smul] at h
        obtain rfl : l' = l := by have := fA h; omega
        have := eqa (add_right_cancel h) (by omega) (by omega)
        omega
    interval_cases l
    · refine ⟨u - 4, ?_, fun i hi c hc l' hl' h => ?_⟩
      · change _ = gridNote a b 0 3
        rw [zero, three, ← add_smul, show 3 + (u - 4 + 1) = 0 + u by omega]
      · rw [zero, ← add_smul] at h
        have h5 : l' = 0 ∨ l' = 3 := by
          have : 0 % 3 = l' % 3 := F.row (3 + (i + 1)) 0 c l' (by rw [zero_smul, add_zero]; exact h)
          omega
        rcases h5 with rfl | rfl
        · rw [zero] at h; have := eqa h (by omega) (by omega); omega
        · rw [three] at h; have := eqa h (by omega) (by omega); omega
    · exact mid 1 (by omega) (by omega)
    · exact mid 2 (by omega) (by omega)
    · refine ⟨N - u - 4, ?_, fun i hi c hc l' hl' h => ?_⟩
      · change _ = gridNote a b 0 0
        rw [zero, three, ← add_smul, show 3 + u + (N - u - 4 + 1) = N by omega, nA, zero_smul]
      · rw [three, ← add_smul] at h
        have h5 : l' = 0 ∨ l' = 3 := by
          have : 0 % 3 = l' % 3 := F.row (3 + u + (i + 1)) 0 c l' (by rw [zero_smul, add_zero]; exact h)
          omega
        rcases h5 with rfl | rfl
        · rw [zero] at h; have := eqa h (by omega) (by omega); omega
        · rw [three] at h; have := eqa h (by omega) (by omega); omega
  · change c < 4 at hc
    change ∃ j : ℕ, gridNote a b c 3 + (j + 1) • b = gridNote a b (ofL [1, 2, 3, 0] c) 0 ∧
      ∀ i < j, ∀ c' < 4, ∀ l < 4, gridNote a b c 3 + (i + 1) • b ≠ gridNote a b c' l
    rcases (by omega : c < 3 ∨ c = 3) with h3 | rfl
    · refine ⟨3 * V - 4, ?_, fun i hi c' hc' l hl h => ?_⟩
      · have : ofL [1, 2, 3, 0] c = c + 1 := by interval_cases c <;> rfl
        rw [this, note, note, ← add_smul]; congr 1; rw [mul_add]; omega
      · rw [note, note, ← add_smul] at h
        interval_cases c <;> interval_cases c' <;> have := eqb h (by omega) (by omega) <;> omega
    · refine ⟨3 * N - 9 * V - 4, ?_, fun i hi c' hc' l hl h => ?_⟩
      · change _ = gridNote a b 0 0
        rw [zero, note, ← add_smul, show 3 * V * 3 + 3 + (3 * N - 9 * V - 4 + 1) = 3 * N by omega, nB, zero_smul]
      · rw [note, note, ← add_smul] at h
        interval_cases c' <;> have := eqb h (by omega) (by omega) <;> omega
  · obtain ⟨i, j, hj, h⟩ := exists_grid F.span x
    obtain ⟨i', h'⟩ := back a x (j • b) i h
    rw [F.idxA] at hj
    exact ⟨i', 0, by change 0 < 4; omega, j, by change j < 4; omega, by rw [h']; unfold gridNote; rw [zero_smul,
        zero_add]⟩
  · obtain ⟨i, j, hj, h⟩ := exists_grid (a := b) (b := a) (by rw [Set.pair_comm]; exact F.span) x
    obtain ⟨i', h'⟩ := back b x (j • a) i h
    rw [F.idxB] at hj
    exact ⟨i', j, by change j < 4; omega, 0, by change 0 < 4; omega, by rw [h', zero]⟩
  · change l < 4 at hl; interval_cases l <;> decide
  · change c < 4 at hc; interval_cases c <;> decide
theorem isUnit_right [NeZero n] (F : Frame a b t 1 N V) : IsUnit b := by
  have h1 : AddSubgroup.zmultiples b = ⊤ := AddSubgroup.index_eq_one.1 F.idxB
  obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (h1 ▸ AddSubgroup.mem_top (1 : ZMod n))
  rw [zsmul_eq_mul, mul_comm] at hi
  exact IsUnit.of_mul_eq_one _ hi
set_option maxHeartbeats 1500000 in
private theorem ham_one_half [NeZero n] (F : Frame a b t 1 N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1)
    (h3 : 3 ≤ t)
    (hV : 2 * V < N) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.two_le ha
  have hc := F.coprime
  have hV0 : 0 < V := by
    rcases Nat.eq_zero_or_pos V with rfl | h
    · rw [Nat.coprime_zero_left] at hc; omega
    · exact h
  have hV3 : 3 * V = N → V = 1 := fun h => by
    have : V ∣ 1 := by rw [← hc]; exact Nat.dvd_gcd dvd_rfl ⟨3, by omega⟩
    exact Nat.dvd_one.1 this
  have hab : a = (t * V) • b := by rw [← F.rel, one_smul]
  rcases (by omega : t = 3 ∨ 5 ≤ t) with rfl | h5
  ·
    have hn : n = 3 * N := by rw [F.card, mul_one]
    have hu := F.isUnit_right
    refine if h24 : n < 24 then isHamiltonian_igraph_swap (F.size ha)
        (isHamiltonian_of_lt h24 hu ha fun h => ?_) else ?_
    · have := h.1; omega
    rcases (by omega : V = 1 ∨ (2 ≤ V ∧ 4 * V ≤ N) ∨ (2 ≤ V ∧ N < 4 * V)) with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine isHamiltonian_igraph_swap (F.size ha) (isHamiltonian_of_step_le_four (by omega) hu (k := 3) ?_ (by
        omega) (by omega)
        (by omega))
      rw [hab, nsmul_eq_mul]; push_cast; ring
    · exact F.small13 ha hb h1 (by omega)
    · have fin : ∀ (ρ ρ' pos : List ℕ), ((drawn [[0, 0, 3, 2, 0, 0], [3, 2, 1, 0, 3, 2], [1, 0, 0, 0, 1,
        0]] 6 (ofL ρ) (ofL ρ')).Check ∧
          Right (drawn [[0, 0, 3, 2, 0, 0], [3, 2, 1, 0, 3, 2], [1, 0, 0, 0, 1,
              0]] 6 (ofL ρ) (ofL ρ')) ∧ Top (drawn [[0, 0, 3, 2, 0, 0], [3, 2, 1, 0, 3, 2], [1, 0, 0, 0, 1,
                  0]] 6 (ofL ρ) (ofL ρ'))) →
          (∀ c < 6, ofL ρ c < 6 ∧ ofL ρ' c < 6) →
          (∀ c < 6, ofL pos c < N ∧ (ofL pos c = c * V ∨ ofL pos c + N = c * V ∨ ofL pos c + 2 * N = c * V)) →
          (∀ c < 6, ∀ c' < 6, (ofL pos c < ofL pos (ofL ρ c) → ¬ (ofL pos c < ofL pos c' ∧ ofL pos c' < ofL pos
              (ofL ρ c))) ∧
            (ofL pos (ofL ρ c) ≤ ofL pos c → ¬ ofL pos c < ofL pos c' ∧ ¬ ofL pos c' < ofL pos (ofL ρ c))) →
          (bicirculant {a} {0} {b}).IsHamiltonian := fun ρ ρ' pos h1 h2 h3 h4 => by
        refine F.ham_pos ha hb (shape_drawn (T := 3) h1.1 rfl) (ofL pos) (by omega) (by omega) (fun c hc => ?_)
          (fun c hc => ⟨(h2 c hc).1, (h2 c hc).2, by omega, fun c' hc' _ => h4 c hc c' hc'⟩) (.inl h1.2)
        rw [Nat.div_one]; exact h3 c hc
      rcases (by omega : 3 * V < N ∨ (N < 3 * V ∧ 5 * V < 2 * N) ∨ 2 * N < 5 * V ∨ 5 * V = 2 * N) with h | ⟨h,
          h'⟩ | h | h
      · refine fin [4, 5, 3, 0, 1, 2] [3, 4, 5, 2, 0, 1] [0, V, 2 * V, 3 * V, 4 * V - N, 5 * V - N] (by
          decide +kernel) (by decide)
          (fun c hc => ?_) fun c hc c' hc' => ?_
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
      · refine fin [3, 4, 5, 1, 2, 0] [5, 3, 4, 0, 1, 2] [0, V, 2 * V, 3 * V - N, 4 * V - N, 5 * V - N] (by
          decide +kernel)
          (by decide) (fun c hc => ?_) fun c hc c' hc' => ?_
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
      · refine fin [5, 4, 0, 1, 2, 3] [2, 3, 4, 5, 1, 0] [0, V, 2 * V, 3 * V - N, 4 * V - N, 5 * V - 2 * N] (by
          decide +kernel)
          (by decide) (fun c hc => ?_) fun c hc c' hc' => ?_
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
      ·
        exfalso
        obtain ⟨w, rfl⟩ : 2 ∣ V := by omega
        obtain rfl : N = 5 * w := by omega
        have : w ∣ 1 := by rw [← hc]; exact Nat.dvd_gcd ⟨2, by ring⟩ ⟨5, by ring⟩
        have := Nat.dvd_one.1 this
        omega
  · rcases (by omega : N = 3 ∨ 4 ≤ N) with rfl | hN4
    · obtain rfl : V = 1 := by omega
      obtain ⟨P, hP⟩ := three_turn ((t - 5) / 2)
      rw [show 5 + 2 * ((t - 5) / 2) = t by omega] at hP
      have h3 : 3 • a = 0 := by rw [show 3 = 1 * 3 from rfl, ← F.ordA]; exact addOrderOf_nsmul_eq_zero a
      refine F.ham_pos ha hb hP (fun c => c) (by omega) (by omega) (fun c hc => ⟨by omega, by omega⟩)
        (fun c hc => by
          interval_cases c <;> refine ⟨by decide, by decide, by decide, fun c' hc' h => ?_⟩ <;> interval_cases c' <;>
            revert h <;> decide)
        (.inr ⟨rfl, fun c hc => ?_⟩)
      have h4 : t • b = 1 • a := by rw [F.rel, mul_one]
      rw [h4, ← add_smul]
      interval_cases c
      · exact h3.trans (zero_smul _ _).symm
      · rfl
      · rfl
    · have fin : ∀ (ρ ρ' pos : List ℕ), (∃ P, Shape P 4 t (ofL ρ) (ofL ρ') ∧ Right P ∧ Top P) →
          (∀ c < 4, ofL ρ c < 4 ∧ ofL ρ' c < 4) →
          (∀ c < 4, ofL pos c < N ∧ (ofL pos c = c * V ∨ ofL pos c + N = c * V)) →
          (∀ c < 4, ∀ c' < 4, (ofL pos c < ofL pos (ofL ρ c) → ¬ (ofL pos c < ofL pos c' ∧ ofL pos c' < ofL pos
              (ofL ρ c))) ∧
            (ofL pos (ofL ρ c) ≤ ofL pos c → ¬ ofL pos c < ofL pos c' ∧ ¬ ofL pos c' < ofL pos (ofL ρ c))) →
          (bicirculant {a} {0} {b}).IsHamiltonian := fun ρ ρ' pos ⟨P, h1, h1'⟩ h2 h3 h4 => by
        refine F.ham_pos ha hb h1 (ofL pos) (by omega) (by omega) (fun c hc => ?_)
          (fun c hc => ⟨(h2 c hc).1, (h2 c hc).2, by omega, fun c' hc' _ => h4 c hc c' hc'⟩) (.inl h1')
        rw [Nat.div_one]
        obtain ⟨h5, h6 | h6⟩ := h3 c hc
        · exact ⟨h5, .inl h6⟩
        · exact ⟨h5, .inr (.inl h6)⟩
      rcases lt_trichotomy (3 * V) N with h | h | h
      · refine fin [1, 2, 3, 0] [3, 0, 1, 2] [0, V, 2 * V, 3 * V] ?_ (by decide) (fun c hc => ?_) fun c hc c' hc' => ?_
        · rcases (by omega : t % 4 = 1 ∨ (7 ≤ t ∧ t % 4 = 3)) with h' | ⟨h', h''⟩
          · have := high [[0, 0, 3, 2], [0, 0, 1, 0], [3, 2, 0, 0], [1, 0, 3, 2], [0, 0, 1, 0]] (T := 5) (ofL [1, 2, 3,
              0]) (ofL [3, 0, 1, 2]) (by decide +kernel) ((t - 5) / 4)
            rwa [show 5 + 4 * ((t - 5) / 4) = t by omega] at this
          · have := high [[0, 0, 3, 2], [0, 0, 1, 0], [3, 2, 0, 0], [1, 0, 3, 2], [3, 2, 1, 0], [1, 0, 3, 2], [0, 0, 1,
              0]] (T := 7) (ofL [1, 2, 3, 0]) (ofL [3, 0, 1, 2]) (by decide +kernel)
              ((t - 7) / 4)
            rwa [show 7 + 4 * ((t - 7) / 4) = t by omega] at this
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
      · have := hV3 h; omega
      · refine fin [3, 2, 0, 1] [2, 3, 1, 0] [0, V, 2 * V, 3 * V - N] ?_ (by
          decide) (fun c hc => ?_) fun c hc c' hc' => ?_
        · rcases (by omega : t % 4 = 1 ∨ (7 ≤ t ∧ t % 4 = 3)) with h' | ⟨h', h''⟩
          · have := high [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0], [0, 3, 2, 0], [0, 1, 0, 0]] (T := 5) (ofL [3, 2, 0,
              1]) (ofL [2, 3, 1, 0]) (by decide +kernel) ((t - 5) / 4)
            rwa [show 5 + 4 * ((t - 5) / 4) = t by omega] at this
          · have := high [[0, 0, 3, 2], [0, 0, 1, 0], [0, 3, 2, 0], [0, 1, 0, 0], [3, 2, 0, 0], [1, 0, 3, 2], [0, 0, 1,
              0]] (T := 7) (ofL [3, 2, 0, 1]) (ofL [2, 3, 1, 0]) (by decide +kernel)
              ((t - 7) / 4)
            rwa [show 7 + 4 * ((t - 7) / 4) = t by omega] at this
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
private theorem ham_one [NeZero n] (F : Frame a b t 1 N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1) (h3 : 3 ≤ t) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.two_le ha
  have hc := F.coprime
  rcases lt_trichotomy (2 * V) N with h | h | h
  · exact F.ham_one_half ha hb ho h3 h
  · have : V ∣ 1 := by rw [← hc]; exact Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
    have := Nat.dvd_one.1 this
    omega
  ·
    have hs : AddSubgroup.closure {-a, b} = ⊤ := by
      rw [eq_top_iff, ← F.span, AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · rw [← neg_neg x]
        exact neg_mem (AddSubgroup.subset_closure (by simp))
      · exact AddSubgroup.subset_closure (by simp)
    obtain ⟨N', V', F'⟩ := exists_frame hs
    rw [AddSubgroup.zmultiples_neg, F.idxA, F.idxB] at F'
    obtain rfl := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos F.posT F.posT') (F.card.symm.trans F'.card)
    have h1 : (t * (V + V')) • b = 0 := by
      rw [mul_add, add_smul, ← F.rel, ← F'.rel, one_smul, one_smul, add_neg_cancel]
    have h2 := addOrderOf_dvd_of_nsmul_eq_zero h1
    rw [F.ordB] at h2
    obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left F.posT h2
    have h4 := F.lt
    have h5 := F'.lt
    have h6 : k = 1 := by
      have h7 : k < 2 := by by_contra h'; have := Nat.mul_le_mul_left N (by omega : 2 ≤ k); omega
      have h8 : k ≠ 0 := by rintro rfl; omega
      omega
    subst h6
    have := F'.ham_one_half (fun h => ha (by rw [neg_neg] at h; exact h.symm)) hb ho h3 (by omega)
    rwa [bicirculant_neg_left] at this
private theorem ham_three [NeZero n] (F : Frame a b 3 t' N V) (ha : a ≠ -a) (hb : b ≠ -b) (h4 : 4 ≤ t') :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.posN
  by_cases h0 : t' % 4 = 0
  · have h : (drawn [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0]] 4 id id).Check ∧ Right (drawn [[0, 0, 3, 2], [3, 2, 1,
      0], [1, 0, 0, 0]] 4 id id) ∧
        Top (drawn [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0]] 4 id id) ∧ ColPair (drawn [[0, 0, 3, 2], [3, 2, 1, 0], [1,
            0, 0, 0]] 4 id id) 0 1 := by decide +kernel
    obtain ⟨P, hP, -, hR, hU⟩ := (shape_drawn (T := 3) h.1 rfl).wide (R
        := fun _ => id) h.2.2.2 (fun _ c _ => conj_id 0 c)
      ((t' - 4) / 4)
    rw [show 4 + 4 * ((t' - 4) / 4) = t' by omega] at hP
    exact F.ham_eq ha hb hP (.inl ⟨hR h.2.1, hU h.2.2.1⟩)
  rcases (by omega : N = 1 ∨ 2 ≤ N) with rfl | hN2
  ·
    obtain ⟨V', F'⟩ := F.swap
    refine isHamiltonian_igraph_swap (F.size ha) ?_
    rcases (by omega : t' % 4 = 2 ∨ t' % 2 = 1) with h | h
    · obtain ⟨P, hP⟩ := three_even ((t' - 6) / 4)
      rw [show 6 + 4 * ((t' - 6) / 4) = t' by omega] at hP
      exact F'.ham_eq hb ha hP (.inr rfl)
    · obtain ⟨P, hP⟩ := three_odd ((t' - 5) / 2)
      rw [show 5 + 2 * ((t' - 5) / 2) = t' by omega] at hP
      exact F'.ham_eq hb ha hP (.inr rfl)
  rcases (by omega : t' % 4 = 1 ∨ t' % 4 = 2 ∨ t' % 4 = 3) with h | h | h
  · obtain ⟨P, hP, hR, hU⟩ := broad8x5 ((t' - 5) / 4)
    rw [show 5 + 4 * ((t' - 5) / 4) = t' by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) hN2 hP hR hU
  · obtain ⟨P, hP, hR, hU⟩ := broad8x6 ((t' - 6) / 4)
    rw [show 6 + 4 * ((t' - 6) / 4) = t' by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) hN2 hP hR hU
  · rcases (by omega : t' = 3 ∨ 7 ≤ t') with h' | h'
    · omega
    obtain ⟨P, hP, hR, hU⟩ := broad11x7 ((t' - 7) / 4)
    rw [show 7 + 4 * ((t' - 7) / 4) = t' by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) hN2 hP hR hU
end Frame
theorem isHamiltonian_of_odd_index [NeZero n] (hab : AddSubgroup.closure {a, b} = ⊤) (ha : a ≠ -a) (hb : b ≠ -b)
    (ho : Odd (AddSubgroup.zmultiples a).index) (h1 : (AddSubgroup.zmultiples a).index ≠ 1) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨N, V, F⟩ := exists_frame hab
  generalize (AddSubgroup.zmultiples a).index = t at *
  generalize (AddSubgroup.zmultiples b).index = t' at *
  have ho' := Nat.odd_iff.1 ho
  have ht' := F.posT'
  rcases (by omega : t' = 1 ∨ t' = 2 ∨ t' = 3 ∨ 4 ≤ t') with rfl | rfl | rfl | h4
  · exact F.ham_one ha hb ho' (by omega)
  · exact F.ham_two ha hb ho' (by omega)
  · have h3 : t ≠ 3 := by rintro rfl; exact absurd F.cop (by decide)
    obtain ⟨V', F'⟩ := F.swap
    exact isHamiltonian_igraph_swap (F.size ha) (F'.ham_three hb ha (by omega))
  · rcases (by omega : t = 3 ∨ 5 ≤ t) with rfl | h5
    · exact F.ham_three ha hb h4
    · exact F.ham_big ha hb ho' h5 h4
end SimpleGraph
end
section
namespace SimpleGraph
theorem iGraphTheorem : IGraphTheorem := by
  intro n _ a b ha hb hab hne
  obtain ⟨N, V, F⟩ := exists_frame hab
  have hba : AddSubgroup.closure {b, a} = ⊤ := by rwa [Set.pair_comm]
  have hn := F.size ha
  have hc := F.cop
  rcases Nat.even_or_odd (AddSubgroup.zmultiples a).index with h | h
  · have h' : Odd (AddSubgroup.zmultiples b).index := by
      rw [← Nat.not_even_iff_odd]
      intro h'
      have := Nat.dvd_gcd h.two_dvd h'.two_dvd
      rw [hc] at this
      omega
    by_cases h1 : (AddSubgroup.zmultiples b).index = 1
    · rw [h1] at F
      exact isHamiltonian_of_even_index F.isUnit_right ha h
    · exact isHamiltonian_igraph_swap hn (isHamiltonian_of_odd_index hba hb ha h' h1)
  · by_cases h1 : (AddSubgroup.zmultiples a).index = 1
    · obtain ⟨V', F'⟩ := F.swap
      rw [h1] at F'
      have hu := F'.isUnit_right
      rcases Nat.even_or_odd (AddSubgroup.zmultiples b).index with h2 | h2
      · exact isHamiltonian_igraph_swap hn (isHamiltonian_of_even_index hu hb h2)
      · by_cases h3 : (AddSubgroup.zmultiples b).index = 1
        · rw [h3] at F
          exact isHamiltonian_of_isUnit hu F.isUnit_right ha hb hne
        · exact isHamiltonian_igraph_swap hn (isHamiltonian_of_odd_index hba hb ha h2 h3)
    · exact isHamiltonian_of_odd_index hab ha hb h h1
end SimpleGraph
end
section
namespace SimpleGraph
open scoped Pointwise
variable {m : ℕ}
private def sumEquiv (m : ℕ) : ZMod m ⊕ ZMod m ≃ ZMod m × Fin 2 where
  toFun := Sum.elim (·, 0) (·, 1)
  invFun u := if u.2 = 0 then .inl u.1 else .inr u.1
  left_inv := by rintro (x | x) <;> simp
  right_inv := by
    rintro ⟨x, i⟩
    fin_cases i <;> simp
private def rotationIso (G : SimpleGraph (ZMod m × Fin 2))
    (hG : ∀ c u v, G.Adj u v → G.Adj (u.1 + c, u.2) (v.1 + c, v.2)) :
    bicirculant {x | G.Adj (0, 0) (x, 0)} {x | G.Adj (0, 0) (x, 1)} {x | G.Adj (0, 1) (x, 1)} ≃g G where
  toEquiv := sumEquiv m
  map_rel_iff' := by
    have key : ∀ (i j : Fin 2) x y, G.Adj (0, i) (y - x, j) ↔ G.Adj (x, i) (y, j) := fun i j x y => by
      constructor
      · intro h; simpa using hG x _ _ h
      · intro h; simpa [sub_eq_add_neg] using hG (-x) _ _ h
    rintro (x | x) (y | y)
    · change G.Adj (x, 0) (y, 0) ↔ x ≠ y ∧ (G.Adj (0, 0) (y - x, 0) ∨ G.Adj (0, 0) (x - y, 0))
      rw [key, key, G.adj_comm (y, 0), or_self]
      exact ⟨fun h => ⟨fun e => h.ne (by rw [e]), h⟩, fun h => h.2⟩
    · exact (key 0 1 x y).symm
    · exact (G.adj_comm _ _).trans (key 0 1 y x).symm
    · change G.Adj (x, 1) (y, 1) ↔ x ≠ y ∧ (G.Adj (0, 1) (y - x, 1) ∨ G.Adj (0, 1) (x - y, 1))
      rw [key, key, G.adj_comm (y, 1), or_self]
      exact ⟨fun h => ⟨fun e => h.ne (by rw [e]), h⟩, fun h => h.2⟩
private theorem gpIso {u s : ZMod m} (hu : IsUnit u) :
    Nonempty (bicirculant {u, -u} {s} {2 • u, -(2 • u)} ≃g OMA.S_arxiv_2504_16205.GP2 m) := by
  have hinj : ∀ {x y : ZMod m}, x * u = y * u ↔ x = y := hu.mul_left_inj
  have e1 : ∀ {x y : ZMod m}, y * u - x * u = u ↔ y = x + 1 := fun {x y} => by
    rw [← sub_mul, ← hinj (x := y) (y := x + 1), add_mul, one_mul, sub_mul, sub_eq_iff_eq_add']
  have e2 : ∀ {x y : ZMod m}, y * u - x * u = 2 • u ↔ y = x + 2 := fun {x y} => by
    rw [← hinj (x := y) (y := x + 2), add_mul, sub_eq_iff_eq_add', two_nsmul, two_mul]
  have n1 : ∀ {x y : ZMod m}, y * u - x * u = -u ↔ x = y + 1 := fun {x y} => by
    rw [← e1, ← neg_sub, neg_inj]
  have n2 : ∀ {x y : ZMod m}, y * u - x * u = -(2 • u) ↔ x = y + 2 := fun {x y} => by
    rw [← e2, ← neg_sub, neg_inj]
  let f : ZMod m × Fin 2 → ZMod m ⊕ ZMod m := fun v => if v.2 = 0 then .inl (v.1 * u) else .inr (v.1 * u + s)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ h
      fin_cases i <;> fin_cases j <;> simp [f, hinj] at h ⊢ <;> exact h
    · obtain ⟨v, hv⟩ := hu.exists_left_inv
      rintro (x | x)
      · exact ⟨(x * v, 0), by simp [f, mul_assoc, hv]⟩
      · exact ⟨((x - s) * v, 1), by simp [f, mul_assoc, hv]⟩
  refine ⟨(RelIso.symm ⟨Equiv.ofBijective f hf, ?_⟩ : bicirculant {u, -u} {s} {2 • u, -(2 • u)} ≃g OMA.S_arxiv_2504_16205.GP2 m)⟩
  rintro ⟨x, i⟩ ⟨y, j⟩
  fin_cases i <;> fin_cases j
  · change (x * u ≠ y * u ∧ ((y * u - x * u = u ∨ y * u - x * u = -u) ∨ (x * u - y * u = u ∨ x * u - y * u = -u))) ↔ _
    rw [e1, n1, e1, n1, ne_eq, hinj]
    simp [OMA.S_arxiv_2504_16205.GP2]
    tauto
  · change y * u + s - x * u = s ↔ _
    rw [add_sub_right_comm, add_eq_right, sub_eq_zero, hinj]
    simp [OMA.S_arxiv_2504_16205.GP2]
  · change x * u + s - y * u = s ↔ _
    rw [add_sub_right_comm, add_eq_right, sub_eq_zero, hinj]
    simp [OMA.S_arxiv_2504_16205.GP2]
  · change (x * u + s ≠ y * u + s ∧ ((y * u + s - (x * u + s) = 2 • u ∨ y * u + s - (x * u + s) = -(2 • u)) ∨
      (x * u + s - (y * u + s) = 2 • u ∨ x * u + s - (y * u + s) = -(2 • u)))) ↔ _
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, e2, n2, e2, n2, ne_eq, add_left_inj, hinj]
    simp [OMA.S_arxiv_2504_16205.GP2]
    tauto
private def swapIso (R T : Set (ZMod m)) (s : ZMod m) : bicirculant R {s} T ≃g bicirculant T {-s} R where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact Iff.rfl
    · change x - y = -s ↔ y - x = s
      rw [← neg_sub, neg_inj]
    · change y - x = -s ↔ x - y = s
      rw [← neg_sub, neg_inj]
    · exact Iff.rfl
theorem exists_isHamiltonianCycle_of_rotation (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2))
    (d : ℕ) (hrot : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (hreg : ∀ v, (G.neighborSet v).ncard = d)
    (hd : 2 ≤ d) (hconn : G.Connected)
    (hex : ¬ ∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g OMA.S_arxiv_2504_16205.GP2 m')) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  have hG : ∀ c u v, G.Adj u v → G.Adj (u.1 + c, u.2) (v.1 + c, v.2) := by
    have h1 : ∀ k : ℕ, ∀ u v, G.Adj u v → G.Adj (u.1 + (k : ZMod m), u.2) (v.1 + (k : ZMod m), v.2) := fun k => by
      induction k with
      | zero => intro u v h; simpa using h
      | succ k ih => intro u v h; simpa [add_assoc] using hrot _ _ (ih u v h)
    intro c u v h
    simpa using h1 c.val u v h
  let e := rotationIso G hG
  set R := {x | G.Adj (0, 0) (x, 0)} with hRdef
  set S := {x | G.Adj (0, 0) (x, 1)} with hSdef
  set T := {x | G.Adj (0, 1) (x, 1)} with hTdef
  have hsymm : ∀ (i : Fin 2) x, G.Adj (0, i) (x, i) → G.Adj (0, i) (-x, i) := fun i x h => by
    simpa using (hG (-x) _ _ h).symm
  have hR0 : (0 : ZMod m) ∉ R := fun h => G.loopless.irrefl _ h
  have hT0 : (0 : ZMod m) ∉ T := fun h => G.loopless.irrefl _ h
  have hi : ∀ i : Fin 2, Function.Injective fun x : ZMod m => (x, i) := fun i x y h => congrArg Prod.fst h
  have hdis : ∀ A B : Set (ZMod m), Disjoint ((fun x => (x, (0 : Fin 2))) '' A) ((fun x => (x, (1 : Fin 2))) '' B) :=
    fun A B => Set.disjoint_left.2 fun v ⟨x, _, hx⟩ ⟨y, _, hy⟩ => by
      have := congrArg Prod.snd (hx.trans hy.symm)
      simp at this
  have hRS : R.ncard + S.ncard = d := by
    rw [← hreg (0, 0), ← Set.ncard_image_of_injective R (hi 0), ← Set.ncard_image_of_injective S (hi 1),
      ← Set.ncard_union_eq (hdis R S) (Set.toFinite _) (Set.toFinite _)]
    congr 1
    ext ⟨x, i⟩
    fin_cases i <;> simp [R, S]
  have hTS : S.ncard + T.ncard = d := by
    have h1 : S.ncard = (-S).ncard := by
      rw [← Set.image_neg_eq_neg, Set.ncard_image_of_injective S neg_injective]
    have h2 : ∀ x, G.Adj (0, 0) (-x, 1) ↔ G.Adj (0, 1) (x, 0) := fun x =>
      ⟨fun h => by simpa using (hG x _ _ h).symm, fun h => by simpa using (hG (-x) _ _ h).symm⟩
    rw [← hreg (0, 1), h1, ← Set.ncard_image_of_injective (-S) (hi 0), ← Set.ncard_image_of_injective T (hi 1),
      ← Set.ncard_union_eq (hdis (-S) T) (Set.toFinite _) (Set.toFinite _)]
    congr 1
    ext ⟨x, i⟩
    fin_cases i <;> simp [S, T, h2]
  have hconn' : (bicirculant R S T).Connected := e.connected_iff.2 hconn
  have hSne : S.Nonempty := by
    by_contra h
    have hS : ∀ x, ¬ G.Adj (0, 0) (x, 1) := fun x hx => h ⟨x, hx⟩
    have h1 : ∀ u v, (bicirculant R S T).Adj u v → u.isLeft = v.isLeft := by
      rintro (x | x) (y | y) h
      exacts [rfl, absurd h (hS _), absurd h (hS _), rfl]
    have h2 : ∀ u v, (bicirculant R S T).Walk u v → u.isLeft = v.isLeft := by
      intro u v p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (h1 _ _ h).trans ih
    obtain ⟨p⟩ := hconn'.preconnected (.inl 0) (.inr 0)
    simpa using h2 _ _ p
  have hH : (bicirculant R S T).IsHamiltonian := by
    rcases hSne.exists_eq_singleton_or_nontrivial with ⟨s, hs⟩ | hS
    · have hRne : R.Nonempty := by
        refine Set.nonempty_of_ncard_ne_zero ?_
        rw [hs, Set.ncard_singleton] at hRS
        omega
      rw [hs] at hconn' ⊢
      refine isHamiltonian_bicirculant_of_igraph iGraphTheorem (hsymm 0) (hsymm 1) hR0 hT0 (by omega) hRne hconn' ?_
      rintro ⟨a, b, hRa, hTb, hm, h⟩
      let e' : bicirculant R {s} T ≃g G := by rw [← hs]; exact e
      have hunit : ∀ u : ZMod m, R ∪ T ⊆ AddSubgroup.zmultiples u → IsUnit u := fun u hu => by
        have h1 := diffSpan_sup_eq_top (Set.mem_singleton s) hconn'
        have h2 : HaarPath.diffSpan {s} = ⊥ := by
          rw [eq_bot_iff]
          refine HaarPath.diffSpan_le (r := s) ?_
          rintro x rfl; simp
        rw [h2, bot_sup_eq] at h1
        have h3 : (1 : ZMod m) ∈ AddSubgroup.zmultiples u :=
          (AddSubgroup.closure_le _).2 hu (h1 ▸ AddSubgroup.mem_top 1)
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h3
        exact IsUnit.of_mul_eq_one (k : ZMod m) (by rw [mul_comm, ← zsmul_eq_mul]; exact hk)
      have hpair : ∀ {u v : ZMod m}, (v = 2 • u ∨ v = -(2 • u)) → ({v, -v} : Set (ZMod m)) = {2 • u, -(2 • u)} := by
        rintro u v (rfl | rfl)
        · rfl
        · rw [neg_neg, Set.pair_comm]
      have hsub : ∀ u : ZMod m, ({u, -u} : Set (ZMod m)) ⊆ AddSubgroup.zmultiples u ∧
          ({2 • u, -(2 • u)} : Set (ZMod m)) ⊆ AddSubgroup.zmultiples u := fun u => by
        have h1 := AddSubgroup.mem_zmultiples u
        have h2 := AddSubgroup.nsmul_mem_zmultiples u 2
        constructor <;> rintro x (rfl | rfl)
        exacts [h1, AddSubgroup.neg_mem _ h1, h2, AddSubgroup.neg_mem _ h2]
      rcases h with h | h
      · rw [hpair h] at hTb
        obtain ⟨i⟩ := gpIso (s := s)
          (hunit a (by rw [hRa, hTb]; exact Set.union_subset (hsub a).1 (hsub a).2))
        rw [hRa, hTb] at e'
        exact hex ⟨m, inferInstance, hm, ⟨e'.symm.trans i⟩⟩
      · rw [hpair h] at hRa
        obtain ⟨i⟩ := gpIso (s := -s)
          (hunit b (by rw [hRa, hTb]; exact Set.union_subset (hsub b).2 (hsub b).1))
        rw [hRa, hTb] at e'
        exact hex ⟨m, inferInstance, hm, ⟨e'.symm.trans ((swapIso _ _ s).trans i)⟩⟩
    · exact isHamiltonian_bicirculant_of_nontrivial (hsymm 0) (hsymm 1) hR0 hT0 (by omega) hS hconn'
  obtain ⟨a, p, hp⟩ := hH (by rw [Fintype.card_sum, ZMod.card]; omega)
  exact ⟨_, p.map e.toHom, hp.map e.bijective⟩
end SimpleGraph
end
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16205.main :=
  SimpleGraph.exists_isHamiltonianCycle_of_rotation
