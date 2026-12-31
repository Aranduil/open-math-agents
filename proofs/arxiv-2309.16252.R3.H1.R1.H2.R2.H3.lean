import OMAReductions.R_arxiv_2309_16252_R3_H1_R1_H2_R2
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel

-- Step arxiv-2309.16252.R3.H1.R1.H2.R2.H3: hypothesis H3 of reduction arxiv-2309.16252.R3.H1.R1.H2.R2
-- Credit: @Daikine-yurp
-- Complete elementary (CFSG-free) proof via Nikolov-Segal soluble commutator width
-- (c = 1, k = 3 * d * (2 * d * d + d + 1) + d).

section Part1

open Function Subgroup
open scoped commutatorElement Pointwise

namespace NSSoluble

section ListProd

variable {G H : Type*} [Monoid G] [Monoid H]

def listProd {m : ℕ} (f : Fin m → G) : G :=
  (List.ofFn f).prod

lemma listProd_zero (f : Fin 0 → G) : listProd f = 1 := rfl

lemma listProd_succ {m : ℕ} (f : Fin (m + 1) → G) :
    listProd f = f 0 * listProd (fun i : Fin m => f i.succ) := by
  simp [listProd, List.ofFn_succ]

lemma listProd_succ_last {m : ℕ} (f : Fin (m + 1) → G) :
    listProd f = listProd (fun i : Fin m => f i.castSucc) * f (Fin.last m) := by
  unfold listProd
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

lemma map_listProd {F : Type*} [FunLike F G H] [MonoidHomClass F G H] (φ : F)
    {m : ℕ} (f : Fin m → G) :
    φ (listProd f) = listProd (fun i => φ (f i)) := by
  simp [listProd, map_list_prod, List.map_ofFn, Function.comp_def]

lemma listProd_one {m : ℕ} : listProd (fun _ : Fin m => (1 : G)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [listProd_succ, one_mul, ih]

lemma listProd_mem_pow {m : ℕ} {S : Set G} (f : Fin m → G) (hf : ∀ i, f i ∈ S) :
    listProd f ∈ S ^ m := by
  induction m with
  | zero =>
    rw [listProd_zero, pow_zero]
    exact Set.mem_one.mpr rfl
  | succ m ih =>
    rw [listProd_succ, pow_succ']
    exact Set.mul_mem_mul (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

def prefixProd {m : ℕ} (f : Fin m → G) (j : Fin m) : G :=
  ((List.ofFn f).take j.1).prod

lemma prefixProd_zero {m : ℕ} (f : Fin (m + 1) → G) :
    prefixProd f 0 = 1 := by
  simp [prefixProd]

lemma prefixProd_succ {m : ℕ} (f : Fin (m + 1) → G) (j : Fin m) :
    prefixProd f j.succ = f 0 * prefixProd (fun i : Fin m => f i.succ) j := by
  simp [prefixProd, List.ofFn_succ]

lemma prefixProd_castSucc {m : ℕ} (f : Fin (m + 1) → G) (j : Fin m) :
    prefixProd f j.castSucc = prefixProd (fun i : Fin m => f i.castSucc) j := by
  unfold prefixProd
  rw [List.ofFn_succ', List.concat_eq_append,
    List.take_append_of_le_length (by simp)]
  rfl

lemma prefixProd_last {m : ℕ} (f : Fin (m + 1) → G) :
    prefixProd f (Fin.last m) = listProd (fun i : Fin m => f i.castSucc) := by
  unfold prefixProd listProd
  rw [List.ofFn_succ', List.concat_eq_append, Fin.val_last,
    List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

end ListProd

section CommProdAndIdentities

variable {G : Type*} [Group G]

def commProd {m : ℕ} (u g : Fin m → G) : G :=
  listProd (fun j => ⁅u j, g j⁆)

lemma commProd_mem_pow {m : ℕ} (u g : Fin m → G) :
    commProd u g ∈ commutatorSet G ^ m :=
  listProd_mem_pow _ (fun j => commutator_mem_commutatorSet (u j) (g j))

lemma commProd_mem_subgroup {m : ℕ} {H : Subgroup G} [H.Normal]
    (u : Fin m → G) (hu : ∀ j, u j ∈ H) (g : Fin m → G) :
    commProd u g ∈ H := by
  induction m with
  | zero => exact H.one_mem
  | succ m ih =>
    rw [commProd, listProd_succ]
    refine H.mul_mem ?_ (ih (fun i => u i.succ) (fun i => hu i.succ) (fun i => g i.succ))
    exact Subgroup.commutator_le_left H ⊤
      (Subgroup.commutator_mem_commutator (hu 0) (Subgroup.mem_top (g 0)))

lemma map_commProd {H : Type*} [Group H] (φ : G →* H) {m : ℕ} (u g : Fin m → G) :
    φ (commProd u g) = commProd (fun j => φ (u j)) (fun j => φ (g j)) := by
  unfold commProd
  rw [map_listProd]
  congr 1
  ext j
  exact map_commutatorElement φ (u j) (g j)

/-- Telescoping identity in a group:
`(∏ j, (D j * C j)) * (∏ j, C j)⁻¹ = ∏ j, conj (prefixProd C j) (D j)`. -/
lemma prod_mul_telescoping {m : ℕ} (D C : Fin m → G) :
    listProd (fun j => D j * C j) * (listProd C)⁻¹ =
      listProd (fun j => MulAut.conj (prefixProd C j) (D j)) := by
  induction m with
  | zero =>
    simp [listProd_zero]
  | succ m ih =>
    rw [listProd_succ, listProd_succ, listProd_succ, prefixProd_zero]
    simp only [map_one, MulAut.one_apply]
    have hih := ih (fun i => D i.succ) (fun i => C i.succ)
    have hconj :
        listProd (fun i : Fin m => MulAut.conj (prefixProd C i.succ) (D i.succ)) =
          MulAut.conj (C 0) (listProd (fun i : Fin m =>
            MulAut.conj (prefixProd (fun k => C k.succ) i) (D i.succ))) := by
      rw [map_listProd]
      congr 1
      ext i
      rw [prefixProd_succ, map_mul, MulAut.mul_apply]
    rw [hconj, ← hih]
    change D 0 * C 0 * listProd (fun i => D i.succ * C i.succ) *
      (C 0 * listProd (fun i => C i.succ))⁻¹ =
      D 0 * (C 0 * (listProd (fun i => D i.succ * C i.succ) *
        (listProd (fun i => C i.succ))⁻¹) * (C 0)⁻¹)
    group

def tau {m : ℕ} (g u : Fin m → G) (j : Fin m) : G :=
  prefixProd (fun i => ⁅u i, g i⁆) j * u j

lemma comm_mul_right_eq (u a g : G) :
    ⁅u * a, g⁆ = MulAut.conj u ⁅a, g⁆ * ⁅u, g⁆ := by
  change (u * a) * g * (u * a)⁻¹ * g⁻¹ =
    (u * (a * g * a⁻¹ * g⁻¹) * u⁻¹) * (u * g * u⁻¹ * g⁻¹)
  group

/-- Lemma 3.11 (single block, left commutator convention). -/
lemma lemma_3_11_single {m : ℕ} (u a g : Fin m → G) :
    commProd (fun j => u j * a j) g * (commProd u g)⁻¹ =
      listProd (fun j => ⁅MulAut.conj (tau g u j) (a j), MulAut.conj (tau g u j) (g j)⁆) := by
  have h1 : commProd (fun j => u j * a j) g =
      listProd (fun j => MulAut.conj (u j) ⁅a j, g j⁆ * ⁅u j, g j⁆) := by
    unfold commProd
    congr 1
    ext j
    exact comm_mul_right_eq (u j) (a j) (g j)
  rw [h1, commProd, prod_mul_telescoping]
  congr 1
  ext j
  rw [tau, map_mul, MulAut.mul_apply, map_commutatorElement, map_commutatorElement,
    MulAut.mul_apply]

/-- Lemma 3.11 (multiple blocks). -/
lemma lemma_3_11_multi {s m : ℕ} (u a : Fin s → Fin m → G) (g : Fin m → G) :
    listProd (fun i => commProd (fun j => u i j * a i j) g) *
        (listProd (fun i => commProd (u i) g))⁻¹ =
      listProd (fun i =>
        commProd
          (fun j => MulAut.conj (prefixProd (fun r => commProd (u r) g) i * tau g (u i) j) (a i j))
          (fun j => MulAut.conj (prefixProd (fun r => commProd (u r) g) i * tau g (u i) j) (g j))) := by
  let D : Fin s → G := fun i =>
    commProd (fun j => u i j * a i j) g * (commProd (u i) g)⁻¹
  let C : Fin s → G := fun i => commProd (u i) g
  have hDC : (fun i => commProd (fun j => u i j * a i j) g) = fun i => D i * C i := by
    ext i
    dsimp [D, C]
    group
  rw [hDC, prod_mul_telescoping]
  congr 1
  ext i
  dsimp only [D, C]
  rw [lemma_3_11_single, map_listProd]
  unfold commProd
  congr 1
  ext j
  dsimp only
  rw [map_commutatorElement, map_mul, MulAut.mul_apply, MulAut.mul_apply]

def hPrefix {m : ℕ} (g : Fin m → G) (j : Fin m) : G :=
  (((List.ofFn g).take j.1).reverse.prod)⁻¹

lemma hPrefix_zero {m : ℕ} (g : Fin (m + 1) → G) : hPrefix g 0 = 1 := by
  simp [hPrefix]

lemma hPrefix_castSucc {m : ℕ} (g : Fin (m + 1) → G) (j : Fin m) :
    hPrefix g j.castSucc = hPrefix (fun i : Fin m => g i.castSucc) j := by
  unfold hPrefix
  rw [List.ofFn_succ', List.concat_eq_append,
    List.take_append_of_le_length (by simp)]
  rfl

lemma hPrefix_last {m : ℕ} (g : Fin (m + 1) → G) :
    hPrefix g (Fin.last m) = (((List.ofFn (fun i : Fin m => g i.castSucc)).reverse).prod)⁻¹ := by
  unfold hPrefix
  rw [List.ofFn_succ', List.concat_eq_append, Fin.val_last,
    List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

/-- Helper: `Q_m = (∏_{i < m} [u i, g i]) * (g_{m-1} * ... * g_0)` lies in the subgroup generated by
`conj (tau g u j) (g j)` and equals the reversed product of those conjugates. -/
lemma lemma_3_12_aux {m : ℕ} (g u : Fin m → G) :
    let P : Fin m → G := fun j => MulAut.conj (tau g u j) (g j)
    let T : Fin m → G := fun j => MulAut.conj (hPrefix g j * u j) (g j)
    Subgroup.closure (Set.range P) = Subgroup.closure (Set.range T) ∧
      ((List.ofFn P).reverse.prod) =
        commProd u g * ((List.ofFn g).reverse.prod) := by
  induction m with
  | zero =>
    constructor
    · simp
    · simp [commProd, listProd_zero]
  | succ m ih =>
    let g' : Fin m → G := fun i => g i.castSucc
    let u' : Fin m → G := fun i => u i.castSucc
    obtain ⟨hcl, hQ⟩ := ih g' u'
    let P : Fin (m + 1) → G := fun j => MulAut.conj (tau g u j) (g j)
    let T : Fin (m + 1) → G := fun j => MulAut.conj (hPrefix g j * u j) (g j)
    let P' : Fin m → G := fun i => MulAut.conj (tau g' u' i) (g' i)
    let T' : Fin m → G := fun i => MulAut.conj (hPrefix g' i * u' i) (g' i)
    have hP_cast : ∀ i : Fin m, P i.castSucc = P' i := by
      intro i
      dsimp [P, P', tau, g', u']
      rw [prefixProd_castSucc]
    have hT_cast : ∀ i : Fin m, T i.castSucc = T' i := by
      intro i
      dsimp [T, T', g', u']
      rw [hPrefix_castSucc]
    let Q := (List.ofFn P').reverse.prod
    have hQ_mem_P : Q ∈ Subgroup.closure (Set.range P') := by
      have hsub : ∀ x ∈ (List.ofFn P').reverse, x ∈ Subgroup.closure (Set.range P') := by
        intro x hx
        rw [List.mem_reverse, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Subgroup.subset_closure ⟨i, rfl⟩
      exact Subgroup.list_prod_mem _ hsub
    have hlast_eq : P (Fin.last m) = MulAut.conj Q (T (Fin.last m)) := by
      have htau : tau g u (Fin.last m) = commProd u' g' * u (Fin.last m) := by
        unfold tau commProd
        rw [prefixProd_last]
      have hmul : Q * hPrefix g (Fin.last m) = commProd u' g' := by
        dsimp [Q]
        rw [hQ, hPrefix_last]
        change commProd u' g' * (List.ofFn g').reverse.prod *
          ((List.ofFn g').reverse.prod)⁻¹ = commProd u' g'
        group
      dsimp only [P, T]
      rw [htau, ← hmul, mul_assoc, map_mul, MulAut.mul_apply]
    have hQ_succ : (List.ofFn P).reverse.prod = commProd u g * (List.ofFn g).reverse.prod := by
      have hlistP : List.ofFn P = List.ofFn P' ++ [P (Fin.last m)] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        congr 2
        funext i
        exact hP_cast i
      have hlistg : List.ofFn g = List.ofFn g' ++ [g (Fin.last m)] := by
        rw [List.ofFn_succ', List.concat_eq_append]
      rw [hlistP, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.prod_cons, hlistg, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
      change P (Fin.last m) * Q = commProd u g * (g (Fin.last m) * (List.ofFn g').reverse.prod)
      have htau : tau g u (Fin.last m) = commProd u' g' * u (Fin.last m) := by
        unfold tau commProd
        rw [prefixProd_last]
      have hc : commProd u g = commProd u' g' * ⁅u (Fin.last m), g (Fin.last m)⁆ := by
        unfold commProd
        rw [listProd_succ_last]
      rw [hc]
      dsimp only [P, Q]
      rw [htau, hQ]
      change (commProd u' g' * u (Fin.last m)) * g (Fin.last m) *
          (commProd u' g' * u (Fin.last m))⁻¹ *
          (commProd u' g' * (List.ofFn g').reverse.prod) =
        commProd u' g' * (u (Fin.last m) * g (Fin.last m) * (u (Fin.last m))⁻¹ *
          (g (Fin.last m))⁻¹) * (g (Fin.last m) * (List.ofFn g').reverse.prod)
      group
    refine ⟨?_, hQ_succ⟩
    have hP'_le_P : Subgroup.closure (Set.range P') ≤ Subgroup.closure (Set.range P) := by
      refine Subgroup.closure_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, hP_cast i⟩
    have hT'_le_T : Subgroup.closure (Set.range T') ≤ Subgroup.closure (Set.range T) := by
      refine Subgroup.closure_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, hT_cast i⟩
    have hQ_in_P : Q ∈ Subgroup.closure (Set.range P) := hP'_le_P hQ_mem_P
    have hQ_in_T : Q ∈ Subgroup.closure (Set.range T) := hT'_le_T (hcl ▸ hQ_mem_P)
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · change P (Fin.last m) ∈ Subgroup.closure (Set.range T)
        rw [hlast_eq]
        have hTl : T (Fin.last m) ∈ Subgroup.closure (Set.range T) :=
          Subgroup.subset_closure ⟨Fin.last m, rfl⟩
        exact (Subgroup.closure (Set.range T)).mul_mem
          ((Subgroup.closure (Set.range T)).mul_mem hQ_in_T hTl)
          ((Subgroup.closure (Set.range T)).inv_mem hQ_in_T)
      · change P i.castSucc ∈ Subgroup.closure (Set.range T)
        rw [hP_cast i]
        exact hT'_le_T (hcl ▸ Subgroup.subset_closure ⟨i, rfl⟩)
    · rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · change T (Fin.last m) ∈ Subgroup.closure (Set.range P)
        have hPl : P (Fin.last m) ∈ Subgroup.closure (Set.range P) :=
          Subgroup.subset_closure ⟨Fin.last m, rfl⟩
        have hinv : T (Fin.last m) = Q⁻¹ * P (Fin.last m) * Q := by
          rw [hlast_eq]
          change T (Fin.last m) = Q⁻¹ * (Q * T (Fin.last m) * Q⁻¹) * Q
          group
        rw [hinv]
        exact (Subgroup.closure (Set.range P)).mul_mem
          ((Subgroup.closure (Set.range P)).mul_mem
            ((Subgroup.closure (Set.range P)).inv_mem hQ_in_P) hPl) hQ_in_P
      · change T i.castSucc ∈ Subgroup.closure (Set.range P)
        rw [hT_cast i]
        exact hP'_le_P (hcl.symm ▸ Subgroup.subset_closure ⟨i, rfl⟩)

/-- Lemma 3.12: `⟨conj (tau g u j) (g j)⟩ = ⟨conj (hPrefix g j * u j) (g j)⟩`. -/
lemma lemma_3_12 {m : ℕ} (g u : Fin m → G) :
    Subgroup.closure (Set.range fun j => MulAut.conj (tau g u j) (g j)) =
      Subgroup.closure (Set.range fun j => MulAut.conj (hPrefix g j * u j) (g j)) :=
  (lemma_3_12_aux g u).1

end CommProdAndIdentities

section IterCommAndLemma34

variable {G : Type*} [Group G]

def iterComm (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅iterComm H n, (⊤ : Subgroup G)⁆

lemma iterComm_zero (H : Subgroup G) : iterComm H 0 = H := rfl

lemma iterComm_succ (H : Subgroup G) (n : ℕ) :
    iterComm H (n + 1) = ⁅iterComm H n, (⊤ : Subgroup G)⁆ := rfl

instance iterComm_normal (H : Subgroup G) [hH : H.Normal] : ∀ n, (iterComm H n).Normal
  | 0 => hH
  | n + 1 => by
    have := iterComm_normal H n
    change (⁅iterComm H n, (⊤ : Subgroup G)⁆).Normal
    infer_instance

lemma iterComm_le_prev (H : Subgroup G) [H.Normal] (n : ℕ) :
    iterComm H (n + 1) ≤ iterComm H n :=
  Subgroup.commutator_le_left _ _

lemma iterComm_antitone (H : Subgroup G) [H.Normal] {a b : ℕ} (h : a ≤ b) :
    iterComm H b ≤ iterComm H a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (iterComm_le_prev H _).trans ih

lemma iterComm_le_self (H : Subgroup G) [H.Normal] (n : ℕ) : iterComm H n ≤ H :=
  iterComm_antitone H (Nat.zero_le n)

lemma iterComm_map {Q : Type*} [Group Q] (H : Subgroup G) (q : G →* Q) (hq : Surjective q) :
    ∀ n, (iterComm H n).map q = iterComm (H.map q) n
  | 0 => rfl
  | n + 1 => by
    rw [iterComm_succ, iterComm_succ, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective q hq, iterComm_map H q hq n]

lemma iterComm_stabilizes [Finite G] (H : Subgroup G) [H.Normal] :
    ∃ n : ℕ, 1 ≤ n ∧ iterComm H (n + 1) = iterComm H n := by
  let S : Set (Subgroup G) := Set.range (fun k : ℕ => iterComm H (k + 1))
  have hS : S.Nonempty := ⟨iterComm H 1, 0, rfl⟩
  obtain ⟨M, ⟨k, rfl⟩, hmin⟩ := (Set.toFinite S).exists_minimal hS
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ?_⟩
  exact le_antisymm (iterComm_le_prev H (k + 1))
    (hmin ⟨k + 1, rfl⟩ (iterComm_le_prev H (k + 1)))

/-- When `[L, G]` is central in `G`, `[L, G]` consists of single ordered products
`∏ i, [a i, g i]` for generators `g : Fin d → G`. -/
lemma commutator_eq_commProd_of_central (L : Subgroup G) [L.Normal]
    (hcent : ⁅L, (⊤ : Subgroup G)⁆ ≤ Subgroup.center G)
    {d : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∀ x ∈ ⁅L, (⊤ : Subgroup G)⁆, ∃ a : Fin d → L, x = commProd (fun i => (a i : G)) g := by
  have hc : ∀ y ∈ ⁅L, (⊤ : Subgroup G)⁆, ∀ z : G, z * y = y * z := fun y hy z =>
    (Subgroup.mem_center_iff.mp (hcent hy) z)
  have hcomm_mem (a : L) (z : G) : ⁅(a : G), z⁆ ∈ ⁅L, (⊤ : Subgroup G)⁆ :=
    Subgroup.commutator_mem_commutator a.2 (Subgroup.mem_top z)
  have hmul_left (a b : L) (z : G) : ⁅(a : G) * b, z⁆ = ⁅(a : G), z⁆ * ⁅(b : G), z⁆ := by
    rw [comm_mul_right_eq]
    have hcz := hc _ (hcomm_mem b z) (a : G)
    have h1 : MulAut.conj (a : G) ⁅(b : G), z⁆ = ⁅(b : G), z⁆ := by
      change (a : G) * ⁅(b : G), z⁆ * (a : G)⁻¹ = ⁅(b : G), z⁆
      rw [hcz]; group
    rw [h1, hc _ (hcomm_mem b z) ⁅(a : G), z⁆]
  have hmul_right (a : L) (y z : G) : ⁅(a : G), y * z⁆ = ⁅(a : G), y⁆ * ⁅(a : G), z⁆ := by
    have h1 : ⁅(a : G), y * z⁆ = ⁅(a : G), y⁆ * (y * ⁅(a : G), z⁆ * y⁻¹) := by
      change (a : G) * (y * z) * (a : G)⁻¹ * (y * z)⁻¹ =
        ((a : G) * y * (a : G)⁻¹ * y⁻¹) * (y * ((a : G) * z * (a : G)⁻¹ * z⁻¹) * y⁻¹)
      group
    rw [h1, hc _ (hcomm_mem a z) y]
    group
  have hinv_left (a : L) (z : G) : ⁅(a : G)⁻¹, z⁆ = ⁅(a : G), z⁆⁻¹ := by
    have h := hmul_left a a⁻¹ z
    simp only [Subgroup.coe_inv, mul_inv_cancel, commutatorElement_one_left] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hinv_right (a : L) (z : G) : ⁅(a : G), z⁻¹⁆ = ⁅(a : G), z⁆⁻¹ := by
    have h := hmul_right a z z⁻¹
    simp only [mul_inv_cancel, commutatorElement_one_right] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  -- The set of all `commProd (fun i => (a i : G)) g` is a subgroup of `G`!
  let P : Subgroup G :=
    { carrier := {x : G | ∃ a : Fin d → L, x = commProd (fun i => (a i : G)) g}
      one_mem' := ⟨fun _ => 1, by simp [commProd, listProd_one]⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨fun i => a i * b i, ?_⟩
        -- Both factors commute termwise since every commutator is central
        clear hg
        induction d with
        | zero => simp [commProd, listProd_zero]
        | succ d ih =>
          rw [commProd, listProd_succ, commProd, listProd_succ, commProd, listProd_succ]
          have hstep := ih (fun i => g i.succ) (fun i => a i.succ) (fun i => b i.succ)
          unfold commProd at hstep
          simp only [Subgroup.coe_mul] at hstep ⊢
          rw [hmul_left (a 0) (b 0) (g 0), ← hstep]
          have hcm := hc _ (hcomm_mem (b 0) (g 0)) (listProd (fun i => ⁅(a i.succ : G), g i.succ⁆))
          calc ⁅(a 0 : G), g 0⁆ * listProd (fun i => ⁅(a i.succ : G), g i.succ⁆) *
                (⁅(b 0 : G), g 0⁆ * listProd (fun i => ⁅(b i.succ : G), g i.succ⁆))
              = ⁅(a 0 : G), g 0⁆ * (listProd (fun i => ⁅(a i.succ : G), g i.succ⁆) *
                ⁅(b 0 : G), g 0⁆) * listProd (fun i => ⁅(b i.succ : G), g i.succ⁆) := by group
            _ = ⁅(a 0 : G), g 0⁆ * (⁅(b 0 : G), g 0⁆ *
                listProd (fun i => ⁅(a i.succ : G), g i.succ⁆)) *
                listProd (fun i => ⁅(b i.succ : G), g i.succ⁆) := by rw [hcm]
            _ = ⁅(a 0 : G), g 0⁆ * ⁅(b 0 : G), g 0⁆ *
                (listProd (fun i => ⁅(a i.succ : G), g i.succ⁆) *
                listProd (fun i => ⁅(b i.succ : G), g i.succ⁆)) := by group
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨fun i => (a i)⁻¹, ?_⟩
        clear hg
        induction d with
        | zero => simp [commProd, listProd_zero]
        | succ d ih =>
          rw [commProd, listProd_succ, commProd, listProd_succ, mul_inv_rev]
          have hstep := ih (fun i => g i.succ) (fun i => a i.succ)
          unfold commProd at hstep
          simp only [Subgroup.coe_inv] at hstep ⊢
          rw [hinv_left (a 0) (g 0), ← hstep]
          have hinv_c : ⁅(a 0 : G), g 0⁆⁻¹ ∈ ⁅L, (⊤ : Subgroup G)⁆ :=
            (⁅L, (⊤ : Subgroup G)⁆).inv_mem (hcomm_mem (a 0) (g 0))
          exact hc _ hinv_c _ }
  have hle : ⁅L, (⊤ : Subgroup G)⁆ ≤ P := by
    rw [Subgroup.commutator_le]
    intro a ha z hz_top
    clear hz_top
    have hz : z ∈ Subgroup.closure (Set.range g) := hg.symm ▸ Subgroup.mem_top z
    induction hz using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      classical
      refine ⟨fun j => if j = i then ⟨a, ha⟩ else 1, ?_⟩
      unfold commProd
      have hsingle : ∀ (n : ℕ) (k : Fin n) (f : Fin n → G),
          (∀ j, j ≠ k → f j = 1) → listProd f = f k := by
        intro n k f
        induction n with
        | zero => exact Fin.elim0 k
        | succ n ih =>
          refine Fin.cases ?_ (fun k' => ?_) k
          · intro hf
            rw [listProd_succ]
            have hrest : (fun j : Fin n => f j.succ) = fun _ => 1 := by
              ext j; exact hf j.succ (Fin.succ_ne_zero j)
            rw [hrest, listProd_one, mul_one]
          · intro hf
            rw [listProd_succ, hf 0 (Fin.succ_ne_zero k').symm, one_mul]
            exact ih k' (fun j => f j.succ) (fun j hj => hf j.succ (fun h => hj (Fin.succ_inj.mp h)))
      symm
      trans ⁅(((if i = i then (⟨a, ha⟩ : L) else 1) : L) : G), g i⁆
      · apply hsingle d i
        intro j hj
        simp [hj]
      · simp
    | one =>
      rw [commutatorElement_one_right]
      exact P.one_mem
    | mul y z _ _ ihy ihz =>
      rw [hmul_right ⟨a, ha⟩ y z]
      exact P.mul_mem ihy ihz
    | inv y _ ihy =>
      rw [hinv_right ⟨a, ha⟩ y]
      exact P.inv_mem ihy
  intro x hx
  exact hle hx

/-- Lemma 3.4: For any `H ◁ G = ⟨g_0, ..., g_{d-1}⟩` and `n ≥ 1`,
`[H, G] ⊆ [H,ₙ G] * ∏ i, [H, g_i]`. -/
lemma lemma_3_4 (H : Subgroup G) [H.Normal] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ ⁅H, (⊤ : Subgroup G)⁆,
      ∃ b ∈ iterComm H n, ∃ a : Fin d → H, x = b * commProd (fun i => (a i : G)) g := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      intro x hx
      exact ⟨x, hx, fun _ => 1, by simp [commProd, listProd_one]⟩
    | succ m =>
      intro x hx
      obtain ⟨b, hb, a, rfl⟩ := ih (Nat.succ_le_succ (Nat.zero_le m)) x hx
      -- Pass to Q = G ⧸ iterComm H (m + 2) where iterComm H (m + 1) is central
      let K := iterComm H (m + 2)
      let q := QuotientGroup.mk' K
      have hq : Surjective q := QuotientGroup.mk'_surjective K
      let L := (iterComm H m).map q
      haveI : L.Normal := (iterComm_normal H m).map q hq
      have hLcomm : ⁅L, (⊤ : Subgroup (G ⧸ K))⁆ = (iterComm H (m + 1)).map q := by
        dsimp only [L]
        rw [← Subgroup.map_top_of_surjective q hq, ← Subgroup.map_commutator, ← iterComm_succ]
      have hcent : ⁅L, (⊤ : Subgroup (G ⧸ K))⁆ ≤ Subgroup.center (G ⧸ K) := by
        rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center, hLcomm,
          ← Subgroup.map_top_of_surjective q hq, ← Subgroup.map_commutator,
          ← iterComm_succ, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      have hgq : Subgroup.closure (Set.range (q ∘ g)) = ⊤ := by
        rw [Set.range_comp, ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective q hq]
      have hbq : q b ∈ ⁅L, (⊤ : Subgroup (G ⧸ K))⁆ := by
        rw [hLcomm]
        exact ⟨b, hb, rfl⟩
      obtain ⟨c', hc'⟩ := commutator_eq_commProd_of_central L hcent (q ∘ g) hgq (q b) hbq
      have hex (i : Fin d) : ∃ r : iterComm H m, q (r : G) = (c' i : G ⧸ K) := by
        obtain ⟨r, hr, heq⟩ := (c' i).2
        exact ⟨⟨r, hr⟩, heq⟩
      choose r hr using hex
      -- Slide central commutators [q (r i), q (g i)] into [q (a i), q (g i)]
      have hslide : q b * q (commProd (fun i => (a i : G)) g) =
          q (commProd (fun i => (a i : G) * (r i : G)) g) := by
        rw [hc', map_commProd, map_commProd]
        have hcentral (i : Fin d) : ⁅q (r i : G), q (g i)⁆ ∈ Subgroup.center (G ⧸ K) := by
          apply hcent
          exact Subgroup.commutator_mem_commutator ⟨r i, (r i).2, rfl⟩ (Subgroup.mem_top _)
        have hterm (i : Fin d) :
            ⁅q (a i : G) * q (r i : G), q (g i)⁆ =
              ⁅q (r i : G), q (g i)⁆ * ⁅q (a i : G), q (g i)⁆ := by
          rw [comm_mul_right_eq]
          have hcm := Subgroup.mem_center_iff.mp (hcentral i) (q (a i : G))
          have hc1 : MulAut.conj (q (a i : G)) ⁅q (r i : G), q (g i)⁆ =
              ⁅q (r i : G), q (g i)⁆ := by
            change q (a i : G) * ⁅q (r i : G), q (g i)⁆ * (q (a i : G))⁻¹ = _
            rw [hcm]; group
          rw [hc1]
        have hprod : ∀ (k : ℕ) (u v w : Fin k → G ⧸ K),
            (∀ i, ⁅v i, w i⁆ ∈ Subgroup.center (G ⧸ K)) →
            (∀ i, ⁅u i * v i, w i⁆ = ⁅v i, w i⁆ * ⁅u i, w i⁆) →
            commProd v w * commProd u w = commProd (fun i => u i * v i) w := by
          intro k u v w hzc htm
          induction k with
          | zero => simp [commProd, listProd_zero]
          | succ k ihk =>
            rw [commProd, listProd_succ, commProd, listProd_succ, commProd, listProd_succ]
            have hstep := ihk (fun i => u i.succ) (fun i => v i.succ) (fun i => w i.succ)
              (fun i => hzc i.succ) (fun i => htm i.succ)
            unfold commProd at hstep
            rw [htm 0, ← hstep]
            have h1 := Subgroup.mem_center_iff.mp (hzc 0) (listProd (fun i => ⁅v i.succ, w i.succ⁆))
            have h2 := Subgroup.mem_center_iff.mp (hzc 0) ⁅u 0, w 0⁆
            -- wait: we want (v0 * V) * (u0 * U) = (v0 * u0) * (V * U)
            -- we just need V to commute with u0! Wait: EVERY factor of V is central!
            have hVcent : listProd (fun i => ⁅v i.succ, w i.succ⁆) ∈ Subgroup.center (G ⧸ K) := by
              have hmem : ∀ j : Fin k, ⁅v j.succ, w j.succ⁆ ∈ Subgroup.center (G ⧸ K) :=
                fun j => hzc j.succ
              have hsub : ∀ x ∈ List.ofFn (fun j : Fin k => ⁅v j.succ, w j.succ⁆),
                  x ∈ Subgroup.center (G ⧸ K) := by
                intro x hx
                rw [List.mem_ofFn] at hx
                obtain ⟨j, rfl⟩ := hx
                exact hmem j
              exact Subgroup.list_prod_mem _ hsub
            have hVu := Subgroup.mem_center_iff.mp hVcent ⁅u 0, w 0⁆
            calc ⁅v 0, w 0⁆ * listProd (fun i => ⁅v i.succ, w i.succ⁆) *
                  (⁅u 0, w 0⁆ * listProd (fun i => ⁅u i.succ, w i.succ⁆))
                = ⁅v 0, w 0⁆ * (listProd (fun i => ⁅v i.succ, w i.succ⁆) * ⁅u 0, w 0⁆) *
                  listProd (fun i => ⁅u i.succ, w i.succ⁆) := by group
              _ = ⁅v 0, w 0⁆ * (⁅u 0, w 0⁆ * listProd (fun i => ⁅v i.succ, w i.succ⁆)) *
                  listProd (fun i => ⁅u i.succ, w i.succ⁆) := by rw [← hVu]
              _ = ⁅v 0, w 0⁆ * ⁅u 0, w 0⁆ *
                  (listProd (fun i => ⁅v i.succ, w i.succ⁆) *
                  listProd (fun i => ⁅u i.succ, w i.succ⁆)) := by group
        have hcr : (fun i => (c' i : G ⧸ K)) = fun i => q (r i : G) := funext fun i => (hr i).symm
        rw [hcr]
        have hres := hprod d (fun i => q (a i : G)) (fun i => q (r i : G)) (fun i => q (g i))
          hcentral hterm
        change commProd (fun i => q (r i : G)) (fun i => q (g i)) *
            commProd (fun j => q (a j : G)) (fun j => q (g j)) =
          commProd (fun j => q ((a j : G) * (r j : G))) (fun j => q (g j))
        simpa only [map_mul] using hres
      let a' : Fin d → H := fun i => ⟨(a i : G) * (r i : G),
        H.mul_mem (a i).2 (iterComm_le_self H m (r i).2)⟩
      let b' : G := b * commProd (fun i => (a i : G)) g * (commProd (fun i => (a' i : G)) g)⁻¹
      have hb' : b' ∈ K := by
        rw [← QuotientGroup.eq_one_iff]
        change q b' = 1
        dsimp [b', a']
        rw [map_mul, map_mul, map_inv, hslide, mul_inv_cancel]
      refine ⟨b', hb', a', ?_⟩
      dsimp [b']
      group

end IterCommAndLemma34

section QuasiMinimal

variable {G : Type*} [Group G]

/-- Hall's Three Subgroups Lemma (normal subgroup form, trivial target). -/
lemma three_subgroups_bot (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal]
    (h1 : ⁅⁅A, B⁆, C⁆ = ⊥) (h2 : ⁅⁅B, C⁆, A⁆ = ⊥) : ⁅⁅C, A⁆, B⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro x hx b hb
  -- First show `⁅C, A⁆ ≤ centralizer B` by commutator_le on `⁅C, A⁆`:
  have hle : ⁅C, A⁆ ≤ Subgroup.centralizer (B : Set G) := by
    rw [Subgroup.commutator_le]
    intro c hc a ha
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    -- Hall-Witt identity: for a ∈ A, b ∈ B, c ∈ C,
    -- if [a, b] commutes with C and [b, c] commutes with A, then [c, a] commutes with b!
    -- Direct calculation using `[a, b⁻¹] ∈ ⁅A, B⁆` commuting with `c`,
    -- and `[b, c] ∈ ⁅B, C⁆` commuting with `a`, etc.
    have hAB : ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ C, ⁅u, v⁆ * w = w * ⁅u, v⁆ := fun u hu v hv w hw =>
      commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (h1.le (Subgroup.commutator_mem_commutator
          (Subgroup.commutator_mem_commutator hu hv) hw)))
    have hBC : ∀ v ∈ B, ∀ w ∈ C, ∀ u ∈ A, ⁅v, w⁆ * u = u * ⁅v, w⁆ := fun v hv w hw u hu =>
      commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (h2.le (Subgroup.commutator_mem_commutator
          (Subgroup.commutator_mem_commutator hv hw) hu)))
    -- Hall-Witt identity in left commutator convention:
    -- (a * ⁅c, ⁅a⁻¹, y⁆⁆ * a⁻¹) * (y * ⁅a, ⁅y⁻¹, c⁆⁆ * y⁻¹) * (c * ⁅y, ⁅c⁻¹, a⁆⁆ * c⁻¹) = 1
    have hw :
        (a * ⁅c⁻¹, ⁅a⁻¹, y⁆⁆ * a⁻¹) * (y * ⁅a, ⁅y⁻¹, c⁻¹⁆⁆ * y⁻¹) *
          (c⁻¹ * ⁅y, ⁅(c⁻¹)⁻¹, a⁆⁆ * (c⁻¹)⁻¹) = 1 := by
      simp only [commutatorElement_def]
      group
    have h1' : ⁅c⁻¹, ⁅a⁻¹, y⁆⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr
        (hAB a⁻¹ (A.inv_mem ha) y hy c⁻¹ (C.inv_mem hc)).symm
    have h2' : ⁅a, ⁅y⁻¹, c⁻¹⁆⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr
        (hBC y⁻¹ (B.inv_mem hy) c⁻¹ (C.inv_mem hc) a ha).symm
    rw [h1', h2', mul_one, mul_inv_cancel, mul_one, mul_inv_cancel, one_mul, one_mul, inv_inv] at hw
    have h3' : ⁅y, ⁅c, a⁆⁆ = 1 := by
      have hconj : c * (c⁻¹ * ⁅y, ⁅c, a⁆⁆ * c) * c⁻¹ = c * 1 * c⁻¹ := congrArg (fun t => c * t * c⁻¹) hw
      calc ⁅y, ⁅c, a⁆⁆ = c * (c⁻¹ * ⁅y, ⁅c, a⁆⁆ * c) * c⁻¹ := by group
        _ = c * 1 * c⁻¹ := hconj
        _ = 1 := by group
    exact commutatorElement_eq_one_iff_mul_comm.mp h3'
  exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
    ((Subgroup.mem_centralizer_iff.mp (hle hx) b hb).symm))

/-- If `Z` is hypercentral in `G` and `H = [H, G]`, then `[Z, H] = 1`. -/
lemma hypercentral_comm_eq_bot :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] (Z H : Subgroup G) [Z.Normal] [H.Normal],
      iterComm Z n = ⊥ → ⁅H, (⊤ : Subgroup G)⁆ = H → ⁅Z, H⁆ = ⊥ := by
  intro n
  induction n with
  | zero =>
    intro G _ Z H _ _ hZ _
    rw [iterComm_zero] at hZ
    rw [hZ, Subgroup.commutator_bot_left]
  | succ n ih =>
    intro G _ Z H _ _ hZ hH
    -- 1. Apply IH to Z1 = [Z, G] in G
    have hZ1 : iterComm ⁅Z, (⊤ : Subgroup G)⁆ n = ⊥ := by
      have heq : ∀ k, iterComm ⁅Z, (⊤ : Subgroup G)⁆ k = iterComm Z (k + 1) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [iterComm_succ, iterComm_succ, ihk]
      rw [heq n, hZ]
    have h_Z1_H : ⁅⁅Z, (⊤ : Subgroup G)⁆, H⁆ = ⊥ :=
      ih G ⁅Z, (⊤ : Subgroup G)⁆ H hZ1 hH
    -- 2. Apply IH to G ⧸ W where W = iterComm Z n ≤ center G
    let W := iterComm Z n
    let q := QuotientGroup.mk' W
    have hq : Surjective q := QuotientGroup.mk'_surjective W
    haveI : (Z.map q).Normal := (inferInstance : Z.Normal).map q hq
    haveI : (H.map q).Normal := (inferInstance : H.Normal).map q hq
    have hZq : iterComm (Z.map q) n = ⊥ := by
      rw [← iterComm_map Z q hq n, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have hHq : ⁅H.map q, (⊤ : Subgroup (G ⧸ W))⁆ = H.map q := by
      rw [← Subgroup.map_top_of_surjective q hq, ← Subgroup.map_commutator, hH]
    have hZH_le_W : ⁅Z, H⁆ ≤ W := by
      have h := ih (G ⧸ W) (Z.map q) (H.map q) hZq hHq
      rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
      exact h
    have h_ZH_top : ⁅⁅Z, H⁆, (⊤ : Subgroup G)⁆ = ⊥ := by
      apply le_antisymm _ bot_le
      calc ⁅⁅Z, H⁆, (⊤ : Subgroup G)⁆ ≤ ⁅W, (⊤ : Subgroup G)⁆ :=
            Subgroup.commutator_mono hZH_le_W le_rfl
        _ = iterComm Z (n + 1) := rfl
        _ = ⊥ := hZ
    have h_Htop_Z : ⁅⁅H, (⊤ : Subgroup G)⁆, Z⁆ = ⊥ := by
      -- three_subgroups_bot A B C: ⁅⁅A, B⁆, C⁆ = ⊥ → ⁅⁅B, C⁆, A⁆ = ⊥ → ⁅⁅C, A⁆, B⁆ = ⊥
      -- Take A = H, B = Z, C = ⊤:
      have h1 : ⁅⁅H, Z⁆, (⊤ : Subgroup G)⁆ = ⊥ := by
        rw [Subgroup.commutator_comm H Z]; exact h_ZH_top
      have hres := three_subgroups_bot H Z ⊤ h1 h_Z1_H
      rwa [Subgroup.commutator_comm ⊤ H] at hres
    rw [hH, Subgroup.commutator_comm] at h_Htop_Z
    exact h_Htop_Z

/-- A hypercentral normal subgroup contained in `[G, G]` lies in `Φ(G)` (supplements nothing). -/
lemma hypercentral_sup_eq_top :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] (Z M : Subgroup G) [Z.Normal],
      Z ≤ commutator G → iterComm Z n = ⊥ → Z ⊔ M = ⊤ → M = ⊤ := by
  intro n
  induction n with
  | zero =>
    intro G _ Z M _ _ hZ hZM
    rw [iterComm_zero] at hZ
    simpa [hZ] using hZM
  | succ n ih =>
    intro G _ Z M _ hZcomm hZ hZM
    let W := iterComm Z n
    let q := QuotientGroup.mk' W
    have hq : Surjective q := QuotientGroup.mk'_surjective W
    haveI : (Z.map q).Normal := (inferInstance : Z.Normal).map q hq
    have hZq : iterComm (Z.map q) n = ⊥ := by
      rw [← iterComm_map Z q hq n, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have hZcq : Z.map q ≤ commutator (G ⧸ W) := by
      calc Z.map q ≤ (commutator G).map q := Subgroup.map_mono hZcomm
        _ = commutator (G ⧸ W) := by
          rw [commutator_def, commutator_def, Subgroup.map_commutator,
            Subgroup.map_top_of_surjective q hq]
    have hZMq : Z.map q ⊔ M.map q = ⊤ := by
      rw [← Subgroup.map_sup, hZM, Subgroup.map_top_of_surjective q hq]
    have hMq : M.map q = ⊤ := ih (G ⧸ W) (Z.map q) (M.map q) hZcq hZq hZMq
    have hWM : W ⊔ M = ⊤ := by
      have hc := congrArg (Subgroup.comap q) hMq
      rw [Subgroup.comap_map_eq, Subgroup.comap_top, QuotientGroup.ker_mk'] at hc
      rwa [sup_comm]
    -- W is central in G, so M is normal and G / M is abelian, hence [G, G] ≤ M, so W ≤ Z ≤ [G, G] ≤ M
    have hWcent : W ≤ Subgroup.center G :=
      Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hZ
    haveI : M.Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      apply top_unique
      rw [← hWM]
      refine sup_le ?_ M.le_normalizer
      exact le_trans (fun w hw => Subgroup.mem_centralizer_iff.mpr fun m _ =>
        Subgroup.mem_center_iff.mp (hWcent hw) m) (Subgroup.centralizer_le_normalizer _)
    have hab : commutator G ≤ M := by
      rw [commutator_def, Subgroup.commutator_le]
      intro x _ y _
      obtain ⟨w₁, hw₁, m₁, hm₁, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
        (show x ∈ W ⊔ M by rw [hWM]; trivial)
      obtain ⟨w₂, hw₂, m₂, hm₂, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
        (show y ∈ W ⊔ M by rw [hWM]; trivial)
      have hc1 : ∀ z, z * w₁ = w₁ * z := Subgroup.mem_center_iff.mp (hWcent hw₁)
      have hc2 : ∀ z, z * w₂ = w₂ * z := Subgroup.mem_center_iff.mp (hWcent hw₂)
      have heq : ⁅w₁ * m₁, w₂ * m₂⁆ = ⁅m₁, m₂⁆ := by
        simp only [commutatorElement_def]
        have hi1 : ∀ z, z * w₁⁻¹ = w₁⁻¹ * z := Subgroup.mem_center_iff.mp
          (Subgroup.inv_mem (Subgroup.center G) (hWcent hw₁))
        have hi2 : ∀ z, z * w₂⁻¹ = w₂⁻¹ * z := Subgroup.mem_center_iff.mp
          (Subgroup.inv_mem (Subgroup.center G) (hWcent hw₂))
        calc (w₁ * m₁) * (w₂ * m₂) * (w₁ * m₁)⁻¹ * (w₂ * m₂)⁻¹
            = w₁ * (m₁ * w₂) * m₂ * m₁⁻¹ * w₁⁻¹ * m₂⁻¹ * w₂⁻¹ := by group
          _ = w₁ * (w₂ * m₁) * m₂ * m₁⁻¹ * w₁⁻¹ * m₂⁻¹ * w₂⁻¹ := by rw [hc2 m₁]
          _ = w₁ * w₂ * (m₁ * m₂ * m₁⁻¹ * w₁⁻¹) * m₂⁻¹ * w₂⁻¹ := by group
          _ = w₁ * w₂ * (w₁⁻¹ * (m₁ * m₂ * m₁⁻¹)) * m₂⁻¹ * w₂⁻¹ := by rw [hi1 (m₁ * m₂ * m₁⁻¹)]
          _ = w₁ * (w₂ * w₁⁻¹) * (m₁ * m₂ * m₁⁻¹ * m₂⁻¹) * w₂⁻¹ := by group
          _ = w₁ * (w₁⁻¹ * w₂) * (m₁ * m₂ * m₁⁻¹ * m₂⁻¹) * w₂⁻¹ := by rw [hi1 w₂]
          _ = w₂ * (m₁ * m₂ * m₁⁻¹ * m₂⁻¹ * w₂⁻¹) := by group
          _ = w₂ * (w₂⁻¹ * (m₁ * m₂ * m₁⁻¹ * m₂⁻¹)) := by rw [hi2 (m₁ * m₂ * m₁⁻¹ * m₂⁻¹)]
          _ = m₁ * m₂ * m₁⁻¹ * m₂⁻¹ := by group
      rw [heq]
      exact M.mul_mem (M.mul_mem (M.mul_mem hm₁ hm₂) (M.inv_mem hm₁)) (M.inv_mem hm₂)
    have hWM_le : W ≤ M := (iterComm_le_self Z n).trans (hZcomm.trans hab)
    rw [sup_eq_right.mpr hWM_le] at hWM
    exact hWM

/-- Existence and structure of a soluble quasi-minimal normal subgroup `N` and its maximal
proper `G`-normal subgroup `Z < N`. -/
lemma exists_quasiminimal [Finite G] (H : Subgroup G) [H.Normal] [Group.IsSolvable H]
    (hHne : H ≠ ⊥) (hHcomm : ⁅H, (⊤ : Subgroup G)⁆ = H) :
    ∃ (N Z : Subgroup G) (_ : N.Normal) (_ : Z.Normal),
      N ≤ H ∧ Z < N ∧ ⁅N, (⊤ : Subgroup G)⁆ = N ∧
      (∃ n, iterComm Z n = ⊥) ∧ ⁅Z, H⁆ = ⊥ ∧
      (∀ K : Subgroup G, K.Normal → Z ≤ K → K ≤ N → K = Z ∨ K = N) ∧
      ⁅N, N⁆ ≤ Z := by
  let pool : Set (Subgroup G) :=
    {N | N.Normal ∧ N ≤ H ∧ N ≠ ⊥ ∧ ⁅N, (⊤ : Subgroup G)⁆ = N}
  obtain ⟨N, ⟨hNnorm, hNH, hNne, hNcomm⟩, hNmin⟩ :=
    (Set.toFinite pool).exists_minimal ⟨H, inferInstance, le_rfl, hHne, hHcomm⟩
  let zpool : Set (Subgroup G) := {Z | Z.Normal ∧ Z < N}
  obtain ⟨Z, ⟨hZnorm, hZlt⟩, hZmax⟩ :=
    (Set.toFinite zpool).exists_maximal ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hNne⟩
  have hZhyp : ∃ n, iterComm Z n = ⊥ := by
    obtain ⟨n, _, hstab⟩ := iterComm_stabilizes Z
    refine ⟨n, ?_⟩
    by_contra hne
    have hle : iterComm Z n ≤ N := (iterComm_le_self Z n).trans hZlt.le
    have heq : iterComm Z n = N :=
      le_antisymm hle (hNmin ⟨inferInstance, hle.trans hNH, hne, hstab⟩ hle)
    exact hZlt.not_ge (heq ▸ iterComm_le_self Z n)
  obtain ⟨n, hn⟩ := hZhyp
  have hZH : ⁅Z, H⁆ = ⊥ := hypercentral_comm_eq_bot n G Z H hn hHcomm
  have hchief : ∀ K : Subgroup G, K.Normal → Z ≤ K → K ≤ N → K = Z ∨ K = N := by
    intro K hKn hZK hKN
    by_cases hlt : K < N
    · left
      exact le_antisymm (hZmax ⟨hKn, hlt⟩ hZK) hZK
    · right
      exact le_antisymm hKN (lt_or_eq_of_le hKN |>.resolve_left hlt |>.ge)
  have hNsol : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hNH)
  have hNder : ⁅N, N⁆ ≤ Z := by
    have hlt : ⁅N, N⁆ < N := by
      haveI : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hNne
      have step := (Subgroup.map_subtype_lt_map_subtype (G' := N)).mpr
        (Group.IsSolvable.commutator_lt_top_of_nontrivial N)
      rw [Subgroup.map_subtype_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at step
      exact step
    have hnorm : (Z ⊔ ⁅N, N⁆).Normal := inferInstance
    rcases hchief (Z ⊔ ⁅N, N⁆) hnorm le_sup_left (sup_le hZlt.le hlt.le) with heq | heq
    · exact le_sup_right.trans heq.le
    · -- Impossible: if Z ⊔ [N, N] = N, then in N / Z we have [N/Z, N/Z] = N/Z, contradicting solvable!
      exfalso
      let q := QuotientGroup.mk' Z
      have hq : Surjective q := QuotientGroup.mk'_surjective Z
      have hsolq : Group.IsSolvable (N.map q) :=
        Group.isSolvable_of_surjective (q.subgroupMap_surjective N)
      have hne_q : N.map q ≠ ⊥ := by
        intro hb
        have hNZ : N ≤ Z := by
          rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hb
        exact hZlt.not_ge hNZ
      haveI : Nontrivial (N.map q) := (N.map q).nontrivial_iff_ne_bot.mpr hne_q
      have hlt_q := (Subgroup.map_subtype_lt_map_subtype (G' := N.map q)).mpr
        (Group.IsSolvable.commutator_lt_top_of_nontrivial (N.map q))
      rw [Subgroup.map_subtype_commutator, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype] at hlt_q
      have hcomm_eq : ⁅N.map q, N.map q⁆ = N.map q := by
        rw [← Subgroup.map_commutator]
        have hsup := congrArg (Subgroup.map q) heq
        rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff Z).mpr (by simp [q]), bot_sup_eq] at hsup
        exact hsup
      exact hlt_q.ne hcomm_eq
  exact ⟨N, Z, hNnorm, hZnorm, hNH, hZlt, hNcomm, ⟨n, hn⟩, hZH, hchief, hNder⟩

/-- Structure of `N` when `[Z, G] = 1` (Lemma 4.2 of Nikolov-Segal):
`N / Z` is elementary abelian of prime exponent `p`, `[N, N]` has exponent dividing `p`,
if `p ≠ 2` then `N^p = 1`, and if `p = 2` then `N^2 = [N, N]`. -/
lemma quasiminimal_exponent [Finite G] (N Z : Subgroup G) [N.Normal] [Z.Normal]
    (hZlt : Z < N) (hNcomm : ⁅N, (⊤ : Subgroup G)⁆ = N)
    (hZcent : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    (hchief : ∀ K : Subgroup G, K.Normal → Z ≤ K → K ≤ N → K = Z ∨ K = N)
    (hNder : ⁅N, N⁆ ≤ Z) :
    ∃ p : ℕ, p.Prime ∧
      (∀ x ∈ N, x ^ p ∈ Z) ∧
      (∀ x ∈ ⁅N, N⁆, x ^ p = 1) ∧
      (p ≠ 2 → ∀ x ∈ N, x ^ p = 1) ∧
      (p = 2 → (∀ x ∈ N, x ^ 2 ∈ ⁅N, N⁆) ∧
        ⁅N, N⁆ ≤ Subgroup.closure {y : G | ∃ x ∈ N, y = x ^ 2}) := by
  -- Pass to M = N.map (mk' Z) which is a finite nontrivial abelian minimal normal subgroup of G / Z
  let q := QuotientGroup.mk' Z
  have hq : Surjective q := QuotientGroup.mk'_surjective Z
  have hMne : N.map q ≠ ⊥ := by
    intro hb
    have hNZ : N ≤ Z := by rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hb
    exact hZlt.not_ge hNZ
  have hMcard : 1 < Nat.card (N.map q) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hMne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hMcard.ne'
  have hMab : ∀ a ∈ N.map q, ∀ b ∈ N.map q, a * b = b * a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hNder (Subgroup.commutator_mem_commutator hx hy))
  -- Subgroup of p-th powers in N.map q is normal in G / Z
  let powSub : Subgroup (G ⧸ Z) :=
    { carrier := {y | ∃ x ∈ N.map q, y = x ^ p}
      one_mem' := ⟨1, (N.map q).one_mem, one_pow p |>.symm⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, (N.map q).mul_mem hx hy, (Commute.mul_pow (hMab x hx y hy) p).symm⟩
      inv_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x⁻¹, (N.map q).inv_mem hx, (inv_pow x p).symm⟩ }
  haveI : powSub.Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    have hconj : g * x * g⁻¹ ∈ N.map q :=
      ((inferInstance : N.Normal).map q hq).conj_mem x hx g
    refine ⟨g * x * g⁻¹, hconj, ?_⟩
    rw [conj_pow]
  have hpow_le : powSub ≤ N.map q := by
    rintro _ ⟨x, hx, rfl⟩; exact (N.map q).pow_mem hx p
  have hpow_lt : powSub ≠ N.map q := by
    -- By Cauchy's theorem, N.map q has an element of order p, so x ↦ x^p on N.map q is not injective,
    -- hence (by finiteness) not surjective!
    haveI : Fact p.Prime := ⟨hp⟩
    letI : Fintype (N.map q) := Fintype.ofFinite _
    have hpdvd' : p ∣ Fintype.card (N.map q) := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hpdvd'
    intro heq
    let f : N.map q → N.map q := fun a => ⟨a.1 ^ p, (N.map q).pow_mem a.2 p⟩
    have hf_surj : Surjective f := by
      rintro ⟨y, hy⟩
      rw [← heq] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hf_inj : Injective f := Finite.injective_iff_surjective.mpr hf_surj
    have hfu : f u = f 1 := by
      apply Subtype.ext
      change (u : G ⧸ Z) ^ p = 1 ^ p
      rw [one_pow, ← Subgroup.coe_pow, ← hu, pow_orderOf_eq_one, Subgroup.coe_one]
    have hu1 : u = 1 := hf_inj hfu
    rw [hu1, orderOf_one] at hu
    exact hp.ne_one hu.symm
  -- Lift powSub back to G: Z ≤ powSub.comap q ≤ N and normal, ≠ N, so = Z!
  have hpow_bot : powSub = ⊥ := by
    let K := powSub.comap q
    have hKn : K.Normal := inferInstance
    have hZK : Z ≤ K := by
      intro z hz
      change q z ∈ powSub
      have hqz : q z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
      rw [hqz]
      exact powSub.one_mem
    have hKN : K ≤ N := by
      intro x hx
      have hx' : q x ∈ N.map q := hpow_le hx
      obtain ⟨y, hy, heq⟩ := hx'
      have hxy : y⁻¹ * x ∈ Z := by
        rw [← QuotientGroup.eq_one_iff]
        change q (y⁻¹ * x) = 1
        rw [map_mul, map_inv, heq, inv_mul_cancel]
      have : x = y * (y⁻¹ * x) := by group
      rw [this]
      exact N.mul_mem hy (hZlt.le hxy)
    rcases hchief K hKn hZK hKN with hKZ | hKN'
    · have hm : K.map q = ⊥ := by
        rw [hKZ]
        exact (Subgroup.map_eq_bot_iff Z).mpr (by simp [q])
      rwa [Subgroup.map_comap_eq_self_of_surjective hq powSub] at hm
    · exfalso
      apply hpow_lt
      have := congrArg (Subgroup.map q) hKN'
      rwa [Subgroup.map_comap_eq_self_of_surjective hq powSub] at this
  have hxpZ : ∀ x ∈ N, x ^ p ∈ Z := by
    intro x hx
    have hmem : q (x ^ p) ∈ powSub := ⟨q x, ⟨x, hx, rfl⟩, (map_pow q x p).symm⟩
    rw [hpow_bot, Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff _).mp hmem
  -- Now Z ≤ center G, so [N, N] ≤ Z ≤ center G
  have hZleC : Z ≤ Subgroup.center G :=
    Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hZcent
  have hcomm_cent (x y : G) (hx : x ∈ N) (hy : y ∈ N) : ⁅x, y⁆ ∈ Subgroup.center G :=
    hZleC (hNder (Subgroup.commutator_mem_commutator hx hy))
  have hcomm_mul_left (x y z : G) (hx : x ∈ N) (hy : y ∈ N) (hz : z ∈ N) :
      ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
    rw [comm_mul_right_eq]
    have hcz := Subgroup.mem_center_iff.mp (hcomm_cent y z hy hz) x
    have h1 : MulAut.conj x ⁅y, z⁆ = ⁅y, z⁆ := by
      change x * ⁅y, z⁆ * x⁻¹ = ⁅y, z⁆; rw [hcz]; group
    rw [h1, Subgroup.mem_center_iff.mp (hcomm_cent y z hy hz) ⁅x, z⁆]
  have hcomm_pow_left (x z : G) (hx : x ∈ N) (hz : z ∈ N) (k : ℕ) :
      ⁅x ^ k, z⁆ = ⁅x, z⁆ ^ k := by
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, pow_succ, hcomm_mul_left (x ^ k) x z (N.pow_mem hx k) hx hz, ihk]
  have hder_pow : ∀ x ∈ ⁅N, N⁆, x ^ p = 1 := by
    have hle : ⁅N, N⁆ ≤
        ({ carrier := {x | x ∈ Z ∧ x ^ p = 1}
           one_mem' := ⟨Z.one_mem, one_pow p⟩
           mul_mem' := by
             rintro a b ⟨haZ, hap⟩ ⟨hbZ, hbp⟩
             refine ⟨Z.mul_mem haZ hbZ, ?_⟩
             rw [Commute.mul_pow (Subgroup.mem_center_iff.mp (hZleC hbZ) a) p, hap, hbp, mul_one]
           inv_mem' := by
             rintro a ⟨haZ, hap⟩
             exact ⟨Z.inv_mem haZ, by rw [inv_pow, hap, inv_one]⟩ } : Subgroup G) := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      refine ⟨hNder (Subgroup.commutator_mem_commutator ha hb), ?_⟩
      rw [← hcomm_pow_left a b ha hb p]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp (hZleC (hxpZ a ha)) b).symm)
    exact fun x hx => (hle hx).2
  -- Class-2 power formula: (a * b)^k = a^k * b^k * [b, a]^(k*(k-1)/2) for a, b ∈ N!
  have hmul_pow_N (a b : G) (ha : a ∈ N) (hb : b ∈ N) (k : ℕ) :
      (a * b) ^ k = a ^ k * b ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
    induction k with
    | zero => simp
    | succ k ihk =>
      have hcomm_ab : b * a = ⁅b, a⁆ * (a * b) := by
        simp only [commutatorElement_def]; group
      have hba_cent : ∀ w, w * ⁅b, a⁆ = ⁅b, a⁆ * w :=
        Subgroup.mem_center_iff.mp (hcomm_cent b a hb ha)
      have hb_ak : b ^ k * a = ⁅b, a⁆ ^ k * (a * b ^ k) := by
        clear ihk
        induction k with
        | zero => simp
        | succ k ih =>
          calc b ^ (k + 1) * a = b ^ k * (b * a) := by rw [pow_succ]; group
            _ = b ^ k * (⁅b, a⁆ * (a * b)) := by rw [hcomm_ab]
            _ = (b ^ k * ⁅b, a⁆) * a * b := by group
            _ = (⁅b, a⁆ * b ^ k) * a * b := by rw [hba_cent (b ^ k)]
            _ = ⁅b, a⁆ * (b ^ k * a) * b := by group
            _ = ⁅b, a⁆ * (⁅b, a⁆ ^ k * (a * b ^ k)) * b := by rw [ih]
            _ = ⁅b, a⁆ ^ (k + 1) * (a * b ^ (k + 1)) := by rw [pow_succ', pow_succ]; group
      have hpow_cent : ∀ (r : ℕ) (w : G), w * ⁅b, a⁆ ^ r = ⁅b, a⁆ ^ r * w := fun r w =>
        Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem (hcomm_cent b a hb ha) r) w
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ k =>
          have h2 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [Nat.add_sub_cancel, h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      calc (a * b) ^ (k + 1) = (a * b) ^ k * (a * b) := pow_succ _ k
        _ = (a ^ k * b ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2)) * (a * b) := by rw [ihk]
        _ = a ^ k * b ^ k * (⁅b, a⁆ ^ (k * (k - 1) / 2) * (a * b)) := by group
        _ = a ^ k * b ^ k * ((a * b) * ⁅b, a⁆ ^ (k * (k - 1) / 2)) := by
            rw [← hpow_cent (k * (k - 1) / 2) (a * b)]
        _ = a ^ k * (b ^ k * a) * b * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by group
        _ = a ^ k * (⁅b, a⁆ ^ k * (a * b ^ k)) * b * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by rw [hb_ak]
        _ = (a ^ k * ⁅b, a⁆ ^ k) * a * b ^ (k + 1) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
            rw [pow_succ]; group
        _ = (⁅b, a⁆ ^ k * a ^ k) * a * b ^ (k + 1) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
            rw [hpow_cent k (a ^ k)]
        _ = (⁅b, a⁆ ^ k * (a ^ (k + 1) * b ^ (k + 1))) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
            rw [pow_succ]; group
        _ = ((a ^ (k + 1) * b ^ (k + 1)) * ⁅b, a⁆ ^ k) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
            rw [← hpow_cent k (a ^ (k + 1) * b ^ (k + 1))]
        _ = a ^ (k + 1) * b ^ (k + 1) * ⁅b, a⁆ ^ (k + k * (k - 1) / 2) := by
            rw [mul_assoc, ← pow_add]
        _ = a ^ (k + 1) * b ^ (k + 1) * ⁅b, a⁆ ^ ((k + 1) * (k + 1 - 1) / 2) := by
            rw [Nat.add_sub_cancel, htri, add_comm k (k * (k - 1) / 2)]
  refine ⟨p, hp, hxpZ, hder_pow, ?_, ?_⟩
  · -- p ≠ 2: x ↦ x^p is a homomorphism N → Z killing [N, G] = N
    intro hp2
    have hpdvd_tri : p ∣ p * (p - 1) / 2 := by
      have hodd : Odd p := hp.odd_of_ne_two hp2
      obtain ⟨m, rfl⟩ := hodd
      have : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
        rw [Nat.add_sub_cancel, mul_comm 2 m, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      rw [this]
      exact dvd_mul_right _ _
    have hmul_p (a b : G) (ha : a ∈ N) (hb : b ∈ N) : (a * b) ^ p = a ^ p * b ^ p := by
      rw [hmul_pow_N a b ha hb p]
      obtain ⟨t, ht⟩ := hpdvd_tri
      rw [ht, pow_mul, hder_pow ⁅b, a⁆ (Subgroup.commutator_mem_commutator hb ha), one_pow, mul_one]
    let K : Subgroup G :=
      { carrier := {x | x ∈ N ∧ x ^ p = 1}
        one_mem' := ⟨N.one_mem, one_pow p⟩
        mul_mem' := by
          rintro a b ⟨ha, hap⟩ ⟨hb, hbp⟩
          exact ⟨N.mul_mem ha hb, by rw [hmul_p a b ha hb, hap, hbp, mul_one]⟩
        inv_mem' := by
          rintro a ⟨ha, hap⟩
          exact ⟨N.inv_mem ha, by rw [inv_pow, hap, inv_one]⟩ }
    have hN_le_K : N ≤ K := by
      rw [← hNcomm, Subgroup.commutator_le]
      intro a ha g _
      refine ⟨Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top g)), ?_⟩
      have hga : g * a⁻¹ * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem a⁻¹ (N.inv_mem ha) g
      have hce : ⁅a, g⁆ = a * (g * a⁻¹ * g⁻¹) := by simp only [commutatorElement_def]; group
      rw [hce, hmul_p a (g * a⁻¹ * g⁻¹) ha hga, conj_pow, inv_pow]
      have hc := Subgroup.mem_center_iff.mp (hZleC (hxpZ a ha)) g
      have hgi : g * (a ^ p)⁻¹ * g⁻¹ = (a ^ p)⁻¹ := by
        have hci := Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem (hZleC (hxpZ a ha))) g
        rw [hci]; group
      rw [hgi, mul_inv_cancel]
    exact fun x hx => (hN_le_K hx).2
  · -- p = 2: x^2 ∈ [N, N] for all x ∈ N, and [N, N] ≤ closure {x^2 | x ∈ N}
    intro hp2
    subst hp2
    constructor
    · -- In G / [N, N], x ↦ x^2 on N is a homomorphism killing [N, G] = N!
      let D := ⁅N, N⁆
      let qD := QuotientGroup.mk' D
      have hmul_2 (a b : G) (ha : a ∈ N) (hb : b ∈ N) :
          qD ((a * b) ^ 2) = qD (a ^ 2) * qD (b ^ 2) := by
        rw [hmul_pow_N a b ha hb 2]
        have h1 : 2 * (2 - 1) / 2 = 1 := rfl
        have hba : qD ⁅b, a⁆ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator hb ha)
        rw [h1, pow_one, map_mul, map_mul, hba, mul_one]
      let K : Subgroup G :=
        { carrier := {x | x ∈ N ∧ x ^ 2 ∈ D}
          one_mem' := ⟨N.one_mem, by simp [D.one_mem]⟩
          mul_mem' := by
            rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
            refine ⟨N.mul_mem ha hb, ?_⟩
            rw [← QuotientGroup.eq_one_iff]
            change qD ((a * b) ^ 2) = 1
            have hqa : qD (a ^ 2) = 1 := (QuotientGroup.eq_one_iff _).mpr ha2
            have hqb : qD (b ^ 2) = 1 := (QuotientGroup.eq_one_iff _).mpr hb2
            rw [hmul_2 a b ha hb, hqa, hqb, mul_one]
          inv_mem' := by
            rintro a ⟨ha, ha2⟩
            exact ⟨N.inv_mem ha, by rw [inv_pow]; exact D.inv_mem ha2⟩ }
      have hN_le_K : N ≤ K := by
        rw [← hNcomm, Subgroup.commutator_le]
        intro a ha g _
        refine ⟨Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top g)), ?_⟩
        have hga : g * a⁻¹ * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem a⁻¹ (N.inv_mem ha) g
        have hce : ⁅a, g⁆ = a * (g * a⁻¹ * g⁻¹) := by simp only [commutatorElement_def]; group
        rw [hce, ← QuotientGroup.eq_one_iff]
        change qD ((a * (g * a⁻¹ * g⁻¹)) ^ 2) = 1
        rw [hmul_2 a (g * a⁻¹ * g⁻¹) ha hga, conj_pow, inv_pow]
        have hci := Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem (hZleC (hxpZ a ha))) g
        have hgi : g * (a ^ 2)⁻¹ * g⁻¹ = (a ^ 2)⁻¹ := by rw [hci]; group
        rw [hgi, ← map_mul, mul_inv_cancel, map_one]
      exact fun x hx => (hN_le_K hx).2
    · -- [N, N] ≤ closure {x^2 | x ∈ N}: [a, b] = a * b * a⁻¹ * b⁻¹ = a^2 * (a⁻¹ * b)^2 * b⁻²!
      let S := Subgroup.closure {y : G | ∃ x ∈ N, y = x ^ 2}
      rw [Subgroup.commutator_le]
      intro a ha b hb
      have h1 : a ^ 2 ∈ S := Subgroup.subset_closure ⟨a, ha, rfl⟩
      have h2 : (a⁻¹ * b) ^ 2 ∈ S := Subgroup.subset_closure ⟨a⁻¹ * b, N.mul_mem (N.inv_mem ha) hb, rfl⟩
      have h3 : (b ^ 2)⁻¹ ∈ S := S.inv_mem (Subgroup.subset_closure ⟨b, hb, rfl⟩)
      have hid : ⁅a, b⁆ = a ^ 2 * (a⁻¹ * b) ^ 2 * (b ^ 2)⁻¹ := by
        simp only [commutatorElement_def, sq]
        group
      rw [hid]
      exact S.mul_mem (S.mul_mem h1 h2) h3

end QuasiMinimal

end NSSoluble

end Part1

section Part2

open Function Subgroup
open scoped commutatorElement

namespace NSSoluble

section AbelianLifting

variable {G : Type*} [Group G]

/-- Centralizer of `y` inside a subgroup `N`. -/
def centralizerIn (N : Subgroup G) (y : G) : Subgroup N :=
  (Subgroup.centralizer ({y} : Set G)).subgroupOf N

lemma mem_centralizerIn {N : Subgroup G} {y : G} {x : N} :
    x ∈ centralizerIn N y ↔ y * (x : G) = (x : G) * y := by
  simp [centralizerIn, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]

lemma card_centralizerIn_conj [Finite G] (N : Subgroup G) [N.Normal] (x y : G) :
    Nat.card (centralizerIn N (MulAut.conj x y)) = Nat.card (centralizerIn N y) := by
  let e : centralizerIn N y ≃ centralizerIn N (MulAut.conj x y) :=
    { toFun := fun a => ⟨⟨MulAut.conj x (a.1 : G),
        (inferInstance : N.Normal).conj_mem _ a.1.2 x⟩, by
        rw [mem_centralizerIn]
        have h := mem_centralizerIn.mp a.2
        change (x * y * x⁻¹) * (x * (a.1 : G) * x⁻¹) = (x * (a.1 : G) * x⁻¹) * (x * y * x⁻¹)
        calc (x * y * x⁻¹) * (x * (a.1 : G) * x⁻¹)
            = x * (y * (a.1 : G)) * x⁻¹ := by group
          _ = x * ((a.1 : G) * y) * x⁻¹ := by rw [h]
          _ = (x * (a.1 : G) * x⁻¹) * (x * y * x⁻¹) := by group⟩
      invFun := fun b => ⟨⟨MulAut.conj x⁻¹ (b.1 : G),
        (inferInstance : N.Normal).conj_mem _ b.1.2 x⁻¹⟩, by
        rw [mem_centralizerIn]
        have h := mem_centralizerIn.mp b.2
        change (x * y * x⁻¹) * (b.1 : G) = (b.1 : G) * (x * y * x⁻¹) at h
        change y * (x⁻¹ * (b.1 : G) * x⁻¹⁻¹) = (x⁻¹ * (b.1 : G) * x⁻¹⁻¹) * y
        have h' : x⁻¹ * ((x * y * x⁻¹) * (b.1 : G)) * x =
            x⁻¹ * ((b.1 : G) * (x * y * x⁻¹)) * x := by rw [h]
        calc y * (x⁻¹ * (b.1 : G) * x⁻¹⁻¹)
            = x⁻¹ * ((x * y * x⁻¹) * (b.1 : G)) * x := by group
          _ = x⁻¹ * ((b.1 : G) * (x * y * x⁻¹)) * x := h'
          _ = (x⁻¹ * (b.1 : G) * x⁻¹⁻¹) * y := by group⟩
      left_inv := fun a => Subtype.ext (Subtype.ext (by change x⁻¹ * (x * (a.1 : G) * x⁻¹) * x⁻¹⁻¹ = _; group))
      right_inv := fun b => Subtype.ext (Subtype.ext (by change x * (x⁻¹ * (b.1 : G) * x⁻¹⁻¹) * x⁻¹ = _; group)) }
  exact Nat.card_congr e.symm

/-- Pigeonhole fixed-space bound: if `N ◁ G = ⟨g_0, ..., g_{d-1}⟩` is nontrivial and
`N ⊓ Z(G) = ⊥`, then some generator `g i` satisfies `|C_N(g i)|^d * |N| ≤ |N|^d`. -/
lemma exists_small_centralizer [Finite G] (N : Subgroup G)
    (hNne : N ≠ ⊥) (hZ : N ⊓ Subgroup.center G = ⊥)
    {d : ℕ} (hd : 0 < d) (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∃ i : Fin d, Nat.card (centralizerIn N (g i)) ^ d * Nat.card N ≤ Nat.card N ^ d := by
  classical
  let φ : N → ∀ i : Fin d, N ⧸ centralizerIn N (g i) :=
    fun x i => QuotientGroup.mk x
  have hinj : Injective φ := by
    intro a b hab
    have hcomm : ∀ i : Fin d, g i * ((a⁻¹ * b : N) : G) = ((a⁻¹ * b : N) : G) * g i := by
      intro i
      have hi : (QuotientGroup.mk a : N ⧸ centralizerIn N (g i)) = QuotientGroup.mk b :=
        congrFun hab i
      exact mem_centralizerIn.mp (QuotientGroup.eq.mp hi)
    have hcent : ((a⁻¹ * b : N) : G) ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro z
      have hz : z ∈ Subgroup.closure (Set.range g) := hg.symm ▸ Subgroup.mem_top z
      induction hz using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact hcomm i
      | one => simp
      | mul x y _ _ ihx ihy =>
        calc x * y * ((a⁻¹ * b : N) : G) = x * (y * ((a⁻¹ * b : N) : G)) := by group
          _ = x * (((a⁻¹ * b : N) : G) * y) := by rw [ihy]
          _ = (x * ((a⁻¹ * b : N) : G)) * y := by group
          _ = (((a⁻¹ * b : N) : G) * x) * y := by rw [ihx]
          _ = ((a⁻¹ * b : N) : G) * (x * y) := by group
      | inv x _ ihx =>
        have h : x⁻¹ * (x * ((a⁻¹ * b : N) : G)) * x⁻¹ =
            x⁻¹ * (((a⁻¹ * b : N) : G) * x) * x⁻¹ := by rw [ihx]
        calc x⁻¹ * ((a⁻¹ * b : N) : G)
            = x⁻¹ * (((a⁻¹ * b : N) : G) * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * ((a⁻¹ * b : N) : G)) * x⁻¹ := h.symm
          _ = ((a⁻¹ * b : N) : G) * x⁻¹ := by group
    have hbot : ((a⁻¹ * b : N) : G) ∈ (⊥ : Subgroup G) :=
      hZ ▸ (⟨(a⁻¹ * b).2, hcent⟩ : ((a⁻¹ * b : N) : G) ∈ N ⊓ Subgroup.center G)
    rw [Subgroup.mem_bot] at hbot
    exact inv_mul_eq_one.mp (Subtype.ext hbot)
  have hcard_le : Nat.card N ≤ ∏ i : Fin d, Nat.card (N ⧸ centralizerIn N (g i)) := by
    calc Nat.card N ≤ Nat.card (∀ i : Fin d, N ⧸ centralizerIn N (g i)) :=
          Nat.card_le_card_of_injective φ hinj
      _ = ∏ i : Fin d, Nat.card (N ⧸ centralizerIn N (g i)) := Nat.card_pi
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun j => Nat.card (N ⧸ centralizerIn N (g j))) hne
  have hprod_le : ∏ j : Fin d, Nat.card (N ⧸ centralizerIn N (g j)) ≤
      Nat.card (N ⧸ centralizerIn N (g i)) ^ d := by
    calc ∏ j : Fin d, Nat.card (N ⧸ centralizerIn N (g j))
        ≤ ∏ _j : Fin d, Nat.card (N ⧸ centralizerIn N (g i)) :=
          Finset.prod_le_prod' fun j _ => hi_max j (Finset.mem_univ j)
      _ = Nat.card (N ⧸ centralizerIn N (g i)) ^ d := by simp
  have hpow : Nat.card N ≤ Nat.card (N ⧸ centralizerIn N (g i)) ^ d :=
    hcard_le.trans hprod_le
  have hlag : Nat.card N =
      Nat.card (N ⧸ centralizerIn N (g i)) * Nat.card (centralizerIn N (g i)) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup (centralizerIn N (g i))
  refine ⟨i, ?_⟩
  have hmul := Nat.mul_le_mul_left (Nat.card (centralizerIn N (g i)) ^ d) hpow
  have hlhs : Nat.card (centralizerIn N (g i)) ^ d * Nat.card (N ⧸ centralizerIn N (g i)) ^ d =
      Nat.card N ^ d := by
    rw [← mul_pow, mul_comm, ← hlag]
  exact hmul.trans_eq hlhs

/-- Number of complements to a normal subgroup `N` in a `d`-generated group is at most `|N|^d`. -/
lemma card_complements_le [Finite G] (N : Subgroup G) [N.Normal]
    {d : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ({M : Subgroup G | N ⊔ M = ⊤ ∧ N ⊓ M = ⊥} : Set (Subgroup G)).ncard ≤ Nat.card N ^ d := by
  classical
  let Comps : Set (Subgroup G) := {M : Subgroup G | N ⊔ M = ⊤ ∧ N ⊓ M = ⊥}
  have hpick : ∀ M : Comps, ∀ i : Fin d, ∃ n : N, (n : G) * g i ∈ M.1 := by
    intro M i
    obtain ⟨a, ha, m, hm, heq⟩ := Subgroup.mem_sup_of_normal_left.mp
      (show g i ∈ N ⊔ M.1 by rw [M.2.1]; trivial)
    refine ⟨⟨a⁻¹, N.inv_mem ha⟩, ?_⟩
    have : a⁻¹ * g i = m := by rw [← heq]; group
    simpa [this] using hm
  choose t ht using hpick
  have hinj : Injective t := by
    intro M₁ M₂ hEq
    have hsub : ∀ (A B : Comps), (∀ i, (t A i : G) * g i ∈ A.1 ⊓ B.1) → A.1 ≤ B.1 := by
      intro A B hAB
      have hcov : N ⊔ (A.1 ⊓ B.1) = ⊤ := by
        apply top_unique
        rw [← hg, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        have hn : ((t A i : G))⁻¹ ∈ N ⊔ (A.1 ⊓ B.1) :=
          Subgroup.mem_sup_left (N.inv_mem (t A i).2)
        have hm : (t A i : G) * g i ∈ N ⊔ (A.1 ⊓ B.1) := Subgroup.mem_sup_right (hAB i)
        simpa using (N ⊔ (A.1 ⊓ B.1)).mul_mem hn hm
      intro x hxA
      obtain ⟨a, ha, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
        (show x ∈ N ⊔ (A.1 ⊓ B.1) by rw [hcov]; trivial)
      have haA : a ∈ A.1 := (A.1.mul_mem_cancel_right hw.1).mp hxA
      have haBot : a ∈ (⊥ : Subgroup G) := A.2.2 ▸ (⟨ha, haA⟩ : a ∈ N ⊓ A.1)
      rw [Subgroup.mem_bot] at haBot
      simpa [haBot] using hw.2
    apply Subtype.ext
    apply le_antisymm
    · exact hsub M₁ M₂ fun i => ⟨ht M₁ i, by rw [hEq]; exact ht M₂ i⟩
    · exact hsub M₂ M₁ fun i => ⟨ht M₂ i, by rw [← hEq]; exact ht M₁ i⟩
  rw [← Nat.card_coe_set_eq]
  calc Nat.card Comps ≤ Nat.card (Fin d → N) := Nat.card_le_card_of_injective t hinj
    _ = Nat.card N ^ d := by simp [Nat.card_fun]

/-- Proposition 5.1(i) of Nikolov-Segal (pure `ℕ` form):
For an abelian minimal normal subgroup `N ◁ G` (with `G` `d`-generated),
if `N ⊔ ⟨y_0, ..., y_{m-1}⟩ = ⊤` and at least `k` indices `j` satisfy
`|C_N(y_j)|^d * |N| ≤ |N|^d`, then the set `Bad` of tuples `a : Fin m → N` with
`⟨conj (a j) (y j)⟩ ≠ ⊤` satisfies `|Bad|^d * |N|^k ≤ |N|^(m*d + d*d)`. -/
lemma abelian_lifting_bound [Finite G] (N : Subgroup G) [N.Normal]
    (hNab : ⁅N, N⁆ = ⊥)
    (hNmin : N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    {d m k : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (y : Fin m → G) (hy : N ⊔ Subgroup.closure (Set.range y) = ⊤)
    (J : Finset (Fin m)) (hJk : k ≤ J.card)
    (hJ : ∀ j ∈ J, Nat.card (centralizerIn N (y j)) ^ d * Nat.card N ≤ Nat.card N ^ d) :
    ({a : Fin m → N | Subgroup.closure (Set.range fun j => MulAut.conj (a j : G) (y j)) ≠ ⊤} :
      Set (Fin m → N)).ncard ^ d * Nat.card N ^ k ≤ Nat.card N ^ (m * d + d * d) := by
  classical
  let Bad : Set (Fin m → N) :=
    {a | Subgroup.closure (Set.range fun j => MulAut.conj (a j : G) (y j)) ≠ ⊤}
  let Comps : Set (Subgroup G) := {M : Subgroup G | N ⊔ M = ⊤ ∧ N ⊓ M = ⊥}
  let Hit (M : Subgroup G) : Set (Fin m → N) :=
    {a | ∀ j : Fin m, MulAut.conj (a j : G) (y j) ∈ M}
  -- Every `a ∈ Bad` lies in `Hit M` for some complement `M ∈ Comps`
  have hBad_sub : Bad ⊆ ⋃ M ∈ Comps, Hit M := by
    intro a ha
    let Y := Subgroup.closure (Set.range fun j => MulAut.conj (a j : G) (y j))
    have hYne : Y ≠ ⊤ := ha
    have hNY : N ⊔ Y = ⊤ := by
      apply top_unique
      rw [← hy]
      refine sup_le le_sup_left ?_
      rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      have h1 : MulAut.conj (a j : G) (y j) ∈ N ⊔ Y :=
        Subgroup.mem_sup_right (Subgroup.subset_closure ⟨j, rfl⟩)
      have ha1 : (a j : G) ∈ N ⊔ Y := Subgroup.mem_sup_left (a j).2
      have h2 : (a j : G)⁻¹ * ((a j : G) * y j * (a j : G)⁻¹) * (a j : G) = y j := by group
      rw [← h2]
      exact (N ⊔ Y).mul_mem ((N ⊔ Y).mul_mem ((N ⊔ Y).inv_mem ha1) h1) ha1
    -- Pick a maximal proper subgroup M containing Y
    haveI : Finite (Subgroup G) :=
      Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
    let props : Set (Subgroup G) := {M : Subgroup G | Y ≤ M ∧ M ≠ ⊤}
    have hprops_fin : props.Finite := Set.toFinite props
    obtain ⟨M, ⟨hYM, hMne⟩, _⟩ := hprops_fin.exists_maximal ⟨Y, le_rfl, hYne⟩
    have hNM : N ⊔ M = ⊤ := top_unique (hNY ▸ sup_le_sup_left hYM N)
    have hNM_disj : N ⊓ M = ⊥ := by
      haveI : (N ⊓ M).Normal := by
        apply Subgroup.normalizer_eq_top_iff.mp
        apply top_unique
        rw [← hNM]
        refine sup_le ?_ ?_
        · refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
          intro n hn
          rw [Subgroup.mem_centralizer_iff]
          intro x hx
          exact commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (hNab ▸ Subgroup.commutator_mem_commutator hx.1 hn))
        · intro m hm
          rw [Subgroup.mem_normalizer_iff]
          intro x
          change x ∈ N ∧ x ∈ M ↔ m * x * m⁻¹ ∈ N ∧ m * x * m⁻¹ ∈ M
          exact and_congr (Subgroup.mem_normalizer_iff.mp
            (Subgroup.le_normalizer_of_normal (H := N) hm) x)
            (Subgroup.mem_normalizer_iff.mp (M.le_normalizer hm) x)
      rcases hNmin.2 (N ⊓ M) inferInstance inf_le_left with hbot | heq
      · exact hbot
      · exfalso
        have hNleM : N ≤ M := heq ▸ inf_le_right
        exact hMne ((sup_eq_right.mpr hNleM).symm.trans hNM)
    refine Set.mem_iUnion₂.mpr ⟨M, ⟨hNM, hNM_disj⟩, fun j => ?_⟩
    exact hYM (Subgroup.subset_closure ⟨j, rfl⟩)
  -- For each M ∈ Comps, bound (Hit M).ncard ^ d * |N|^k ≤ |N|^(m*d)
  have hHit_bound : ∀ M ∈ Comps, (Hit M).ncard ^ d * Nat.card N ^ k ≤ Nat.card N ^ (m * d) := by
    intro M hM
    let S (j : Fin m) : Set N := {a : N | MulAut.conj (a : G) (y j) ∈ M}
    have hS_le : ∀ j : Fin m, (S j).ncard ≤ Nat.card (centralizerIn N (y j)) := by
      intro j
      by_cases hne : (S j).Nonempty
      · obtain ⟨b, hb⟩ := hne
        let f : S j → centralizerIn N (y j) := fun a => ⟨b⁻¹ * a.1, by
          rw [mem_centralizerIn]
          have haM : MulAut.conj (a.1 : G) (y j) ∈ M := a.2
          have hbM : MulAut.conj (b : G) (y j) ∈ M := hb
          have hMmem : MulAut.conj (a.1 : G) (y j) * (MulAut.conj (b : G) (y j))⁻¹ ∈ M :=
            M.mul_mem haM (M.inv_mem hbM)
          have hNmem : MulAut.conj (a.1 : G) (y j) * (MulAut.conj (b : G) (y j))⁻¹ ∈ N := by
            have hc := (inferInstance : N.Normal).conj_mem ((a.1 : G)⁻¹ * (b : G))
              (N.mul_mem (N.inv_mem a.1.2) b.2) (y j)
            have hm := N.mul_mem (N.mul_mem a.1.2 hc) (N.inv_mem b.2)
            convert hm using 1
            change ((a.1 : G) * y j * (a.1 : G)⁻¹) * ((b : G) * y j * (b : G)⁻¹)⁻¹ =
              (a.1 : G) * (y j * ((a.1 : G)⁻¹ * (b : G)) * (y j)⁻¹) * (b : G)⁻¹
            group
          have h1 : MulAut.conj (a.1 : G) (y j) * (MulAut.conj (b : G) (y j))⁻¹ = 1 :=
            Subgroup.mem_bot.mp (hM.2 ▸ (⟨hNmem, hMmem⟩ : _ ∈ N ⊓ M))
          have heq : (a.1 : G) * y j * (a.1 : G)⁻¹ = (b : G) * y j * (b : G)⁻¹ :=
            mul_inv_eq_one.mp h1
          change y j * ((b : G)⁻¹ * (a.1 : G)) = ((b : G)⁻¹ * (a.1 : G)) * y j
          have h2 : (b : G)⁻¹ * ((a.1 : G) * y j * (a.1 : G)⁻¹) * (a.1 : G) =
              (b : G)⁻¹ * ((b : G) * y j * (b : G)⁻¹) * (a.1 : G) := by rw [heq]
          calc y j * ((b : G)⁻¹ * (a.1 : G))
              = (b : G)⁻¹ * ((b : G) * y j * (b : G)⁻¹) * (a.1 : G) := by group
            _ = (b : G)⁻¹ * ((a.1 : G) * y j * (a.1 : G)⁻¹) * (a.1 : G) := h2.symm
            _ = ((b : G)⁻¹ * (a.1 : G)) * y j := by group⟩
        have hfinj : Injective f := by
          intro x₁ x₂ hx
          have hval : b⁻¹ * x₁.1 = b⁻¹ * x₂.1 := congrArg Subtype.val hx
          exact Subtype.ext (mul_left_cancel hval)
        rw [← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective f hfinj
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
        exact Nat.zero_le _
    have hHit_eq : Hit M = Set.univ.pi S := by
      ext a; simp [Hit, S]
    have hHit_card : (Hit M).ncard = ∏ j : Fin m, (S j).ncard := by
      rw [hHit_eq, ← Nat.card_coe_set_eq]
      let e : (Set.univ.pi S) ≃ ∀ j : Fin m, S j :=
        { toFun := fun a j => ⟨a.1 j, a.2 j (Set.mem_univ j)⟩
          invFun := fun f => ⟨fun j => (f j).1, fun j _ => (f j).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_pi]
      rfl
    have hS_le_N : ∀ j : Fin m, (S j).ncard ≤ Nat.card N := fun j => by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hpow_le : (Hit M).ncard ^ d * Nat.card N ^ J.card ≤ Nat.card N ^ (m * d) := by
      rw [hHit_card, ← Finset.prod_pow, ← Finset.prod_mul_prod_compl J]
      have hJprod : (∏ j ∈ J, (S j).ncard ^ d) * Nat.card N ^ J.card ≤
          ∏ _j ∈ J, Nat.card N ^ d := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod'
        intro j hj
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hS_le j) d)).trans (hJ j hj)
      have hCprod : ∏ j ∈ Jᶜ, (S j).ncard ^ d ≤ ∏ _j ∈ Jᶜ, Nat.card N ^ d :=
        Finset.prod_le_prod' fun j _ => Nat.pow_le_pow_left (hS_le_N j) d
      calc (∏ j ∈ J, (S j).ncard ^ d) * (∏ j ∈ Jᶜ, (S j).ncard ^ d) * Nat.card N ^ J.card
          = ((∏ j ∈ J, (S j).ncard ^ d) * Nat.card N ^ J.card) *
              (∏ j ∈ Jᶜ, (S j).ncard ^ d) := by ring
        _ ≤ (∏ _j ∈ J, Nat.card N ^ d) * (∏ _j ∈ Jᶜ, Nat.card N ^ d) :=
            Nat.mul_le_mul hJprod hCprod
        _ = ∏ _j : Fin m, Nat.card N ^ d := Finset.prod_mul_prod_compl J _
        _ = Nat.card N ^ (m * d) := by simp [pow_mul, mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos hJk)).trans hpow_le
  -- Combine via union bound over Comps
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have hComps_fin : Comps.Finite := Set.toFinite Comps
  let compsFin : Finset (Subgroup G) := hComps_fin.toFinset
  have hmem_cf : ∀ M, M ∈ compsFin ↔ M ∈ Comps := fun M => hComps_fin.mem_toFinset
  have hComps_card : compsFin.card = Comps.ncard := by
    rw [Set.ncard_eq_toFinset_card Comps hComps_fin]
  change Bad.ncard ^ d * Nat.card N ^ k ≤ Nat.card N ^ (m * d + d * d)
  by_cases hne : compsFin.Nonempty
  · obtain ⟨M0, hM0_mem, hM0_max⟩ := Finset.exists_max_image compsFin (fun M => (Hit M).ncard) hne
    have hBad_le : Bad.ncard ≤ compsFin.card * (Hit M0).ncard := by
      have hsub2 : Bad ⊆ ⋃ M ∈ (compsFin : Set (Subgroup G)), Hit M := by
        intro a ha
        obtain ⟨M, hM, hMa⟩ := Set.mem_iUnion₂.mp (hBad_sub ha)
        exact Set.mem_iUnion₂.mpr ⟨M, (hmem_cf M).mpr hM, hMa⟩
      calc Bad.ncard ≤ (⋃ M ∈ (compsFin : Set (Subgroup G)), Hit M).ncard :=
            Set.ncard_le_ncard hsub2 (Set.toFinite _)
        _ ≤ ∑ M ∈ compsFin, (Hit M).ncard := by
            induction compsFin using Finset.induction_on with
            | empty => simp
            | @insert M s hMs ih =>
              rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hMs]
              exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
        _ ≤ ∑ _M ∈ compsFin, (Hit M0).ncard :=
            Finset.sum_le_sum fun M hM => hM0_max M hM
        _ = compsFin.card * (Hit M0).ncard := by simp
    have hC_le : compsFin.card ≤ Nat.card N ^ d := by
      rw [hComps_card]
      exact card_complements_le N g hg
    have hM0_in : M0 ∈ Comps := (hmem_cf M0).mp hM0_mem
    calc Bad.ncard ^ d * Nat.card N ^ k
        ≤ (compsFin.card * (Hit M0).ncard) ^ d * Nat.card N ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBad_le d)
      _ = compsFin.card ^ d * ((Hit M0).ncard ^ d * Nat.card N ^ k) := by rw [mul_pow, mul_assoc]
      _ ≤ (Nat.card N ^ d) ^ d * Nat.card N ^ (m * d) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hC_le d) (hHit_bound M0 hM0_in)
      _ = Nat.card N ^ (m * d + d * d) := by rw [← pow_mul, ← pow_add, add_comm]
  · have hBad_empty : Bad = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨M, hM, _⟩ := Set.mem_iUnion₂.mp (hBad_sub ha)
      exact hne ⟨M, (hmem_cf M).mpr hM⟩
    rw [hBad_empty, Set.ncard_empty]
    cases d with
    | zero =>
      exfalso
      have hGtriv : (⊥ : Subgroup G) = ⊤ := by
        rw [← hg, Set.range_eq_empty, Subgroup.closure_empty]
      apply hNmin.1
      exact le_antisymm (hGtriv.symm ▸ le_top) bot_le
    | succ d => simp

end AbelianLifting

end NSSoluble

end Part2

section Part3

open Function

namespace NSSoluble

section QuadraticFields

variable {k U : Type*} [Field k] [Finite k] [AddCommGroup U] [Module k U] [Finite U]

/-- On a finite field of characteristic 2, squaring is bijective. -/
lemma sq_surjective_of_char_two (h2 : ∀ x : k, x + x = 0) :
    Surjective (fun x : k => x ^ 2) := by
  apply Finite.injective_iff_surjective.mp
  intro a b hab
  dsimp only at hab
  have hsub : (a - b) ^ 2 = 0 := by
    have h1 : (a - b) ^ 2 = a ^ 2 - (a * b + a * b) + b ^ 2 := by ring
    rw [h1, h2 (a * b), sub_zero, hab]
    exact h2 (b ^ 2)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)

/-- On a finite field of odd characteristic, squares form strictly more than half the field. -/
lemma two_mul_card_squares_gt (h2 : (2 : k) ≠ 0) :
    Nat.card k < 2 * ({y : k | ∃ x : k, y = x ^ 2} : Set k).ncard := by
  classical
  let Sq : Set k := {y : k | ∃ x : k, y = x ^ 2}
  let SqPos : Set k := {y : k | y ≠ 0 ∧ ∃ x : k, y = x ^ 2}
  let NonZero : Set k := {x : k | x ≠ 0}
  -- Fiber of x ↦ x^2 over each y ∈ SqPos has size ≤ 2
  have hfib : ∀ y ∈ SqPos, ({x : k | x ^ 2 = y} : Set k).ncard ≤ 2 := by
    rintro y ⟨_, x0, rfl⟩
    have hsub : {x : k | x ^ 2 = x0 ^ 2} ⊆ ({x0, -x0} : Set k) := by
      intro x hx
      have h : (x - x0) * (x + x0) = 0 := by
        calc (x - x0) * (x + x0) = x ^ 2 - x0 ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr hx
      rcases mul_eq_zero.mp h with h1 | h2'
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
    calc ({x : k | x ^ 2 = x0 ^ 2} : Set k).ncard
        ≤ ({x0, -x0} : Set k).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
        calc ({x0, -x0} : Set k).ncard
            ≤ ({x0} : Set k).ncard + ({-x0} : Set k).ncard := Set.ncard_union_le _ _
          _ = 2 := by simp
  let sqFin : Finset k := (Set.toFinite SqPos).toFinset
  have hcov : NonZero ⊆ ⋃ y ∈ (sqFin : Set k), {x : k | x ^ 2 = y} := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x ^ 2, ?_, rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨pow_ne_zero 2 hx, x, rfl⟩
  have hNZ_le : NonZero.ncard ≤ 2 * SqPos.ncard := by
    calc NonZero.ncard ≤ (⋃ y ∈ (sqFin : Set k), {x : k | x ^ 2 = y}).ncard :=
          Set.ncard_le_ncard hcov (Set.toFinite _)
      _ ≤ ∑ y ∈ sqFin, ({x : k | x ^ 2 = y} : Set k).ncard := by
          induction sqFin using Finset.induction_on with
          | empty => simp
          | @insert y s hys ih =>
            rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hys]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ _y ∈ sqFin, 2 :=
          Finset.sum_le_sum fun y hy => hfib y ((Set.Finite.mem_toFinset _).mp hy)
      _ = sqFin.card * 2 := by simp
      _ = 2 * SqPos.ncard := by
          rw [mul_comm, Set.ncard_eq_toFinset_card SqPos (Set.toFinite SqPos)]
  have hNZ_card : NonZero.ncard + 1 = Nat.card k := by
    have hunion : NonZero ∪ ({0} : Set k) = Set.univ := by
      ext x; simp [NonZero, em]
    have hdisj : Disjoint NonZero ({0} : Set k) := by
      rw [Set.disjoint_singleton_right]; simp [NonZero]
    have := Set.ncard_union_eq hdisj (Set.toFinite NonZero) (Set.finite_singleton 0)
    rw [hunion, Set.ncard_singleton, Set.ncard_univ] at this
    exact this.symm
  have hSq_card : SqPos.ncard + 1 = Sq.ncard := by
    have hunion : SqPos ∪ ({0} : Set k) = Sq := by
      ext y
      simp only [Set.mem_union, Set.mem_singleton_iff, SqPos, Sq, Set.mem_setOf_eq]
      constructor
      · rintro (⟨_, x, rfl⟩ | rfl)
        · exact ⟨x, rfl⟩
        · exact ⟨0, by simp⟩
      · rintro ⟨x, rfl⟩
        by_cases h : x ^ 2 = 0
        · exact Or.inr h
        · exact Or.inl ⟨h, x, rfl⟩
    have hdisj : Disjoint SqPos ({0} : Set k) := by
      rw [Set.disjoint_singleton_right]; simp [SqPos]
    have := Set.ncard_union_eq hdisj (Set.toFinite SqPos) (Set.finite_singleton 0)
    rw [hunion, Set.ncard_singleton] at this
    exact this.symm
  change Nat.card k < 2 * Sq.ncard
  omega

/-- Pigeonhole sumset intersection on a finite abelian group:
if `2 * |A| > |k|` and `2 * |B| > |k|`, then `A + B = univ`. -/
lemma exists_add_of_two_mul_ncard_gt {A B : Set k}
    (hA : Nat.card k < 2 * A.ncard) (hB : Nat.card k < 2 * B.ncard) (t : k) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = t := by
  let B' : Set k := (fun b => t - b) '' B
  have hB'_card : B'.ncard = B.ncard := by
    apply Set.ncard_image_of_injective
    intro x y h
    exact sub_right_inj.mp h
  by_contra hnone
  push Not at hnone
  have hdisj : Disjoint A B' := by
    rw [Set.disjoint_left]
    rintro _ ha ⟨b, hb, rfl⟩
    exact hnone (t - b) ha b hb (by ring)
  have hle : A.ncard + B'.ncard ≤ Nat.card k := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B'), ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [hB'_card] at hle
  omega

/-- Segal Lemma 5.2 (characteristic 2): for any nonzero quadratic + linear map `f = Q + L : U → k`
on a finite `k`-vector space over a finite field of characteristic 2, `f(U)` is an additive subgroup
of `k` of index at most `2`, and every fiber over `f(U)` has size at least `|U| / |k|^2`. -/
theorem quad_linear_char2 (h2 : ∀ x : k, x + x = 0)
    (Q : U → k) (B : U →ₗ[k] U →ₗ[k] k) (L : U →ₗ[k] k)
    (hQ_smul : ∀ (c : k) (u : U), Q (c • u) = c ^ 2 * Q u)
    (hQ_add : ∀ u v : U, Q (u + v) = Q u + Q v + B u v)
    (hB_symm : ∀ u v : U, B u v = B v u)
    (hf_ne : ∃ u : U, Q u + L u ≠ 0) :
    ∃ P : AddSubgroup k,
      (∀ u : U, Q u + L u ∈ P) ∧
      (∀ y ∈ P, ∃ u : U, Q u + L u = y) ∧
      Nat.card k ≤ 2 * Nat.card P ∧
      ∀ y ∈ P, Nat.card U ≤ Nat.card k ^ 2 * ({u : U | Q u + L u = y} : Set U).ncard := by
  classical
  have hQ0 : Q 0 = 0 := by
    have := hQ_smul 0 0
    simpa using this
  have hBalt : ∀ u : U, B u u = 0 := by
    intro u
    have h1 := hQ_add u u
    have huu : u + u = 0 := by
      have h2k : (2 : k) = 0 := by rw [← one_add_one_eq_two]; exact h2 1
      calc u + u = (1 : k) • u + (1 : k) • u := by simp
        _ = ((1 : k) + 1) • u := (add_smul 1 1 u).symm
        _ = (2 : k) • u := by rw [one_add_one_eq_two]
        _ = 0 := by rw [h2k, zero_smul]
    rw [huu, hQ0, h2 (Q u), zero_add] at h1
    exact h1.symm
  by_cases hB0 : ∀ u v : U, B u v = 0
  · -- Case B = 0: f = Q + L is an additive homomorphism U →+ k
    let f : U →+ k :=
      { toFun := fun u => Q u + L u
        map_zero' := by simp [hQ0]
        map_add' := fun u v => by
          rw [hQ_add, hB0 u v, add_zero, map_add]
          ring }
    refine ⟨f.range, fun u => ⟨u, rfl⟩, fun y hy => hy, ?_, ?_⟩
    · -- [k : f.range] ≤ 2 using g(c) = f(c • u0)
      obtain ⟨u0, hu0⟩ := hf_ne
      let g : k →+ k :=
        { toFun := fun c => f (c • u0)
          map_zero' := by simp
          map_add' := fun a b => by rw [add_smul, map_add] }
      have hg_le : g.range ≤ f.range := by
        rintro _ ⟨c, rfl⟩; exact ⟨c • u0, rfl⟩
      have hker_le : Nat.card g.ker ≤ 2 := by
        have hsub : (g.ker : Set k) ⊆
            if Q u0 = 0 then ({0} : Set k) else ({0, L u0 * (Q u0)⁻¹} : Set k) := by
          intro c hc
          have hgc : c ^ 2 * Q u0 + c * L u0 = 0 := by
            change f (c • u0) = 0 at hc
            simpa [f, hQ_smul, map_smul, smul_eq_mul] using hc
          split_ifs with hq
          · rw [hq, mul_zero, zero_add] at hgc
            have hl : L u0 ≠ 0 := by simpa [hq] using hu0
            exact Set.mem_singleton_iff.mpr ((mul_eq_zero.mp hgc).resolve_right hl)
          · have hfac : c * (c * Q u0 + L u0) = 0 := by
              calc c * (c * Q u0 + L u0) = c ^ 2 * Q u0 + c * L u0 := by ring
                _ = 0 := hgc
            rcases mul_eq_zero.mp hfac with rfl | hlin
            · exact Or.inl rfl
            · right
              have hcq : c * Q u0 = L u0 := by
                have := congrArg (fun x => x + L u0) hlin
                rw [add_assoc, h2 (L u0), add_zero, zero_add] at this
                exact this
              calc c = (c * Q u0) * (Q u0)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]
                _ = L u0 * (Q u0)⁻¹ := by rw [hcq]
        change Nat.card (g.ker : Set k) ≤ 2
        rw [Nat.card_coe_set_eq]
        calc (g.ker : Set k).ncard
            ≤ (if Q u0 = 0 then ({0} : Set k) else ({0, L u0 * (Q u0)⁻¹} : Set k)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ 2 := by
            split_ifs
            · simp
            · calc ({0, L u0 * (Q u0)⁻¹} : Set k).ncard
                  ≤ ({0} : Set k).ncard + ({L u0 * (Q u0)⁻¹} : Set k).ncard :=
                    Set.ncard_union_le _ _
                _ = 2 := by simp
      have hcard_g : Nat.card k = Nat.card g.range * Nat.card g.ker := by
        have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker
        have h2' : Nat.card (k ⧸ g.ker) = Nat.card g.range :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv
        rw [h2'] at h1
        exact h1
      have hrange_le : Nat.card g.range ≤ Nat.card f.range :=
        Nat.card_le_card_of_injective (AddSubgroup.inclusion hg_le)
          (AddSubgroup.inclusion_injective hg_le)
      calc Nat.card k = Nat.card g.range * Nat.card g.ker := hcard_g
        _ ≤ Nat.card f.range * 2 := Nat.mul_le_mul hrange_le hker_le
        _ = 2 * Nat.card f.range := mul_comm _ _
    · -- Fiber bound: every fiber over f.range has size |f.ker| = |U| / |f.range| ≥ |U| / |k|^2
      rintro y ⟨u0, rfl⟩
      have hfib_card : ({u : U | Q u + L u = f u0} : Set U).ncard = Nat.card f.ker := by
        rw [← Nat.card_coe_set_eq]
        let e : ({u : U | Q u + L u = f u0} : Set U) ≃ f.ker :=
          { toFun := fun u => ⟨u.1 - u0, by
              change f (u.1 - u0) = 0
              rw [map_sub, show f u.1 = f u0 from u.2, sub_self]⟩
            invFun := fun v => ⟨v.1 + u0, by
              change f (v.1 + u0) = f u0
              rw [map_add, show f v.1 = 0 from v.2, zero_add]⟩
            left_inv := fun u => Subtype.ext (sub_add_cancel u.1 u0)
            right_inv := fun v => Subtype.ext (add_sub_cancel_right v.1 u0) }
        exact Nat.card_congr e
      rw [hfib_card]
      have hcard_f : Nat.card U = Nat.card f.range * Nat.card f.ker := by
        have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
        have h2' : Nat.card (U ⧸ f.ker) = Nat.card f.range :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
        rw [h2'] at h1
        exact h1
      have hfr_le : Nat.card f.range ≤ Nat.card k :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hk1 : 1 ≤ Nat.card k := Nat.card_pos
      calc Nat.card U = Nat.card f.range * Nat.card f.ker := hcard_f
        _ ≤ Nat.card k * Nat.card f.ker := Nat.mul_le_mul_right _ hfr_le
        _ ≤ (Nat.card k * Nat.card k) * Nat.card f.ker :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hk1)
        _ = Nat.card k ^ 2 * Nat.card f.ker := by rw [sq]
  · -- Case B ≠ 0: pick hyperbolic pair e1, e2 with B e1 e2 = 1; f is surjective with fibers ≥ |V| = |U| / |k|^2!
    push Not at hB0
    obtain ⟨e1, e2', hBne⟩ := hB0
    obtain ⟨e2, hB12⟩ : ∃ e2 : U, B e1 e2 = 1 :=
      ⟨(B e1 e2')⁻¹ • e2', by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hBne]⟩
    have hB21 : B e2 e1 = 1 := (hB_symm e2 e1).trans hB12
    let π : U →ₗ[k] k × k :=
      { toFun := fun u => (B e1 u, B e2 u)
        map_add' := fun u v => by simp
        map_smul' := fun c u => by simp }
    let V : Submodule k U := LinearMap.ker π
    have hπ_surj : Surjective π := by
      rintro ⟨a, b⟩
      refine ⟨b • e1 + a • e2, ?_⟩
      apply Prod.ext
      · simp [π, map_add, map_smul, hBalt e1, hB12]
      · simp [π, map_add, map_smul, hBalt e2, hB21]
    have hcard_U : Nat.card U = Nat.card k ^ 2 * Nat.card V := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup V.toAddSubgroup
      have h2' : Nat.card (U ⧸ V.toAddSubgroup) = Nat.card (k × k) :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π.toAddMonoidHom hπ_surj).toEquiv
      rw [h2', Nat.card_prod, ← sq] at h1
      exact h1
    have hsolve : ∀ (t : k) (w : V), ∃ x y : k, Q (x • e1 + y • e2 + w.1) + L (x • e1 + y • e2 + w.1) = t := by
      intro t w
      have hw1 : B e1 w.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp w.2)
      have hw2 : B e2 w.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp w.2)
      have hform : ∀ x y : k,
          Q (x • e1 + y • e2 + w.1) + L (x • e1 + y • e2 + w.1) =
            (x ^ 2 * Q e1 + x * L e1 + Q w.1 + L w.1) + (x + L e2) * y + y ^ 2 * Q e2 := by
        intro x y
        rw [hQ_add (x • e1 + y • e2) w.1, hQ_add (x • e1) (y • e2),
          hQ_smul, hQ_smul]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hw1, hw2, mul_zero, add_zero]
        have h12 : (B e1) e2 = 1 := hB12
        rw [h12]
        ring
      by_cases hq2 : Q e2 = 0
      · -- Set x = L e2 + 1 so x + L e2 = 1!
        let x := L e2 + 1
        let y := t - (x ^ 2 * Q e1 + x * L e1 + Q w.1 + L w.1)
        refine ⟨x, y, ?_⟩
        rw [hform x y, hq2, mul_zero, add_zero]
        have hx : x + L e2 = 1 := by
          dsimp [x]
          rw [add_right_comm, h2 (L e2), zero_add]
        rw [hx, one_mul]
        dsimp [y]
        ring
      · -- Set x = L e2 so x + L e2 = 0, then solve y^2 * Q e2 = t - (...)!
        let x := L e2
        obtain ⟨y, hy⟩ := sq_surjective_of_char_two h2
          ((t - (x ^ 2 * Q e1 + x * L e1 + Q w.1 + L w.1)) * (Q e2)⁻¹)
        refine ⟨x, y, ?_⟩
        rw [hform x y]
        have hx : x + L e2 = 0 := h2 (L e2)
        dsimp only at hy
        rw [hx, zero_mul, add_zero, hy, mul_assoc, inv_mul_cancel₀ hq2, mul_one]
        ring
    refine ⟨⊤, fun _ => trivial, fun t _ => ?_, ?_, fun t _ => ?_⟩
    · obtain ⟨x, y, hxy⟩ := hsolve t 0
      exact ⟨x • e1 + y • e2 + 0, hxy⟩
    · have : Nat.card (⊤ : AddSubgroup k) = Nat.card k := by simp
      rw [this]
      omega
    · choose x y hxy using hsolve t
      let φ : V → {u : U | Q u + L u = t} :=
        fun w => ⟨x w • e1 + y w • e2 + w.1, hxy w⟩
      have hφ_inj : Injective φ := by
        intro w₁ w₂ hw
        have heq : x w₁ • e1 + y w₁ • e2 + w₁.1 = x w₂ • e1 + y w₂ • e2 + w₂.1 :=
          congrArg Subtype.val hw
        have h1 : B e1 (x w₁ • e1 + y w₁ • e2 + w₁.1) = B e1 (x w₂ • e1 + y w₂ • e2 + w₂.1) :=
          congrArg (B e1) heq
        have h2' : B e2 (x w₁ • e1 + y w₁ • e2 + w₁.1) = B e2 (x w₂ • e1 + y w₂ • e2 + w₂.1) :=
          congrArg (B e2) heq
        have hw11 : B e1 w₁.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp w₁.2)
        have hw12 : B e2 w₁.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp w₁.2)
        have hw21 : B e1 w₂.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp w₂.2)
        have hw22 : B e2 w₂.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp w₂.2)
        simp only [map_add, map_smul, smul_eq_mul, hBalt e1, hBalt e2, hB12, hB21,
          hw11, hw12, hw21, hw22, mul_zero, mul_one, zero_add, add_zero] at h1 h2'
        rw [h1, h2'] at heq
        exact Subtype.ext (add_left_cancel heq)
      rw [hcard_U]
      apply Nat.mul_le_mul_left
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective φ hφ_inj

/-- Segal Lemma 5.1 (odd characteristic): for any nonzero quadratic + linear map `f = Q + L : U → k`
over a finite field of odd characteristic, strictly more than half the elements of `k` have fibers
of size at least `|U| / |k|^2`. -/
theorem quad_linear_odd (h2 : (2 : k) ≠ 0)
    (Q : U → k) (B : U →ₗ[k] U →ₗ[k] k) (L : U →ₗ[k] k)
    (hQ_smul : ∀ (c : k) (u : U), Q (c • u) = c ^ 2 * Q u)
    (hQ_add : ∀ u v : U, Q (u + v) = Q u + Q v + B u v)
    (hB_symm : ∀ u v : U, B u v = B v u)
    (hf_ne : ∃ u : U, Q u + L u ≠ 0) :
    Nat.card k < 2 * ({y : k | Nat.card U ≤ Nat.card k ^ 2 *
      ({u : U | Q u + L u = y} : Set U).ncard} : Set k).ncard := by
  classical
  let Good : Set k :=
    {y : k | Nat.card U ≤ Nat.card k ^ 2 * ({u : U | Q u + L u = y} : Set U).ncard}
  have hQ0 : Q 0 = 0 := by have := hQ_smul 0 0; simpa using this
  have hBdiag : ∀ u : U, B u u = 2 * Q u := by
    intro u
    have h1 := hQ_add u u
    have h2u : u + u = (2 : k) • u := by rw [two_smul]
    rw [h2u, hQ_smul 2 u] at h1
    have h4 : (2 : k) ^ 2 = 4 := by ring
    -- 4 Q u = Q u + Q u + B u u -> B u u = 2 Q u
    have : B u u = (2 : k) ^ 2 * Q u - Q u - Q u := by
      calc B u u = (Q u + Q u + B u u) - Q u - Q u := by ring
        _ = (2 : k) ^ 2 * Q u - Q u - Q u := by rw [← h1]
    rw [this]; ring
  have hk_pos : 0 < Nat.card k := Nat.card_pos
  -- Helper: if Good = Set.univ then done
  have huniv : (∀ y : k, y ∈ Good) → Nat.card k < 2 * Good.ncard := by
    intro hall
    have hEq : Good = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [hEq, Set.ncard_univ]
    omega
  by_cases hQall : ∀ u : U, Q u = 0
  · -- Subcase A: Q = 0, so f = L is a nonzero k-linear functional -> every fiber has size |ker L| = |U| / |k|
    apply huniv
    intro y
    obtain ⟨u0, hu0⟩ := hf_ne
    have hLu0 : L u0 ≠ 0 := by simpa [hQall u0] using hu0
    have hLsurj : Surjective L := fun t =>
      ⟨(t * (L u0)⁻¹) • u0, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hLu0]⟩
    have hcard_U : Nat.card U = Nat.card k * Nat.card (LinearMap.ker L) := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker L).toAddSubgroup
      have h2' : Nat.card (U ⧸ (LinearMap.ker L).toAddSubgroup) = Nat.card k :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective L.toAddMonoidHom hLsurj).toEquiv
      rw [h2'] at h1
      exact h1
    obtain ⟨u1, hu1⟩ := hLsurj y
    have hfib : ({u : U | Q u + L u = y} : Set U).ncard = Nat.card (LinearMap.ker L) := by
      rw [← Nat.card_coe_set_eq]
      let e : ({u : U | Q u + L u = y} : Set U) ≃ LinearMap.ker L :=
        { toFun := fun u => ⟨u.1 - u1, by
            rw [LinearMap.mem_ker, map_sub, hu1]
            have h := u.2; simp only [Set.mem_setOf_eq, hQall, zero_add] at h
            rw [h, sub_self]⟩
          invFun := fun v => ⟨v.1 + u1, by
            simp only [Set.mem_setOf_eq, hQall, zero_add, map_add, LinearMap.mem_ker.mp v.2,
              zero_add, hu1]⟩
          left_inv := fun u => Subtype.ext (sub_add_cancel u.1 u1)
          right_inv := fun v => Subtype.ext (add_sub_cancel_right v.1 u1) }
      exact Nat.card_congr e
    change Nat.card U ≤ Nat.card k ^ 2 * ({u : U | Q u + L u = y} : Set U).ncard
    rw [hfib, hcard_U, sq, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk_pos)
  · -- Subcase B: ∃ e1, Q e1 ≠ 0
    push Not at hQall
    obtain ⟨e1, hQe1⟩ := hQall
    let W1 : Submodule k U := LinearMap.ker (B e1)
    have hBe1e1 : B e1 e1 ≠ 0 := by rw [hBdiag]; exact mul_ne_zero h2 hQe1
    have hBe1_surj : Surjective (B e1) := fun t =>
      ⟨(t * (B e1 e1)⁻¹) • e1, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hBe1e1]⟩
    have hcard_U1 : Nat.card U = Nat.card k * Nat.card W1 := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W1.toAddSubgroup
      have h2' : Nat.card (U ⧸ W1.toAddSubgroup) = Nat.card k :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (B e1).toAddMonoidHom hBe1_surj).toEquiv
      rw [h2'] at h1
      exact h1
    by_cases hQW1 : ∃ e2 : W1, Q e2.1 ≠ 0
    · -- Subcase B1: rank ≥ 2! Complete two squares and use sum-of-squares pigeonhole!
      obtain ⟨⟨e2, he2W⟩, hQe2⟩ := hQW1
      have hBe1e2 : B e1 e2 = 0 := LinearMap.mem_ker.mp he2W
      have hBe2e1 : B e2 e1 = 0 := (hB_symm e2 e1).trans hBe1e2
      have hBe2e2 : B e2 e2 ≠ 0 := by rw [hBdiag]; exact mul_ne_zero h2 hQe2
      let π : U →ₗ[k] k × k :=
        { toFun := fun u => (B e1 u, B e2 u)
          map_add' := fun u v => by simp
          map_smul' := fun c u => by simp }
      let V : Submodule k U := LinearMap.ker π
      have hπ_surj : Surjective π := by
        rintro ⟨a, b⟩
        refine ⟨(a * (B e1 e1)⁻¹) • e1 + (b * (B e2 e2)⁻¹) • e2, ?_⟩
        apply Prod.ext
        · simp [π, map_add, map_smul, hBe1e2, mul_assoc, inv_mul_cancel₀ hBe1e1]
        · simp [π, map_add, map_smul, hBe2e1, mul_assoc, inv_mul_cancel₀ hBe2e2]
      have hcard_U2 : Nat.card U = Nat.card k ^ 2 * Nat.card V := by
        have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup V.toAddSubgroup
        have h2' : Nat.card (U ⧸ V.toAddSubgroup) = Nat.card (k × k) :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π.toAddMonoidHom hπ_surj).toEquiv
        rw [h2', Nat.card_prod, ← sq] at h1
        exact h1
      have hsolve : ∀ (t : k) (w : V),
          ∃ x y : k, Q (x • e1 + y • e2 + w.1) + L (x • e1 + y • e2 + w.1) = t := by
        intro t w
        have hw1 : B e1 w.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp w.2)
        have hw2 : B e2 w.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp w.2)
        let A : Set k := (fun s => Q e1 * s ^ 2) '' Set.univ
        let C : Set k := (fun s => Q e2 * s ^ 2) '' Set.univ
        have hSq := two_mul_card_squares_gt h2
        have hA_card : A.ncard = ({y : k | ∃ s : k, y = s ^ 2} : Set k).ncard := by
          have heq : A = (fun z => Q e1 * z) '' {y : k | ∃ s : k, y = s ^ 2} := by
            ext z; simp [A]
          rw [heq]
          exact Set.ncard_image_of_injective _ (mul_right_injective₀ hQe1)
        have hC_card : C.ncard = ({y : k | ∃ s : k, y = s ^ 2} : Set k).ncard := by
          have heq : C = (fun z => Q e2 * z) '' {y : k | ∃ s : k, y = s ^ 2} := by
            ext z; simp [C]
          rw [heq]
          exact Set.ncard_image_of_injective _ (mul_right_injective₀ hQe2)
        let c1 : k := L e1 * (2 * Q e1)⁻¹
        let c2 : k := L e2 * (2 * Q e2)⁻¹
        let target : k := t - Q w.1 - L w.1 + Q e1 * c1 ^ 2 + Q e2 * c2 ^ 2
        obtain ⟨_, ⟨s1, _, rfl⟩, _, ⟨s2, _, rfl⟩, hsum⟩ :=
          exists_add_of_two_mul_ncard_gt (hA_card ▸ hSq) (hC_card ▸ hSq) target
        refine ⟨s1 - c1, s2 - c2, ?_⟩
        rw [hQ_add ( _ • e1 + _ • e2) w.1, hQ_add (_ • e1) (_ • e2),
          hQ_smul, hQ_smul]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hw1, hw2, hBe1e2, mul_zero, add_zero]
        have h1 : (s1 - c1) ^ 2 * Q e1 + (s1 - c1) * L e1 = Q e1 * s1 ^ 2 - Q e1 * c1 ^ 2 := by
          dsimp [c1]
          have h2q : (2 : k) * Q e1 ≠ 0 := mul_ne_zero h2 hQe1
          field_simp [h2q]
          ring
        have h2' : (s2 - c2) ^ 2 * Q e2 + (s2 - c2) * L e2 = Q e2 * s2 ^ 2 - Q e2 * c2 ^ 2 := by
          dsimp [c2]
          have h2q : (2 : k) * Q e2 ≠ 0 := mul_ne_zero h2 hQe2
          field_simp [h2q]
          ring
        calc (s1 - c1) ^ 2 * Q e1 + (s2 - c2) ^ 2 * Q e2 + Q w.1 +
              ((s1 - c1) * L e1 + (s2 - c2) * L e2 + L w.1)
            = ((s1 - c1) ^ 2 * Q e1 + (s1 - c1) * L e1) +
              ((s2 - c2) ^ 2 * Q e2 + (s2 - c2) * L e2) + Q w.1 + L w.1 := by ring
          _ = (Q e1 * s1 ^ 2 + Q e2 * s2 ^ 2) - Q e1 * c1 ^ 2 - Q e2 * c2 ^ 2 + Q w.1 + L w.1 := by
              rw [h1, h2']; ring
          _ = target - Q e1 * c1 ^ 2 - Q e2 * c2 ^ 2 + Q w.1 + L w.1 := by rw [hsum]
          _ = t := by dsimp [target]; ring
      apply huniv
      intro t
      choose x y hxy using hsolve t
      let φ : V → {u : U | Q u + L u = t} := fun w => ⟨x w • e1 + y w • e2 + w.1, hxy w⟩
      have hφ_inj : Injective φ := by
        intro w₁ w₂ hw
        have heq : x w₁ • e1 + y w₁ • e2 + w₁.1 = x w₂ • e1 + y w₂ • e2 + w₂.1 :=
          congrArg Subtype.val hw
        have h1 := congrArg (B e1) heq
        have h2' := congrArg (B e2) heq
        have hw11 : B e1 w₁.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp w₁.2)
        have hw12 : B e2 w₁.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp w₁.2)
        have hw21 : B e1 w₂.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp w₂.2)
        have hw22 : B e2 w₂.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp w₂.2)
        simp only [map_add, map_smul, smul_eq_mul, hBe1e2, hBe2e1, hw11, hw12, hw21, hw22,
          mul_zero, zero_add, add_zero] at h1 h2'
        have hx : x w₁ = x w₂ := mul_right_cancel₀ hBe1e1 h1
        have hy : y w₁ = y w₂ := mul_right_cancel₀ hBe2e2 h2'
        rw [hx, hy] at heq
        exact Subtype.ext (add_left_cancel heq)
      change Nat.card U ≤ Nat.card k ^ 2 * ({u : U | Q u + L u = t} : Set U).ncard
      rw [hcard_U2]
      apply Nat.mul_le_mul_left
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective φ hφ_inj
    · -- Subcase B2: Q vanishes on W1
      push Not at hQW1
      by_cases hLW1 : ∃ w0 : W1, L w0.1 ≠ 0
      · -- Subcase B2a: L nonzero on W1 -> surjective on W1, every fiber ≥ |ker(L|W1)| = |W1|/|k| = |U|/|k|^2
        obtain ⟨w0, hLw0⟩ := hLW1
        let L1 : W1 →ₗ[k] k := L.comp W1.subtype
        have hL1_surj : Surjective L1 := fun t =>
          ⟨(t * (L w0.1)⁻¹) • w0, by
            simp [L1, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hLw0]⟩
        have hcard_W1 : Nat.card W1 = Nat.card k * Nat.card (LinearMap.ker L1) := by
          have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker L1).toAddSubgroup
          have h2' : Nat.card (W1 ⧸ (LinearMap.ker L1).toAddSubgroup) = Nat.card k :=
            Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective L1.toAddMonoidHom hL1_surj).toEquiv
          rw [h2'] at h1
          exact h1
        apply huniv
        intro t
        obtain ⟨w1, hw1⟩ := hL1_surj t
        let φ : LinearMap.ker L1 → {u : U | Q u + L u = t} := fun v =>
          ⟨(v.1 + w1).1, by
            change Q (v.1 + w1).1 + L (v.1 + w1).1 = t
            rw [hQW1 (v.1 + w1), zero_add]
            change L1 (v.1 + w1) = t
            rw [map_add, LinearMap.mem_ker.mp v.2, zero_add, hw1]⟩
        have hφ_inj : Injective φ := by
          intro v₁ v₂ hv
          have heq : (v₁.1 : U) + w1.1 = (v₂.1 : U) + w1.1 := congrArg Subtype.val hv
          exact Subtype.ext (Subtype.ext (add_right_cancel heq))
        change Nat.card U ≤ Nat.card k ^ 2 * ({u : U | Q u + L u = t} : Set U).ncard
        rw [hcard_U1, hcard_W1, ← mul_assoc, ← sq]
        apply Nat.mul_le_mul_left
        rw [← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective φ hφ_inj
      · -- Subcase B2b: both Q and L vanish on W1 -> f(x•e1 + w) = Q e1 * x^2 + L e1 * x hits ≥ (|k|+1)/2 values, each with fiber ≥ |W1|!
        push Not at hLW1
        let c1 : k := L e1 * (2 * Q e1)⁻¹
        let Im : Set k := (fun s => Q e1 * s ^ 2 - Q e1 * c1 ^ 2) '' Set.univ
        have hIm_sub : Im ⊆ Good := by
          rintro _ ⟨s, _, rfl⟩
          let x : k := s - c1
          let φ : W1 → {u : U | Q u + L u = Q e1 * s ^ 2 - Q e1 * c1 ^ 2} := fun w =>
            ⟨x • e1 + w.1, by
              change Q (x • e1 + w.1) + L (x • e1 + w.1) = Q e1 * s ^ 2 - Q e1 * c1 ^ 2
              rw [hQ_add (x • e1) w.1, hQ_smul, hQW1 w, map_add, map_smul, hLW1 w,
                map_smul, LinearMap.smul_apply, LinearMap.mem_ker.mp w.2]
              simp only [smul_eq_mul, mul_zero, add_zero]
              dsimp [x, c1]
              have h2q : (2 : k) * Q e1 ≠ 0 := mul_ne_zero h2 hQe1
              field_simp [h2q]
              ring⟩
          have hφ_inj : Injective φ := by
            intro w₁ w₂ hw
            exact Subtype.ext (add_left_cancel (congrArg Subtype.val hw))
          change Nat.card U ≤ Nat.card k ^ 2 * _
          rw [hcard_U1, sq, mul_assoc]
          apply Nat.mul_le_mul_left
          calc Nat.card W1 ≤ ({u : U | Q u + L u = Q e1 * s ^ 2 - Q e1 * c1 ^ 2} : Set U).ncard := by
                rw [← Nat.card_coe_set_eq]
                exact Nat.card_le_card_of_injective φ hφ_inj
            _ ≤ Nat.card k * ({u : U | Q u + L u = Q e1 * s ^ 2 - Q e1 * c1 ^ 2} : Set U).ncard :=
                Nat.le_mul_of_pos_left _ hk_pos
        have hIm_card : Im.ncard = ({y : k | ∃ s : k, y = s ^ 2} : Set k).ncard := by
          have heq : Im = (fun z => Q e1 * z - Q e1 * c1 ^ 2) '' {y : k | ∃ s : k, y = s ^ 2} := by
            ext z; simp [Im]
          rw [heq]
          apply Set.ncard_image_of_injective
          intro a b hab
          exact mul_right_injective₀ hQe1 (sub_left_inj.mp hab)
        have hle := Set.ncard_le_ncard hIm_sub (Set.toFinite Good)
        rw [hIm_card] at hle
        have hsq := two_mul_card_squares_gt h2
        change Nat.card k < 2 * Good.ncard
        omega

/-- Combined Segal Lemma 5.1 for two nonzero quadratic+linear maps in odd characteristic. -/
theorem quad_linear_odd_two (h2 : (2 : k) ≠ 0)
    {U₁ U₂ : Type*} [AddCommGroup U₁] [Module k U₁] [Finite U₁]
    [AddCommGroup U₂] [Module k U₂] [Finite U₂]
    (Q₁ : U₁ → k) (B₁ : U₁ →ₗ[k] U₁ →ₗ[k] k) (L₁ : U₁ →ₗ[k] k)
    (hQ₁_smul : ∀ (c : k) (u : U₁), Q₁ (c • u) = c ^ 2 * Q₁ u)
    (hQ₁_add : ∀ u v : U₁, Q₁ (u + v) = Q₁ u + Q₁ v + B₁ u v)
    (hB₁_symm : ∀ u v : U₁, B₁ u v = B₁ v u)
    (hf₁_ne : ∃ u : U₁, Q₁ u + L₁ u ≠ 0)
    (Q₂ : U₂ → k) (B₂ : U₂ →ₗ[k] U₂ →ₗ[k] k) (L₂ : U₂ →ₗ[k] k)
    (hQ₂_smul : ∀ (c : k) (u : U₂), Q₂ (c • u) = c ^ 2 * Q₂ u)
    (hQ₂_add : ∀ u v : U₂, Q₂ (u + v) = Q₂ u + Q₂ v + B₂ u v)
    (hB₂_symm : ∀ u v : U₂, B₂ u v = B₂ v u)
    (hf₂_ne : ∃ u : U₂, Q₂ u + L₂ u ≠ 0)
    (t : k) :
    ∃ t₁ t₂ : k, t₁ + t₂ = t ∧
      Nat.card U₁ ≤ Nat.card k ^ 2 * ({u : U₁ | Q₁ u + L₁ u = t₁} : Set U₁).ncard ∧
      Nat.card U₂ ≤ Nat.card k ^ 2 * ({u : U₂ | Q₂ u + L₂ u = t₂} : Set U₂).ncard := by
  have h1 := quad_linear_odd h2 Q₁ B₁ L₁ hQ₁_smul hQ₁_add hB₁_symm hf₁_ne
  have h2' := quad_linear_odd h2 Q₂ B₂ L₂ hQ₂_smul hQ₂_add hB₂_symm hf₂_ne
  obtain ⟨t₁, ht₁, t₂, ht₂, hsum⟩ := exists_add_of_two_mul_ncard_gt h1 h2' t
  exact ⟨t₁, t₂, hsum, ht₁, ht₂⟩

end QuadraticFields

end NSSoluble

end Part3

section Part4

open Function

namespace NSSoluble

section ExteriorSquare

universe u v

variable {Gbar : Type*} {M : Type u} [Group Gbar] [AddCommGroup M]

/-- A right action of `Gbar` on `M` by additive automorphisms: `(m ◁ g) ◁ h = m ◁ (g * h)`. -/
structure RightAct (Gbar M : Type*) [Group Gbar] [AddCommGroup M] where
  act : M → Gbar → M
  act_one : ∀ m, act m 1 = m
  act_mul : ∀ m g h, act (act m g) h = act m (g * h)
  act_add : ∀ m₁ m₂ g, act (m₁ + m₂) g = act m₁ g + act m₂ g

namespace RightAct

lemma act_zero (α : RightAct Gbar M) (g : Gbar) : α.act 0 g = 0 := by
  have h : α.act 0 g + α.act 0 g = α.act 0 g + 0 := by
    rw [← α.act_add, add_zero, add_zero]
  exact add_left_cancel h

lemma act_neg (α : RightAct Gbar M) (m : M) (g : Gbar) : α.act (-m) g = -(α.act m g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← α.act_add, neg_add_cancel, α.act_zero]

lemma act_smul_zmod {p : ℕ} [Fact p.Prime] [Module (ZMod p) M]
    (α : RightAct Gbar M) (c : ZMod p) (m : M) (g : Gbar) :
    α.act (c • m) g = c • α.act m g := by
  let f : M →+ M :=
    { toFun := fun x => α.act x g
      map_zero' := α.act_zero g
      map_add' := fun x y => α.act_add x y g }
  have hnat : ∀ n : ℕ, f (n • m) = n • f m := fun n => map_nsmul f n m
  have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
  rw [hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact hnat c.val

lemma monoidAlgebra_ind {P : MonoidAlgebra ℤ Gbar → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ g z, P (MonoidAlgebra.single g z)) (r : MonoidAlgebra ℤ Gbar) : P r := by
  have hr : r = MonoidAlgebra.ofCoeff r.coeff := rfl
  rw [hr]
  induction r.coeff using Finsupp.induction_linear with
  | zero => exact h0
  | add a b iha ihb =>
    rw [MonoidAlgebra.ofCoeff_add]
    exact hadd _ _ iha ihb
  | single g z =>
    rw [MonoidAlgebra.ofCoeff_single]
    exact hsingle g z

/-- Right action of `MonoidAlgebra ℤ Gbar` on `M`. -/
noncomputable def actAlg (α : RightAct Gbar M) (m : M) (r : MonoidAlgebra ℤ Gbar) : M :=
  r.coeff.sum fun g z => z • α.act m g

lemma actAlg_single (α : RightAct Gbar M) (m : M) (g : Gbar) (z : ℤ) :
    α.actAlg m (MonoidAlgebra.single g z) = z • α.act m g := by
  unfold actAlg
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_zsmul _)]

lemma actAlg_zero_right (α : RightAct Gbar M) (m : M) : α.actAlg m 0 = 0 := by
  simp [actAlg]

lemma actAlg_add_right (α : RightAct Gbar M) (m : M) (r₁ r₂ : MonoidAlgebra ℤ Gbar) :
    α.actAlg m (r₁ + r₂) = α.actAlg m r₁ + α.actAlg m r₂ := by
  unfold actAlg
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)

lemma actAlg_zero_left (α : RightAct Gbar M) (r : MonoidAlgebra ℤ Gbar) : α.actAlg 0 r = 0 := by
  unfold actAlg
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro g _
  rw [α.act_zero, smul_zero]

lemma actAlg_add_left (α : RightAct Gbar M) (m₁ m₂ : M) (r : MonoidAlgebra ℤ Gbar) :
    α.actAlg (m₁ + m₂) r = α.actAlg m₁ r + α.actAlg m₂ r := by
  unfold actAlg
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [α.act_add, smul_add]

lemma actAlg_one_right (α : RightAct Gbar M) (m : M) : α.actAlg m 1 = m := by
  have h1 : (1 : MonoidAlgebra ℤ Gbar) = MonoidAlgebra.single 1 1 := rfl
  rw [h1, actAlg_single, one_zsmul, α.act_one]

lemma actAlg_mul_right (α : RightAct Gbar M) (m : M) (r₁ r₂ : MonoidAlgebra ℤ Gbar) :
    α.actAlg m (r₁ * r₂) = α.actAlg (α.actAlg m r₁) r₂ := by
  induction r₁ using monoidAlgebra_ind with
  | h0 => simp [actAlg_zero_right, actAlg_zero_left]
  | hadd a b iha ihb =>
    rw [add_mul, actAlg_add_right, actAlg_add_right, actAlg_add_left, iha, ihb]
  | hsingle g z =>
    induction r₂ using monoidAlgebra_ind with
    | h0 => simp [actAlg_zero_right]
    | hadd a b iha ihb =>
      rw [mul_add, actAlg_add_right, actAlg_add_right, iha, ihb]
    | hsingle h w =>
      rw [MonoidAlgebra.single_mul_single, actAlg_single, actAlg_single, actAlg_single]
      have hact_zsmul : ∀ (n : ℤ) (x : M), α.act (n • x) h = n • α.act x h := by
        intro n x
        let f : M →+ M :=
          { toFun := fun u => α.act u h
            map_zero' := α.act_zero h
            map_add' := fun u v => α.act_add u v h }
        exact map_zsmul f n x
      rw [hact_zsmul, α.act_mul, mul_comm z w, mul_zsmul]

end RightAct

variable [Finite Gbar] {p : ℕ} [Fact p.Prime] [Module (ZMod p) M] [Finite M] [Nontrivial M]

/-- `Gbar`-equivariant `ZMod p`-linear endomorphisms of `M`. -/
def EquivEnd (p : ℕ) [Module (ZMod p) M] (α : RightAct Gbar M) :
    Subring (Module.End (ZMod p) M) where
  carrier := {e | ∀ m g, e (α.act m g) = α.act (e m) g}
  mul_mem' {a b} ha hb m g := by
    change a (b (α.act m g)) = α.act (a (b m)) g
    rw [hb m g, ha (b m) g]
  one_mem' _ _ := rfl
  add_mem' {a b} ha hb m g := by
    change a (α.act m g) + b (α.act m g) = α.act (a m + b m) g
    rw [ha m g, hb m g, α.act_add]
  zero_mem' _ g := (α.act_zero g).symm
  neg_mem' {a} ha m g := by
    change -(a (α.act m g)) = α.act (-(a m)) g
    rw [ha m g, α.act_neg]

lemma equivEnd_eq_zero_or_bijective (α : RightAct Gbar M)
    (hsimple : ∀ S : AddSubgroup M, (∀ m ∈ S, ∀ g, α.act m g ∈ S) → S = ⊥ ∨ S = ⊤)
    (e : EquivEnd p α) : e = 0 ∨ Bijective e.1 := by
  by_cases h0 : e = 0
  · exact Or.inl h0
  · right
    have hker_inv : ∀ m ∈ (LinearMap.ker e.1).toAddSubgroup, ∀ g,
        α.act m g ∈ (LinearMap.ker e.1).toAddSubgroup := by
      intro m hm g
      change e.1 (α.act m g) = 0
      rw [e.2 m g, show e.1 m = 0 from hm, α.act_zero]
    have hker_ne : (LinearMap.ker e.1).toAddSubgroup ≠ ⊤ := by
      intro htop
      apply h0
      apply Subtype.ext
      ext m
      have hm : m ∈ (LinearMap.ker e.1).toAddSubgroup := htop ▸ AddSubgroup.mem_top m
      exact hm
    have hker_bot : (LinearMap.ker e.1).toAddSubgroup = ⊥ :=
      (hsimple _ hker_inv).resolve_right hker_ne
    have hinj : Injective e.1 := by
      intro a b hab
      have hsub : a - b ∈ (LinearMap.ker e.1).toAddSubgroup := by
        change e.1 (a - b) = 0; rw [map_sub, hab, sub_self]
      rw [hker_bot, AddSubgroup.mem_bot] at hsub
      exact sub_eq_zero.mp hsub
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

lemma equivEnd_isDomain (α : RightAct Gbar M)
    (hsimple : ∀ S : AddSubgroup M, (∀ m ∈ S, ∀ g, α.act m g ∈ S) → S = ⊥ ∨ S = ⊤) :
    IsDomain (EquivEnd p α) := by
  haveI : Nontrivial (EquivEnd p α) := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have h1 : (1 : Module.End (ZMod p) M) m = (0 : Module.End (ZMod p) M) m :=
      congrArg (fun f : EquivEnd p α => f.1 m) h
    exact hm h1
  have : NoZeroDivisors (EquivEnd p α) := ⟨by
    intro a b hab
    rcases equivEnd_eq_zero_or_bijective α hsimple a with rfl | ha
    · exact Or.inl rfl
    · right
      apply Subtype.ext
      ext m
      have h : a.1 (b.1 m) = a.1 0 := by
        rw [map_zero]
        exact congrArg (fun f : EquivEnd p α => f.1 m) hab
      exact ha.1 h⟩
  exact NoZeroDivisors.to_isDomain _

/-- Segal (2000) Proposition 4.4:
Given a finite nontrivial simple `ZMod p`-module `M` with a nontrivial right `Gbar`-action `α`
and a nonzero `Gbar`-invariant alternating `ZMod p`-bilinear form `ω : M → M → ZMod p`,
there is a finite field `K` (of `Gbar`-equivariant endomorphisms of `M`, acting `K`-linearly on `M`)
and a subring `S ⊆ MonoidAlgebra ℤ Gbar` with a surjective ring hom `toK : S →+* K` such that:
1. `K` classifies ALL `Gbar`-invariant alternating `ZMod p`-bilinear forms on `M`:
   every such `β` equals `(a, b) ↦ ω (t • a) b` for a unique `t : K`;
2. every `Gbar`-invariant alternating map `β : M × M →+ A'` into any `ZMod p`-module `A'`
   satisfies `β (t • a) b = β a (t • b)` for all `t : K`;
3. `|K|^2 ≤ |M|` (i.e. `dim_K M ≥ 2`);
4. fixing any `c_bar ≠ 0` in `M`, `S` acts on `M = c_bar ◁ R` by `c_bar ◁ (s * r) = toK s • (c_bar ◁ r)`
   and `ker toK = {s ∈ S | c_bar ◁ s = 0}`. -/
theorem segal_prop_4_4 (α : RightAct Gbar M)
    (hsimple : ∀ S : AddSubgroup M, (∀ m ∈ S, ∀ g, α.act m g ∈ S) → S = ⊥ ∨ S = ⊤)
    (hnontriv : ∃ m : M, ∃ g : Gbar, α.act m g ≠ m)
    (ω : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p)
    (hω_inv : ∀ m₁ m₂ g, ω (α.act m₁ g) (α.act m₂ g) = ω m₁ m₂)
    (hω_alt : ∀ m, ω m m = 0)
    (hω_ne : ∃ m₁ m₂, ω m₁ m₂ ≠ 0)
    (c_bar : M) (hc_ne : c_bar ≠ 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Module K M),
      (∀ (t : K) (m : M) (g : Gbar), t • α.act m g = α.act (t • m) g) ∧
      (Nat.card K ^ 2 ≤ Nat.card M) ∧
      -- Classification of Gbar-invariant alternating ZMod p-bilinear forms by K:
      (∀ (β : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p),
        (∀ m₁ m₂ g, β (α.act m₁ g) (α.act m₂ g) = β m₁ m₂) →
        (∀ m, β m m = 0) →
        ∃! t : K, ∀ m₁ m₂, β m₁ m₂ = ω (t • m₁) m₂) ∧
      (∀ (t : K) (m : M), ω (t • m) m = 0) ∧
      (∀ (t : K) (m₁ m₂ : M), ω (t • m₁) m₂ = ω m₁ (t • m₂)) ∧
      -- K-bilinearity for ANY Gbar-invariant alternating map into a ZMod p-module:
      (∀ (A' : Type v) [AddCommGroup A'] [Module (ZMod p) A']
        (β : M →ₗ[ZMod p] M →ₗ[ZMod p] A'),
        (∀ m₁ m₂ g, β (α.act m₁ g) (α.act m₂ g) = β m₁ m₂) →
        (∀ m, β m m = 0) →
        ∀ (t : K) (m₁ m₂ : M), β (t • m₁) m₂ = β m₁ (t • m₂)) ∧
      -- Subring S ⊆ MonoidAlgebra ℤ Gbar and surjection toK : S →+* K:
      (∃ (S : Subring (MonoidAlgebra ℤ Gbar)) (toK : S →+* K),
        Surjective toK ∧
        (∀ (s : S) (r : MonoidAlgebra ℤ Gbar),
          α.actAlg c_bar (s.1 * r) = toK s • α.actAlg c_bar r) ∧
        (∀ (s : S), toK s = 0 ↔ α.actAlg c_bar s.1 = 0) ∧
        (∀ (r : MonoidAlgebra ℤ Gbar), α.actAlg c_bar r = 0 → r ∈ S)) := by
  classical
  have : Finite (EquivEnd p α) :=
    Finite.of_injective (fun e : EquivEnd p α => (e.1 : M → M))
      (fun _ _ h => Subtype.ext (LinearMap.ext (congrFun h)))
  have hDom : IsDomain (EquivEnd p α) := equivEnd_isDomain α hsimple
  let hFieldE : Field (EquivEnd p α) := (Finite.isDomain_to_isField (EquivEnd p α)).toField
  -- Nondegeneracy of ω: ω : M ≃ₗ[ZMod p] Dual (ZMod p) M
  have hω_skew : ∀ a b : M, ω a b = -(ω b a) := by
    intro a b
    have h := hω_alt (a + b)
    simp only [map_add, LinearMap.add_apply, hω_alt a, hω_alt b, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hω_inj : Injective ω := by
    have hker_inv : ∀ m ∈ (LinearMap.ker ω).toAddSubgroup, ∀ g,
        α.act m g ∈ (LinearMap.ker ω).toAddSubgroup := by
      intro m hm g
      change ω (α.act m g) = 0
      ext b
      have hgb : α.act (α.act b g⁻¹) g = b := by rw [α.act_mul, inv_mul_cancel, α.act_one]
      rw [← hgb, hω_inv]
      exact congrArg (fun f => f (α.act b g⁻¹)) hm
    have hker_ne : (LinearMap.ker ω).toAddSubgroup ≠ ⊤ := by
      intro htop
      obtain ⟨a, b, hab⟩ := hω_ne
      have ha : a ∈ (LinearMap.ker ω).toAddSubgroup := htop ▸ AddSubgroup.mem_top a
      exact hab (congrArg (fun f => f b) ha)
    have hker_bot : (LinearMap.ker ω).toAddSubgroup = ⊥ :=
      (hsimple _ hker_inv).resolve_right hker_ne
    intro a b hab
    have hsub : a - b ∈ (LinearMap.ker ω).toAddSubgroup := by
      change ω (a - b) = 0; rw [map_sub, hab, sub_self]
    rw [hker_bot, AddSubgroup.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  have hω_bij : Bijective ω := by
    refine ⟨hω_inj, ?_⟩
    let b := Module.Basis.ofVectorSpace (ZMod p) M
    have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) M) :=
      Finite.of_injective b b.injective
    let he2 : Module.Dual (ZMod p) M ≃ₗ[ZMod p] M :=
      b.dualBasis.equivFun.trans b.equivFun.symm
    have hcomp_inj : Injective (he2 ∘ ω) := he2.injective.comp hω_inj
    have hcomp_surj : Surjective (he2 ∘ ω) := Finite.injective_iff_surjective.mp hcomp_inj
    intro y
    obtain ⟨a, ha⟩ := hcomp_surj (he2 y)
    exact ⟨a, he2.injective ha⟩
  let ωEquiv : M ≃ₗ[ZMod p] Module.Dual (ZMod p) M := LinearEquiv.ofBijective ω hω_bij
  -- Adjoint involution σ : EquivEnd p α → EquivEnd p α with ω (e a) b = ω a (σ e b)
  have hadj_exists : ∀ e : EquivEnd p α, ∃ e' : EquivEnd p α, ∀ a b : M, ω (e.1 a) b = ω a (e'.1 b) := by
    intro e
    let f : M →ₗ[ZMod p] M :=
      { toFun := fun b => -(ωEquiv.symm ((ω.flip b).comp e.1))
        map_add' := fun b₁ b₂ => by
          rw [← neg_add]; congr 1
          rw [← map_add]; congr 1
          ext a; simp
        map_smul' := fun c b => by
          simp only [RingHom.id_apply]
          rw [smul_neg]; congr 1
          rw [← map_smul]; congr 1
          ext a; simp }
    have hf_prop : ∀ a b : M, ω (e.1 a) b = ω a (f b) := by
      intro a b
      have h1 : ω (-(f b)) a = ω (e.1 a) b := by
        have hneg : -(f b) = ωEquiv.symm ((ω.flip b).comp e.1) := by dsimp [f]; rw [neg_neg]
        rw [hneg]
        have happ := LinearEquiv.apply_symm_apply ωEquiv ((ω.flip b).comp e.1)
        exact congrArg (fun g => g a) happ
      rw [map_neg, LinearMap.neg_apply, hω_skew (f b) a, neg_neg] at h1
      exact h1.symm
    have hf_inv : ∀ b g, f (α.act b g) = α.act (f b) g := by
      intro b g
      apply hω_inj
      ext a
      have hga : α.act (α.act a g⁻¹) g = a := by rw [α.act_mul, inv_mul_cancel, α.act_one]
      rw [hω_skew (f (α.act b g)) a, ← hf_prop a (α.act b g),
        hω_skew (α.act (f b) g) a, ← hga, hω_inv (α.act a g⁻¹) (f b) g,
        ← hf_prop (α.act a g⁻¹) b, e.2 (α.act a g⁻¹) g, hω_inv]
    exact ⟨⟨f, hf_inv⟩, hf_prop⟩
  choose σ hσ using hadj_exists
  -- Properties of σ: ring automorphism of order ≤ 2
  have hσ_uniq : ∀ (e e' : EquivEnd p α), (∀ a b, ω (e.1 a) b = ω a (e'.1 b)) → e' = σ e := by
    intro e e' he'
    apply Subtype.ext; ext b
    apply hω_inj; ext a
    rw [hω_skew (e'.1 b) a, hω_skew ((σ e).1 b) a, ← he' a b, ← hσ e a b]
  have hσ_one : σ 1 = 1 := (hσ_uniq 1 1 (fun _ _ => rfl)).symm
  have hσ_add : ∀ x y : EquivEnd p α, σ (x + y) = σ x + σ y := fun x y =>
    (hσ_uniq (x + y) (σ x + σ y) fun a b => by
      change ω (x.1 a + y.1 a) b = ω a ((σ x).1 b + (σ y).1 b)
      rw [map_add, LinearMap.add_apply, map_add, hσ x a b, hσ y a b]).symm
  have hσ_mul : ∀ x y : EquivEnd p α, σ (x * y) = σ x * σ y := fun x y =>
    (hσ_uniq (x * y) (σ x * σ y) fun a b => by
      rw [mul_comm (σ x) (σ y)]
      change ω (x.1 (y.1 a)) b = ω a ((σ y).1 ((σ x).1 b))
      rw [hσ x (y.1 a) b, hσ y a ((σ x).1 b)]).symm
  have hσ_inv : ∀ x : EquivEnd p α, σ (σ x) = x := fun x =>
    (hσ_uniq (σ x) x fun a b => by
      rw [hω_skew ((σ x).1 a) b, ← hσ x b a, hω_skew (x.1 b) a, neg_neg]).symm
  -- Fixed subfield K = {e : EquivEnd p α | σ e = e}
  let σHom : EquivEnd p α →+* EquivEnd p α :=
    { toFun := σ
      map_one' := hσ_one
      map_mul' := hσ_mul
      map_zero' := (hσ_uniq 0 0 (fun _ _ => by simp)).symm
      map_add' := hσ_add }
  let KSub : Subfield (EquivEnd p α) :=
    { carrier := {e | σ e = e}
      mul_mem' := fun {a b} ha hb => by change σ (a * b) = a * b; rw [hσ_mul, ha, hb]
      one_mem' := hσ_one
      add_mem' := fun {a b} ha hb => by change σ (a + b) = a + b; rw [hσ_add, ha, hb]
      zero_mem' := (hσ_uniq 0 0 (fun _ _ => by simp)).symm
      neg_mem' := fun {a} ha => by
        change σHom (-a) = -a; rw [map_neg]; exact congrArg Neg.neg ha
      inv_mem' := fun {a} ha => by
        change σHom a⁻¹ = a⁻¹; rw [map_inv₀]; exact congrArg Inv.inv ha }
  letI hModK : Module KSub M :=
    { smul := fun t m => t.1.1 m
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun t => map_zero t.1.1
      smul_add := fun t x y => map_add t.1.1 x y
      add_smul := fun _ _ _ => rfl
      zero_smul := fun _ => rfl }
  have hK_act : ∀ (t : KSub) (m : M) (g : Gbar), t • α.act m g = α.act (t • m) g :=
    fun t m g => t.1.2 m g
  have hK_symm : ∀ (t : KSub) (m₁ m₂ : M), ω (t • m₁) m₂ = ω m₁ (t • m₂) := by
    intro t m₁ m₂
    change ω (t.1.1 m₁) m₂ = ω m₁ (t.1.1 m₂)
    rw [hσ t.1 m₁ m₂, t.2]
  have hK_alt : ∀ (t : KSub) (m : M), ω (t • m) m = 0 := by
    intro t m
    by_cases hp2 : (2 : ZMod p) = 0
    · -- Characteristic 2: m ↦ ω (t • m) m is an invariant additive map M → ZMod p
      let q : M →+ ZMod p :=
        { toFun := fun x => ω (t • x) x
          map_zero' := by simp
          map_add' := fun x y => by
            rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
              hK_symm t x y, hω_skew x (t • y)]
            have hneg : ∀ z : ZMod p, -z = z := fun z => by
              have h2z : z + z = 0 := by rw [← two_mul, hp2, zero_mul]
              exact (eq_neg_of_add_eq_zero_left h2z).symm
            rw [hneg (ω (t • y) x)]
            have h2w : ω (t • y) x + ω (t • y) x = 0 := by rw [← two_mul, hp2, zero_mul]
            calc ω (t • x) x + ω (t • y) x + (ω (t • y) x + ω (t • y) y)
                = ω (t • x) x + (ω (t • y) x + ω (t • y) x) + ω (t • y) y := by ring
              _ = ω (t • x) x + ω (t • y) y := by rw [h2w, add_zero] }
      have hq_inv : ∀ x g, q (α.act x g) = q x := fun x g => by
        change ω (t • α.act x g) (α.act x g) = ω (t • x) x
        rw [hK_act t x g, hω_inv]
      have hker_inv : ∀ x ∈ q.ker, ∀ g, α.act x g ∈ q.ker := by
        intro x hx g
        change q (α.act x g) = 0
        rw [hq_inv x g]; exact hx
      rcases hsimple q.ker hker_inv with hbot | htop
      · exfalso
        -- If ker q = ⊥, q is injective, so q (α.act x g) = q x implies α.act x g = x!
        obtain ⟨x, g, hne⟩ := hnontriv
        have hsub : α.act x g - x ∈ q.ker := by
          change q (α.act x g - x) = 0; rw [map_sub, hq_inv, sub_self]
        rw [hbot, AddSubgroup.mem_bot] at hsub
        exact hne (sub_eq_zero.mp hsub)
      · have hm : m ∈ q.ker := htop ▸ AddSubgroup.mem_top m
        exact hm
    · -- Odd characteristic: ω (t • m) m = ω m (t • m) = - ω (t • m) m
      have h1 : ω (t • m) m = -(ω (t • m) m) := by
        nth_rw 1 [hK_symm t m m, hω_skew m (t • m)]
      have h2 : (2 : ZMod p) * ω (t • m) m = 0 := by
        calc (2 : ZMod p) * ω (t • m) m = ω (t • m) m + ω (t • m) m := two_mul _
          _ = ω (t • m) m + -(ω (t • m) m) := by nth_rw 2 [h1]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left hp2
  -- |K|^2 ≤ |M|: pick two K-linearly independent elements in M!
  have hK2_le_M : Nat.card KSub ^ 2 ≤ Nat.card M := by
    obtain ⟨m₁, m₂, hne⟩ := hω_ne
    have hm1_ne : m₁ ≠ 0 := fun h => hne (by simp [h])
    have hnot : ∀ c : KSub, m₂ ≠ c • m₁ := by
      intro c heq
      apply hne
      rw [heq, ← hK_symm c m₁ m₁, hK_alt c m₁]
    let φ : KSub × KSub → M := fun p => p.1 • m₁ + p.2 • m₂
    have hφ_inj : Injective φ := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
      have hsub : (a₁ - a₂) • m₁ + (b₁ - b₂) • m₂ = 0 := by
        dsimp [φ] at hab
        rw [sub_smul, sub_smul]
        calc a₁ • m₁ - a₂ • m₁ + (b₁ • m₂ - b₂ • m₂)
            = (a₁ • m₁ + b₁ • m₂) - (a₂ • m₁ + b₂ • m₂) := by abel
          _ = 0 := sub_eq_zero.mpr hab
      by_cases hb : b₁ - b₂ = 0
      · have hb' : b₁ = b₂ := sub_eq_zero.mp hb
        rw [hb, zero_smul, add_zero] at hsub
        have ha : a₁ - a₂ = 0 := (smul_eq_zero.mp hsub).resolve_right hm1_ne
        exact Prod.ext (sub_eq_zero.mp ha) hb'
      · exfalso
        have hm2_eq : m₂ = (-(b₁ - b₂)⁻¹ * (a₁ - a₂)) • m₁ := by
          have h1 : (b₁ - b₂) • m₂ = -((a₁ - a₂) • m₁) := eq_neg_of_add_eq_zero_right hsub
          calc m₂ = (b₁ - b₂)⁻¹ • ((b₁ - b₂) • m₂) := by rw [inv_smul_smul₀ hb]
            _ = (b₁ - b₂)⁻¹ • (-((a₁ - a₂) • m₁)) := by rw [h1]
            _ = (-(b₁ - b₂)⁻¹ * (a₁ - a₂)) • m₁ := by rw [smul_neg, ← neg_smul, mul_smul]
        exact hnot _ hm2_eq
    calc Nat.card KSub ^ 2 = Nat.card (KSub × KSub) := by rw [Nat.card_prod, sq]
      _ ≤ Nat.card M := Nat.card_le_card_of_injective φ hφ_inj
  -- Classification of Gbar-invariant alternating ZMod p-bilinear forms β
  have hclass : ∀ (β : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p),
      (∀ m₁ m₂ g, β (α.act m₁ g) (α.act m₂ g) = β m₁ m₂) →
      (∀ m, β m m = 0) →
      ∃! t : KSub, ∀ m₁ m₂, β m₁ m₂ = ω (t • m₁) m₂ := by
    intro β hβ_inv hβ_alt
    have hβ_skew : ∀ a b, β a b = -(β b a) := by
      intro a b
      have h := hβ_alt (a + b)
      simp only [map_add, LinearMap.add_apply, hβ_alt a, hβ_alt b, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    let f : M →ₗ[ZMod p] M := ωEquiv.symm.toLinearMap.comp β
    have hf_prop : ∀ a b, ω (f a) b = β a b := fun a b => by
      have h := LinearEquiv.apply_symm_apply ωEquiv (β a)
      exact congrArg (fun l => l b) h
    have hf_inv : ∀ a g, f (α.act a g) = α.act (f a) g := by
      intro a g
      apply hω_inj; ext b
      have hgb : α.act (α.act b g⁻¹) g = b := by rw [α.act_mul, inv_mul_cancel, α.act_one]
      rw [hf_prop, ← hgb, hω_inv (f a) (α.act b g⁻¹) g, hf_prop, hβ_inv]
    let e : EquivEnd p α := ⟨f, hf_inv⟩
    have he_fix : σ e = e := by
      symm
      apply hσ_uniq e e
      intro a b
      change ω (f a) b = ω a (f b)
      rw [hf_prop a b, hβ_skew a b, ← hf_prop b a, hω_skew (f b) a, neg_neg]
    refine ⟨⟨e, he_fix⟩, fun a b => (hf_prop a b).symm, ?_⟩
    intro t' ht'
    apply Subtype.ext; apply Subtype.ext; ext a
    apply hω_inj; ext b
    exact (ht' a b).symm.trans (hf_prop a b).symm
  -- K-bilinearity for ANY Gbar-invariant alternating map into a ZMod p-module A'
  have hKbilin : ∀ (A' : Type _) [AddCommGroup A'] [Module (ZMod p) A']
      (β : M →ₗ[ZMod p] M →ₗ[ZMod p] A'),
      (∀ m₁ m₂ g, β (α.act m₁ g) (α.act m₂ g) = β m₁ m₂) →
      (∀ m, β m m = 0) →
      ∀ (t : KSub) (m₁ m₂ : M), β (t • m₁) m₂ = β m₁ (t • m₂) := by
    intro A' _ _ β hβ_inv hβ_alt t m₁ m₂
    let bA := Module.Basis.ofVectorSpace (ZMod p) A'
    apply bA.repr.injective
    apply Finsupp.ext
    intro i
    let lam : A' →ₗ[ZMod p] ZMod p := bA.coord i
    let βlam : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p :=
      { toFun := fun a => lam.comp (β a)
        map_add' := fun a₁ a₂ => by ext b; simp
        map_smul' := fun c a => by ext b; simp }
    have hlam_inv : ∀ a b g, βlam (α.act a g) (α.act b g) = βlam a b := fun a b g => by
      change lam (β (α.act a g) (α.act b g)) = lam (β a b)
      rw [hβ_inv]
    have hlam_alt : ∀ a, βlam a a = 0 := fun a => by
      change lam (β a a) = 0; rw [hβ_alt, map_zero]
    obtain ⟨u, hu, _⟩ := hclass βlam hlam_inv hlam_alt
    change βlam (t • m₁) m₂ = βlam m₁ (t • m₂)
    rw [hu (t • m₁) m₂, hu m₁ (t • m₂)]
    have hcomm : u • (t • m₁) = t • (u • m₁) := by
      rw [← mul_smul, mul_comm u t, mul_smul]
    rw [hcomm, hK_symm t (u • m₁) m₂]
  -- Subring S ⊆ MonoidAlgebra ℤ Gbar and surjection toK : S →+* KSub
  have horb_surj : Surjective (α.actAlg c_bar) := by
    let Im : AddSubgroup M :=
      { carrier := Set.range (α.actAlg c_bar)
        zero_mem' := ⟨0, α.actAlg_zero_right c_bar⟩
        add_mem' := by
          rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
          exact ⟨r₁ + r₂, α.actAlg_add_right c_bar r₁ r₂⟩
        neg_mem' := by
          rintro _ ⟨r, rfl⟩
          refine ⟨-r, ?_⟩
          have h := α.actAlg_add_right c_bar r (-r)
          rw [add_neg_cancel, α.actAlg_zero_right] at h
          exact eq_neg_of_add_eq_zero_right h.symm }
    have hIm_inv : ∀ m ∈ Im, ∀ g, α.act m g ∈ Im := by
      rintro _ ⟨r, rfl⟩ g
      refine ⟨r * MonoidAlgebra.single g 1, ?_⟩
      rw [α.actAlg_mul_right, α.actAlg_single, one_zsmul]
    have hIm_ne : Im ≠ ⊥ := by
      intro hbot
      have hc : c_bar ∈ Im := ⟨1, α.actAlg_one_right c_bar⟩
      rw [hbot, AddSubgroup.mem_bot] at hc
      exact hc_ne hc
    have hIm_top : Im = ⊤ := (hsimple Im hIm_inv).resolve_left hIm_ne
    intro m
    have hm : m ∈ Im := hIm_top ▸ AddSubgroup.mem_top m
    exact hm
  have hK_alg : ∀ (t : KSub) (m : M) (r : MonoidAlgebra ℤ Gbar),
      t • α.actAlg m r = α.actAlg (t • m) r := by
    intro t m r
    induction r using RightAct.monoidAlgebra_ind with
    | h0 => simp [RightAct.actAlg_zero_right]
    | hadd a b iha ihb =>
      rw [RightAct.actAlg_add_right, RightAct.actAlg_add_right, smul_add, iha, ihb]
    | hsingle g z =>
      rw [RightAct.actAlg_single, RightAct.actAlg_single]
      have htz : ∀ (n : ℤ) (x : M), t • (n • x) = n • (t • x) := fun n x =>
        map_zsmul (DistribSMul.toAddMonoidHom M t) n x
      rw [htz, hK_act t m g]
  let S : Subring (MonoidAlgebra ℤ Gbar) :=
    { carrier := {s | ∃ t : KSub, ∀ r : MonoidAlgebra ℤ Gbar,
        α.actAlg c_bar (s * r) = t • α.actAlg c_bar r}
      one_mem' := ⟨1, fun r => by simp⟩
      zero_mem' := ⟨0, fun r => by simp [RightAct.actAlg_zero_right]⟩
      add_mem' := by
        rintro a b ⟨ta, ha⟩ ⟨tb, hb⟩
        exact ⟨ta + tb, fun r => by rw [add_mul, α.actAlg_add_right, ha r, hb r, add_smul]⟩
      neg_mem' := by
        rintro a ⟨ta, ha⟩
        refine ⟨-ta, fun r => ?_⟩
        have h := α.actAlg_add_right c_bar (a * r) ((-a) * r)
        rw [← add_mul, add_neg_cancel, zero_mul, α.actAlg_zero_right, ha r] at h
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right h.symm
      mul_mem' := by
        rintro a b ⟨ta, ha⟩ ⟨tb, hb⟩
        exact ⟨ta * tb, fun r => by rw [mul_assoc, ha (b * r), hb r, mul_smul]⟩ }
  have ht_uniq : ∀ (s : S) (t₁ t₂ : KSub),
      (∀ r, α.actAlg c_bar (s.1 * r) = t₁ • α.actAlg c_bar r) →
      (∀ r, α.actAlg c_bar (s.1 * r) = t₂ • α.actAlg c_bar r) → t₁ = t₂ := by
    intro s t₁ t₂ h₁ h₂
    have h1 := (h₁ 1).symm.trans (h₂ 1)
    rw [α.actAlg_one_right] at h1
    have hsub : (t₁ - t₂) • c_bar = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hc_ne)
  choose toKFun htoKFun using fun s : S => s.2
  let toK : S →+* KSub :=
    { toFun := toKFun
      map_one' := ht_uniq 1 (toKFun 1) 1 (htoKFun 1) (fun r => by simp)
      map_zero' := ht_uniq 0 (toKFun 0) 0 (htoKFun 0) (fun r => by simp [RightAct.actAlg_zero_right])
      map_add' := fun a b => ht_uniq (a + b) (toKFun (a + b)) (toKFun a + toKFun b)
        (htoKFun (a + b)) (fun r => by
          change α.actAlg c_bar ((a.1 + b.1) * r) = _
          rw [add_mul, α.actAlg_add_right, htoKFun a r, htoKFun b r, add_smul])
      map_mul' := fun a b => ht_uniq (a * b) (toKFun (a * b)) (toKFun a * toKFun b)
        (htoKFun (a * b)) (fun r => by
          change α.actAlg c_bar ((a.1 * b.1) * r) = _
          rw [mul_assoc, htoKFun a (b.1 * r), htoKFun b r, mul_smul]) }
  have htoK_surj : Surjective toK := by
    intro t
    obtain ⟨s, hs⟩ := horb_surj (t • c_bar)
    have hsS : s ∈ S := ⟨t, fun r => by rw [α.actAlg_mul_right, hs, ← hK_alg t c_bar r]⟩
    refine ⟨⟨s, hsS⟩, ?_⟩
    exact ht_uniq ⟨s, hsS⟩ (toK ⟨s, hsS⟩) t (htoKFun ⟨s, hsS⟩)
      (fun r => by rw [α.actAlg_mul_right, hs, ← hK_alg t c_bar r])
  have htoK_ker : ∀ s : S, toK s = 0 ↔ α.actAlg c_bar s.1 = 0 := by
    intro s
    constructor
    · intro h0
      have h := htoKFun s 1
      change α.actAlg c_bar (s.1 * 1) = toK s • α.actAlg c_bar 1 at h
      rw [mul_one, h0, zero_smul] at h
      exact h
    · intro h0
      apply ht_uniq s (toK s) 0 (htoKFun s)
      intro r
      rw [α.actAlg_mul_right, h0, α.actAlg_zero_left, zero_smul]
  have hI_sub_S : ∀ r : MonoidAlgebra ℤ Gbar, α.actAlg c_bar r = 0 → r ∈ S := fun r hr =>
    ⟨0, fun r' => by rw [α.actAlg_mul_right, hr, α.actAlg_zero_left, zero_smul]⟩
  exact ⟨(KSub : Type u), inferInstance, inferInstance, hModK, hK_act, hK2_le_M,
    hclass, hK_alt, hK_symm, hKbilin, S, toK, htoK_surj, htoKFun, htoK_ker, hI_sub_S⟩

end ExteriorSquare

end NSSoluble

end Part4

section Part5a

open Function
open scoped commutatorElement

namespace NSSoluble

section UniversalCover

/-! ### Explicit Heisenberg group and Kaloujnine-Krasner central extension -/

section Heisenberg

variable {p : ℕ} [Fact p.Prime]
variable {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Finite M]

/-- Given a `ZMod p`-bilinear form `γ : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p`,
the explicit Heisenberg group on `M × ZMod p` has multiplication
`(u, t) * (v, r) = (u + v, t + r + γ u v)`. -/
structure Heis (γ : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p) where
  fst : M
  snd : ZMod p

namespace Heis

variable {γ : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p}

lemma ext {a b : Heis γ} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance : Group (Heis γ) where
  mul a b := ⟨a.fst + b.fst, a.snd + b.snd + γ a.fst b.fst⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.fst, -a.snd + γ a.fst a.fst⟩
  mul_assoc a b c := by
    apply ext
    · exact add_assoc _ _ _
    · change (a.snd + b.snd + γ a.fst b.fst) + c.snd + γ (a.fst + b.fst) c.fst =
        a.snd + (b.snd + c.snd + γ b.fst c.fst) + γ a.fst (b.fst + c.fst)
      rw [map_add, LinearMap.add_apply, map_add]
      ring
  one_mul a := by
    apply ext
    · exact zero_add _
    · change 0 + a.snd + γ 0 a.fst = a.snd
      simp
  mul_one a := by
    apply ext
    · exact add_zero _
    · change a.snd + 0 + γ a.fst 0 = a.snd
      simp
  inv_mul_cancel a := by
    apply ext
    · exact neg_add_cancel _
    · change (-a.snd + γ a.fst a.fst) + a.snd + γ (-a.fst) a.fst = 0
      rw [map_neg, LinearMap.neg_apply]
      ring

lemma mul_fst (a b : Heis γ) : (a * b).fst = a.fst + b.fst := rfl
lemma mul_snd (a b : Heis γ) : (a * b).snd = a.snd + b.snd + γ a.fst b.fst := rfl
lemma one_fst : (1 : Heis γ).fst = 0 := rfl
lemma one_snd : (1 : Heis γ).snd = 0 := rfl
lemma inv_fst (a : Heis γ) : (a⁻¹).fst = -a.fst := rfl
lemma inv_snd (a : Heis γ) : (a⁻¹).snd = -a.snd + γ a.fst a.fst := rfl

/-- Projection `Heis γ →* Multiplicative M`. -/
def proj (γ : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p) : Heis γ →* Multiplicative M where
  toFun a := Multiplicative.ofAdd a.fst
  map_one' := rfl
  map_mul' _ _ := rfl

lemma proj_surjective (γ : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p) : Surjective (proj γ) :=
  fun m => ⟨⟨Multiplicative.toAdd m, 0⟩, rfl⟩

lemma mul_center_comm (a : Heis γ) (c : ZMod p) :
    a * (⟨0, c⟩ : Heis γ) = (⟨0, c⟩ : Heis γ) * a := by
  apply ext
  · simp [mul_fst]
  · simp [mul_snd, add_comm]

lemma commutator_eq (a b : Heis γ) :
    ⁅a, b⁆ = (⟨0, γ a.fst b.fst - γ b.fst a.fst⟩ : Heis γ) := by
  rw [commutatorElement_def]
  apply ext
  · simp only [mul_fst, inv_fst]; abel
  · simp only [mul_snd, mul_fst, inv_snd, inv_fst, map_neg, LinearMap.neg_apply,
      map_add, LinearMap.add_apply]
    ring

end Heis

/-- Every alternating `ZMod p`-bilinear form `β : M × M → ZMod p` is the skew-symmetrization
`γ x y - γ y x` of some `ZMod p`-bilinear form `γ` (valid in all characteristics, including `p = 2`). -/
lemma exists_bilinear_sub_eq_alt
    (β : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p) (hβ_alt : ∀ x, β x x = 0) :
    ∃ γ : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p, ∀ x y, γ x y - γ y x = β x y := by
  classical
  have hβ_skew : ∀ x y, β x y = -(β y x) := by
    intro x y
    have h := hβ_alt (x + y)
    simp only [map_add, LinearMap.add_apply, hβ_alt x, hβ_alt y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  let b := Module.Basis.ofVectorSpace (ZMod p) M
  haveI : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) M) :=
    Finite.of_injective b b.injective
  letI : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) M) := Fintype.ofFinite _
  let n := Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) M)
  let e : Fin n ≃ Module.Basis.ofVectorSpaceIndex (ZMod p) M := (Fintype.equivFin _).symm
  let bFin : Module.Basis (Fin n) (ZMod p) M := b.reindex e.symm
  let γ : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p :=
    { toFun := fun x =>
        { toFun := fun y =>
            ∑ i : Fin n, ∑ j : Fin n,
              if i < j then bFin.repr x i * bFin.repr y j * β (bFin i) (bFin j) else 0
          map_add' := fun y₁ y₂ => by
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          map_smul' := fun c y => by
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring }
      map_add' := fun x₁ x₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          map_add, Finsupp.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring }
  refine ⟨γ, fun x y => ?_⟩
  have hβ_exp : β x y = ∑ i : Fin n, ∑ j : Fin n, bFin.repr x i * bFin.repr y j * β (bFin i) (bFin j) := by
    conv_lhs => rw [← bFin.sum_repr x, ← bFin.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hβ_exp]
  change (∑ i : Fin n, ∑ j : Fin n,
      if i < j then bFin.repr x i * bFin.repr y j * β (bFin i) (bFin j) else 0) -
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then bFin.repr y i * bFin.repr x j * β (bFin i) (bFin j) else 0) = _
  have hswap : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then bFin.repr y i * bFin.repr x j * β (bFin i) (bFin j) else 0) =
    ∑ i : Fin n, ∑ j : Fin n,
      if j < i then -(bFin.repr x i * bFin.repr y j * β (bFin i) (bFin j)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [hβ_skew (bFin j) (bFin i)]; ring
    · rfl
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬(j < i) := not_lt.mpr hij.le
    simp [hij, hnot]
  · simp [lt_irrefl, hβ_alt (bFin i)]
  · have hnot : ¬(i < j) := not_lt.mpr hji.le
    simp [hji, hnot]

end Heisenberg

section Wreath

/-- Explicit wreath product `(Q → H) ⋊ Q` with multiplication
`(f₁, q₁) * (f₂, q₂) = (fun r => f₁ r * f₂ (r * q₁), q₁ * q₂)`. -/
structure Wreath (H Q : Type*) where
  fn : Q → H
  q : Q

namespace Wreath

variable {H Q : Type*} [Group H] [Group Q]

lemma ext {a b : Wreath H Q} (h1 : a.fn = b.fn) (h2 : a.q = b.q) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance : Group (Wreath H Q) where
  mul a b := ⟨fun r => a.fn r * b.fn (r * a.q), a.q * b.q⟩
  one := ⟨fun _ => 1, 1⟩
  inv a := ⟨fun r => (a.fn (r * a.q⁻¹))⁻¹, a.q⁻¹⟩
  mul_assoc a b c := by
    apply ext
    · ext r; change (a.fn r * b.fn (r * a.q)) * c.fn (r * (a.q * b.q)) =
        a.fn r * (b.fn (r * a.q) * c.fn ((r * a.q) * b.q))
      rw [mul_assoc, mul_assoc]
    · exact mul_assoc _ _ _
  one_mul a := by
    apply ext
    · ext r; change 1 * a.fn (r * 1) = a.fn r; rw [one_mul, mul_one]
    · exact one_mul _
  mul_one a := by
    apply ext
    · ext r; change a.fn r * 1 = a.fn r; rw [mul_one]
    · exact mul_one _
  inv_mul_cancel a := by
    apply ext
    · ext r
      change (a.fn (r * a.q⁻¹))⁻¹ * a.fn ((r * a.q⁻¹)) = 1
      exact inv_mul_cancel (a.fn (r * a.q⁻¹))
    · exact inv_mul_cancel _

lemma mul_fn (a b : Wreath H Q) (r : Q) : (a * b).fn r = a.fn r * b.fn (r * a.q) := rfl
lemma mul_q (a b : Wreath H Q) : (a * b).q = a.q * b.q := rfl
lemma one_fn (r : Q) : (1 : Wreath H Q).fn r = 1 := rfl
lemma one_q : (1 : Wreath H Q).q = 1 := rfl
lemma inv_fn (a : Wreath H Q) (r : Q) : (a⁻¹).fn r = (a.fn (r * a.q⁻¹))⁻¹ := rfl
lemma inv_q (a : Wreath H Q) : (a⁻¹).q = a.q⁻¹ := rfl

/-- Induced homomorphism `Wreath H₁ Q →* Wreath H₂ Q` from `φ : H₁ →* H₂`. -/
def map {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂) :
    Wreath H₁ Q →* Wreath H₂ Q where
  toFun a := ⟨fun r => φ (a.fn r), a.q⟩
  map_one' := by
    apply ext
    · ext r; exact map_one φ
    · rfl
  map_mul' a b := by
    apply ext
    · ext r; exact map_mul φ _ _
    · rfl

lemma map_surjective {H₁ H₂ : Type*} [Group H₁] [Group H₂] {φ : H₁ →* H₂}
    (hφ : Surjective φ) : Surjective (map (Q := Q) φ) := by
  intro b
  choose f hf using fun r => hφ (b.fn r)
  exact ⟨⟨f, b.q⟩, by
    apply ext
    · ext r; exact hf r
    · rfl⟩

end Wreath

/-- Kaloujnine-Krasner embedding `Gbar →* Wreath M Q0` for an abelian normal subgroup `M ◁ Gbar`
with quotient `Q0 = Gbar ⧸ M`. -/
noncomputable def kkEmbed {Gbar : Type*} [Group Gbar] (M : Subgroup Gbar) [M.Normal]
    (s : Gbar ⧸ M → Gbar) (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    Gbar →* Wreath M (Gbar ⧸ M) where
  toFun g :=
    ⟨fun q => ⟨s q * g * (s (q * QuotientGroup.mk g))⁻¹, by
        rw [← QuotientGroup.eq_one_iff]
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs]
        group⟩,
      QuotientGroup.mk g⟩
  map_one' := by
    apply Wreath.ext
    · ext q
      change s q * 1 * (s (q * (1 : Gbar ⧸ M)))⁻¹ = 1
      simp
    · exact QuotientGroup.mk_one M
  map_mul' g₁ g₂ := by
    apply Wreath.ext
    · ext q
      change s q * (g₁ * g₂) * (s (q * QuotientGroup.mk (g₁ * g₂)))⁻¹ =
        (s q * g₁ * (s (q * QuotientGroup.mk g₁))⁻¹) *
        (s (q * QuotientGroup.mk g₁) * g₂ * (s ((q * QuotientGroup.mk g₁) * QuotientGroup.mk g₂))⁻¹)
      rw [QuotientGroup.mk_mul M g₁ g₂, mul_assoc q]
      group
    · exact QuotientGroup.mk_mul M g₁ g₂

end Wreath

section FreeCover

universe u

variable {G : Type u} [Group G] [Finite G]
variable {p : ℕ} [Fact p.Prime]

/-- Universal cover `Ghat = FreeGroup G ⧸ D` where `D = [A, B] ⊔ [[A, A], ⊤]`,
built WITHOUT Nielsen-Schreier!
For any `Gbar`-invariant alternating `ZMod p`-bilinear form `β` on `M = Additive (N / Z)`,
we prove via Kaloujnine-Krasner + Heisenberg that `β` factors through the commutator map
`Ahat / Bhat × Ahat / Bhat → Ahat'`. -/
theorem exists_universal_cover
    (N Z : Subgroup G) [N.Normal] [Z.Normal]
    (hZle : Z ≤ N) (hNcommZ : ⁅N, N⁆ ≤ Z) (hZcent : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    (hMexp : ∀ x : N, x ^ p ∈ Z.subgroupOf N) :
    ∃ (Ghat : Type u) (_ : Group Ghat) (π : Ghat →* G)
      (Ahat Bhat : Subgroup Ghat) (_ : Ahat.Normal) (_ : Bhat.Normal),
      Surjective π ∧
      π.ker ≤ Bhat ∧
      Ahat.map π = N ∧
      Bhat.map π = Z ∧
      Bhat ≤ Ahat ∧
      ⁅Ahat, Ahat⁆ ≤ Bhat ∧
      ⁅Bhat, Ahat⁆ = ⊥ ∧
      ⁅⁅Ahat, Ahat⁆, (⊤ : Subgroup Ghat)⁆ = ⊥ ∧
      -- Exponent p on Ahat':
      (∀ z : (⁅Ahat, Ahat⁆ : Subgroup Ghat), z ^ p = 1) ∧
      -- Universal property for ANY Gbar-invariant alternating form on M = Additive (N ⧸ Z):
      (∀ (M : Type u) [AddCommGroup M] [Module (ZMod p) M] [Finite M]
        (toM : Ahat →* Multiplicative M)
        (htoM_ker : toM.ker = Bhat.subgroupOf Ahat)
        (β : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p),
        (∀ (a₁ a₂ : Ahat) (g : Ghat),
          β (Multiplicative.toAdd (toM ⟨g⁻¹ * a₁ * g, Subgroup.Normal.conj_mem' ‹Ahat.Normal› a₁.1 a₁.2 g⟩))
            (Multiplicative.toAdd (toM ⟨g⁻¹ * a₂ * g, Subgroup.Normal.conj_mem' ‹Ahat.Normal› a₂.1 a₂.2 g⟩)) =
          β (Multiplicative.toAdd (toM a₁)) (Multiplicative.toAdd (toM a₂))) →
        (∀ m : M, β m m = 0) →
        ∃ lam : (⁅Ahat, Ahat⁆ : Subgroup Ghat) →* Multiplicative (ZMod p),
          ∀ a₁ a₂ : Ahat,
            Multiplicative.toAdd (lam ⟨⁅(a₁ : Ghat), (a₂ : Ghat)⁆,
              Subgroup.commutator_mem_commutator a₁.2 a₂.2⟩) =
            β (Multiplicative.toAdd (toM a₁)) (Multiplicative.toAdd (toM a₂))) := by
  classical
  let F := FreeGroup G
  let πF : F →* G := FreeGroup.lift id
  have hπF_surj : Surjective πF := fun g => ⟨FreeGroup.of g, FreeGroup.lift_apply_of⟩
  let AF : Subgroup F := N.comap πF
  let BF : Subgroup F := Z.comap πF
  have hAFn : AF.Normal := ⟨fun n hn g => by
    change πF (g * n * g⁻¹) ∈ N
    rw [map_mul, map_mul, map_inv]
    exact (inferInstance : N.Normal).conj_mem _ hn _⟩
  have hBFn : BF.Normal := ⟨fun n hn g => by
    change πF (g * n * g⁻¹) ∈ Z
    rw [map_mul, map_mul, map_inv]
    exact (inferInstance : Z.Normal).conj_mem _ hn _⟩
  have hBF_le_AF : BF ≤ AF := Subgroup.comap_mono hZle
  let D : Subgroup F := ⁅BF, AF⁆ ⊔ ⁅⁅AF, AF⁆, (⊤ : Subgroup F)⁆
  have hDn : D.Normal := inferInstance
  have hD_le_ker : D ≤ πF.ker := by
    refine sup_le ?_ ?_
    · rw [Subgroup.commutator_le]
      intro b hb a ha
      rw [MonoidHom.mem_ker, map_commutatorElement]
      have hmem : ⁅πF b, πF a⁆ ∈ ⁅Z, (⊤ : Subgroup G)⁆ :=
        Subgroup.commutator_mem_commutator hb (Subgroup.mem_top _)
      rw [hZcent, Subgroup.mem_bot] at hmem
      exact hmem
    · rw [Subgroup.commutator_le]
      intro c hc x _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      have hcN' : πF c ∈ ⁅N, N⁆ := by
        have hle : (⁅AF, AF⁆).map πF ≤ ⁅N, N⁆ := by
          rw [Subgroup.map_commutator]
          exact Subgroup.commutator_mono (Subgroup.map_comap_le πF N) (Subgroup.map_comap_le πF N)
        exact hle ⟨c, hc, rfl⟩
      have hmem : ⁅πF c, πF x⁆ ∈ ⁅Z, (⊤ : Subgroup G)⁆ :=
        Subgroup.commutator_mem_commutator (hNcommZ hcN') (Subgroup.mem_top _)
      rw [hZcent, Subgroup.mem_bot] at hmem
      exact hmem
  let Ghat := F ⧸ D
  let qD : F →* Ghat := QuotientGroup.mk' D
  have hqD_surj : Surjective qD := QuotientGroup.mk'_surjective D
  let π : Ghat →* G := QuotientGroup.lift D πF fun d hd => hD_le_ker hd
  have hπ_comp : ∀ w : F, π (qD w) = πF w := fun _ => rfl
  have hπ_surj : Surjective π := fun g => by
    obtain ⟨w, rfl⟩ := hπF_surj g
    exact ⟨qD w, rfl⟩
  let Ahat : Subgroup Ghat := AF.map qD
  let Bhat : Subgroup Ghat := BF.map qD
  have hAhatN : Ahat.Normal := ⟨by
    rintro _ ⟨w, hw, rfl⟩ g
    obtain ⟨x, rfl⟩ := hqD_surj g
    exact ⟨x * w * x⁻¹, hAFn.conj_mem w hw x, by rw [map_mul, map_mul, map_inv]⟩⟩
  have hBhatN : Bhat.Normal := ⟨by
    rintro _ ⟨w, hw, rfl⟩ g
    obtain ⟨x, rfl⟩ := hqD_surj g
    exact ⟨x * w * x⁻¹, hBFn.conj_mem w hw x, by rw [map_mul, map_mul, map_inv]⟩⟩
  have hker_le_Bhat : π.ker ≤ Bhat := by
    intro x hx
    obtain ⟨w, rfl⟩ := hqD_surj x
    refine ⟨w, ?_, rfl⟩
    change πF w ∈ Z
    have h1 : πF w = 1 := hx
    rw [h1]; exact Z.one_mem
  have hAhat_map : Ahat.map π = N := by
    ext g; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact hw
    · intro hg
      obtain ⟨w, rfl⟩ := hπF_surj g
      exact ⟨qD w, ⟨w, hg, rfl⟩, rfl⟩
  have hBhat_map : Bhat.map π = Z := by
    ext g; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact hw
    · intro hg
      obtain ⟨w, rfl⟩ := hπF_surj g
      exact ⟨qD w, ⟨w, hg, rfl⟩, rfl⟩
  have hBhat_le_Ahat : Bhat ≤ Ahat := Subgroup.map_mono hBF_le_AF
  have hAhat_comm_le_Bhat : ⁅Ahat, Ahat⁆ ≤ Bhat := by
    rw [Subgroup.commutator_le]
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    refine ⟨⁅w₁, w₂⁆, ?_, map_commutatorElement qD w₁ w₂⟩
    change πF ⁅w₁, w₂⁆ ∈ Z
    rw [map_commutatorElement]
    exact hNcommZ (Subgroup.commutator_mem_commutator hw₁ hw₂)
  have hBA_bot : ⁅Bhat, Ahat⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
    rw [← map_commutatorElement, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact (le_sup_left : ⁅BF, AF⁆ ≤ D) (Subgroup.commutator_mem_commutator hb ha)
  have hA'G_bot : ⁅⁅Ahat, Ahat⁆, (⊤ : Subgroup Ghat)⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro c hc x _
    have hmap : ⁅Ahat, Ahat⁆ = (⁅AF, AF⁆).map qD := (Subgroup.map_commutator AF AF qD).symm
    rw [hmap] at hc
    obtain ⟨w, hw, rfl⟩ := hc
    obtain ⟨y, rfl⟩ := hqD_surj x
    rw [← map_commutatorElement, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact (le_sup_right : ⁅⁅AF, AF⁆, (⊤ : Subgroup F)⁆ ≤ D)
      (Subgroup.commutator_mem_commutator hw (Subgroup.mem_top y))
  -- Exponent p on Ahat':
  have hexp : ∀ z : (⁅Ahat, Ahat⁆ : Subgroup Ghat), z ^ p = 1 := by
    have hle : ⁅Ahat, Ahat⁆ ≤
        { carrier := {x : Ghat | x ∈ ⁅Ahat, Ahat⁆ ∧ x ^ p = 1}
          one_mem' := ⟨Subgroup.one_mem _, one_pow p⟩
          mul_mem' := fun {x y} hx hy => by
            refine ⟨Subgroup.mul_mem _ hx.1 hy.1, ?_⟩
            have hcomm : Commute x y := by
              rw [commute_iff_eq]
              have h1 := hA'G_bot ▸ Subgroup.commutator_mem_commutator hx.1 (Subgroup.mem_top y)
              exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h1)
            rw [hcomm.mul_pow, hx.2, hy.2, one_mul]
          inv_mem' := fun {x} hx => ⟨Subgroup.inv_mem _ hx.1, by rw [inv_pow, hx.2, inv_one]⟩ } := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      refine ⟨Subgroup.commutator_mem_commutator ha hb, ?_⟩
      -- Since Ahat' is central in Ghat, ⁅a, b⁆^p = ⁅a^p, b⁆ = 1 because a^p ∈ Bhat and [Bhat, Ahat] = 1
      have hpow : ∀ n : ℕ, ⁅a, b⁆ ^ n = ⁅a ^ n, b⁆ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, pow_succ, ih]
          have h1 : ⁅a ^ n * a, b⁆ = (a ^ n * ⁅a, b⁆ * (a ^ n)⁻¹) * ⁅a ^ n, b⁆ := by
            simp only [commutatorElement_def]; group
          rw [h1]
          have hcent : a ^ n * ⁅a, b⁆ * (a ^ n)⁻¹ = ⁅a, b⁆ := by
            have hc := hA'G_bot ▸ Subgroup.commutator_mem_commutator
              (Subgroup.commutator_mem_commutator ha hb) (Subgroup.mem_top (a ^ n))
            have hcomm := commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc)
            calc a ^ n * ⁅a, b⁆ * (a ^ n)⁻¹ = (⁅a, b⁆ * a ^ n) * (a ^ n)⁻¹ := by rw [hcomm]
              _ = ⁅a, b⁆ := by group
          rw [hcent]
          have hcomm2 : ⁅a ^ n, b⁆ * ⁅a, b⁆ = ⁅a, b⁆ * ⁅a ^ n, b⁆ := by
            have hc := hA'G_bot ▸ Subgroup.commutator_mem_commutator
              (Subgroup.commutator_mem_commutator (Ahat.pow_mem ha n) hb) (Subgroup.mem_top ⁅a, b⁆)
            exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc)
          exact hcomm2
      rw [hpow p]
      have hap : a ^ p ∈ Bhat := by
        obtain ⟨w, hw, rfl⟩ := ha
        refine ⟨w ^ p, ?_, map_pow qD w p⟩
        change πF (w ^ p) ∈ Z
        rw [map_pow]
        exact hMexp ⟨πF w, hw⟩
      exact Subgroup.mem_bot.mp (hBA_bot ▸ Subgroup.commutator_mem_commutator hap hb)
    intro z
    apply Subtype.ext
    exact (hle z.2).2
  -- Universal property via Kaloujnine-Krasner + Heisenberg!
  refine ⟨Ghat, inferInstance, π, Ahat, Bhat, inferInstance, inferInstance,
    hπ_surj, hker_le_Bhat, hAhat_map, hBhat_map, hBhat_le_Ahat,
    hAhat_comm_le_Bhat, hBA_bot, hA'G_bot, hexp, ?_⟩
  intro M _ _ _ toM htoM_ker β hβ_inv hβ_alt
  -- Step 1: Build Gbar = G ⧸ Z, Msub = N.map qZ ≤ Gbar, and an isomorphism Msub ≃* Multiplicative M
  let Gbar := G ⧸ Z
  let qZ : G →* Gbar := QuotientGroup.mk' Z
  have hqZ_surj : Surjective qZ := QuotientGroup.mk'_surjective Z
  let Msub : Subgroup Gbar := N.map qZ
  have hMsubN : Msub.Normal := ⟨by
    rintro _ ⟨n, hn, rfl⟩ g
    obtain ⟨x, rfl⟩ := hqZ_surj g
    exact ⟨x * n * x⁻¹, (inferInstance : N.Normal).conj_mem n hn x, by rw [map_mul, map_mul, map_inv]⟩⟩
  -- Note: qZ ∘ π : Ghat →* Gbar has kernel Bhat and maps Ahat onto Msub!
  have hqZπ_ker : (qZ.comp π).ker = Bhat := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    constructor
    · intro hx
      have hmem : π x ∈ Bhat.map π := hBhat_map.symm ▸ hx
      obtain ⟨b, hb, hbx⟩ := hmem
      have hk : b⁻¹ * x ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hbx, inv_mul_cancel]
      have hbx' : x = b * (b⁻¹ * x) := by group
      rw [hbx']
      exact Bhat.mul_mem hb (hker_le_Bhat hk)
    · intro hx
      exact hBhat_map ▸ (⟨x, hx, rfl⟩ : π x ∈ Bhat.map π)
  -- Build hom ψM : Msub →* Multiplicative M sending qZ (π a) ↦ toM a
  have hAhat_to_Msub : ∀ m : Msub, ∃ a : Ahat, qZ (π a.1) = m.1 := by
    rintro ⟨y, ⟨n, hn, rfl⟩⟩
    have : n ∈ Ahat.map π := hAhat_map.symm ▸ hn
    obtain ⟨a, ha, rfl⟩ := this
    exact ⟨⟨a, ha⟩, rfl⟩
  choose liftA hliftA using hAhat_to_Msub
  have hψM_indep : ∀ (a₁ a₂ : Ahat), qZ (π a₁.1) = qZ (π a₂.1) → toM a₁ = toM a₂ := by
    intro a₁ a₂ heq
    have hdiff : a₁.1 * a₂.1⁻¹ ∈ (qZ.comp π).ker := by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_inv, map_mul, map_inv, heq, mul_inv_cancel]
    rw [hqZπ_ker] at hdiff
    have h1 : toM (a₁ * a₂⁻¹) = 1 := by
      rw [← MonoidHom.mem_ker, htoM_ker]
      exact hdiff
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  let ψM : Msub →* Multiplicative M :=
    { toFun := fun m => toM (liftA m)
      map_one' := by
        have h1 : qZ (π (liftA 1).1) = qZ (π (1 : Ahat).1) := by
          rw [hliftA 1]; simp
        rw [hψM_indep (liftA 1) 1 h1, map_one]
      map_mul' := fun m₁ m₂ => by
        have h1 : qZ (π (liftA (m₁ * m₂)).1) = qZ (π ((liftA m₁ * liftA m₂ : Ahat)).1) := by
          rw [hliftA (m₁ * m₂), Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul,
            hliftA m₁, hliftA m₂]
        rw [hψM_indep _ _ h1, map_mul] }
  have hψM_apply : ∀ a : Ahat, ψM ⟨qZ (π a.1), ⟨π a.1, hAhat_map ▸ ⟨a.1, a.2, rfl⟩, rfl⟩⟩ = toM a := by
    intro a
    exact hψM_indep (liftA ⟨qZ (π a.1), _⟩) a (hliftA _)
  -- Step 2: Construct γ with γ x y - γ y x = β x y and Heisenberg group Heis γ
  obtain ⟨γ, hγ⟩ := exists_bilinear_sub_eq_alt β hβ_alt
  -- Step 3: Build Wreath (Heis γ) (Gbar ⧸ Msub) and Kaloujnine-Krasner embedding
  let Q0 := Gbar ⧸ Msub
  have hs_ex : ∀ q : Q0, ∃ g : Gbar, QuotientGroup.mk g = q := QuotientGroup.mk_surjective
  choose s hs using hs_ex
  let ι : Gbar →* Wreath Msub Q0 := kkEmbed Msub s hs
  let projH : Wreath (Heis γ) Q0 →* Wreath (Multiplicative M) Q0 := Wreath.map (Heis.proj γ)
  let mapM : Wreath Msub Q0 →* Wreath (Multiplicative M) Q0 := Wreath.map ψM
  -- Fiber product Eβ = {(g, w) : Gbar × Wreath (Heis γ) Q0 | mapM (ι g) = projH w}
  let Eβ : Subgroup (Gbar × Wreath (Heis γ) Q0) :=
    { carrier := {p | mapM (ι p.1) = projH p.2}
      one_mem' := by simp
      mul_mem' := fun {p₁ p₂} h₁ h₂ => by
        change mapM (ι (p₁.1 * p₂.1)) = projH (p₁.2 * p₂.2)
        rw [map_mul, map_mul, map_mul, h₁, h₂]
      inv_mem' := fun {p} h => by
        change mapM (ι p.1⁻¹) = projH p.2⁻¹
        rw [map_inv, map_inv, map_inv, h] }
  let pr1 : Eβ →* Gbar := (MonoidHom.fst Gbar _).comp Eβ.subtype
  have hpr1_surj : Surjective pr1 := by
    intro g
    obtain ⟨w, hw⟩ := Wreath.map_surjective (Q := Q0) (Heis.proj_surjective γ) (mapM (ι g))
    exact ⟨⟨(g, w), hw.symm⟩, rfl⟩
  -- Step 4: Lift qZ : G → Gbar to σ : G → Eβ and define φF : F →* Eβ
  choose liftE hliftE using fun g : G => hpr1_surj (qZ g)
  let φF : F →* Eβ := FreeGroup.lift liftE
  have hpr1_φF : ∀ w : F, pr1 (φF w) = qZ (πF w) := by
    intro w
    change (pr1.comp φF) w = (qZ.comp πF) w
    congr 1
    apply FreeGroup.ext_hom
    intro g
    simp [φF, πF, FreeGroup.lift_apply_of, hliftE]
  -- Step 5: Verify φF kills D = ⁅BF, AF⁆ ⊔ ⁅⁅AF, AF⁆, ⊤⁆
  have hφF_AF : ∀ a ∈ AF, (φF a).1.2.q = 1 := by
    intro a ha
    have heq : (mapM (ι (φF a).1.1)).q = (projH (φF a).1.2).q := congrArg Wreath.q (φF a).2
    change QuotientGroup.mk (pr1 (φF a)) = (φF a).1.2.q at heq
    rw [← heq, hpr1_φF a]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨πF a, ha, rfl⟩
  have hφF_BF : ∀ b ∈ BF, (φF b).1.2.q = 1 ∧ ∀ r : Q0, ((φF b).1.2.fn r).fst = 0 := by
    intro b hb
    have h1 : (φF b).1.1 = 1 := by
      change pr1 (φF b) = 1
      rw [hpr1_φF b]
      exact (QuotientGroup.eq_one_iff _).mpr hb
    have heq : projH (φF b).1.2 = 1 := by rw [← (φF b).2, h1, map_one, map_one]
    refine ⟨congrArg Wreath.q heq, fun r => ?_⟩
    have hr := congrFun (congrArg Wreath.fn heq) r
    exact hr
  have hφF_comm_A : ∀ (a₁ a₂ : F) (ha₁ : a₁ ∈ AF) (ha₂ : a₂ ∈ AF),
      (φF ⁅a₁, a₂⁆).1.1 = 1 ∧
      (φF ⁅a₁, a₂⁆).1.2.q = 1 ∧
      ∀ r : Q0, (φF ⁅a₁, a₂⁆).1.2.fn r =
        ⟨0, β (Multiplicative.toAdd (toM ⟨qD a₁, ⟨a₁, ha₁, rfl⟩⟩))
              (Multiplicative.toAdd (toM ⟨qD a₂, ⟨a₂, ha₂, rfl⟩⟩))⟩ := by
    intro a₁ a₂ ha₁ ha₂
    have hq1 : (φF a₁).1.2.q = 1 := hφF_AF a₁ ha₁
    have hq2 : (φF a₂).1.2.q = 1 := hφF_AF a₂ ha₂
    have h1 : (φF ⁅a₁, a₂⁆).1.1 = 1 := by
      change pr1 (φF ⁅a₁, a₂⁆) = 1
      rw [hpr1_φF, map_commutatorElement, map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (hNcommZ (Subgroup.commutator_mem_commutator ha₁ ha₂))
    have hq12 : (φF ⁅a₁, a₂⁆).1.2.q = 1 := by
      rw [map_commutatorElement]
      change (⁅(φF a₁).1.2, (φF a₂).1.2⁆).q = 1
      simp only [commutatorElement_def]
      change (φF a₁).1.2.q * (φF a₂).1.2.q * ((φF a₁).1.2.q)⁻¹ * ((φF a₂).1.2.q)⁻¹ = 1
      rw [hq1, hq2]; simp
    refine ⟨h1, hq12, fun r => ?_⟩
    -- Since both q-components are 1, the commutator in Wreath is pointwise in Heis γ!
    have hpt : (φF ⁅a₁, a₂⁆).1.2.fn r = ⁅(φF a₁).1.2.fn r, (φF a₂).1.2.fn r⁆ := by
      have hcomm : (φF ⁅a₁, a₂⁆).1.2 = ⁅(φF a₁).1.2, (φF a₂).1.2⁆ := by
        rw [map_commutatorElement]; rfl
      rw [hcomm]
      simp only [commutatorElement_def]
      change (((φF a₁).1.2.fn r * (φF a₂).1.2.fn (r * (φF a₁).1.2.q)) *
        ((φF a₁).1.2.fn ((r * ((φF a₁).1.2.q * (φF a₂).1.2.q)) * ((φF a₁).1.2.q)⁻¹))⁻¹) *
        ((φF a₂).1.2.fn ((r * ((φF a₁).1.2.q * (φF a₂).1.2.q * ((φF a₁).1.2.q)⁻¹)) * ((φF a₂).1.2.q)⁻¹))⁻¹ = _
      rw [hq1, hq2]
      simp [mul_one, inv_one]
    rw [hpt, Heis.commutator_eq, hγ]
    congr 1
    -- Identify ((φF aᵢ).1.2.fn r).fst with the conjugate of toM (qD aᵢ) by s r!
    have hfst : ∀ (a : F) (ha : a ∈ AF) (gHat : Ghat),
        qZ (π gHat) = s r →
        ((φF a).1.2.fn r).fst =
          Multiplicative.toAdd (toM ⟨gHat * qD a * gHat⁻¹,
            hAhatN.conj_mem (qD a) ⟨a, ha, rfl⟩ gHat⟩) := by
      intro a ha gHat hgHat
      have heq := congrFun (congrArg Wreath.fn (φF a).2) r
      change ψM ((ι (pr1 (φF a))).fn r) = Multiplicative.ofAdd ((φF a).1.2.fn r).fst at heq
      rw [← toAdd_ofAdd ((φF a).1.2.fn r).fst, ← heq]
      have hqm : QuotientGroup.mk (pr1 (φF a)) = (1 : Q0) := by
        rw [hpr1_φF a]
        exact (QuotientGroup.eq_one_iff _).mpr ⟨πF a, ha, rfl⟩
      have hval : ((ι (pr1 (φF a))).fn r).1 =
          qZ (π (gHat * qD a * gHat⁻¹)) := by
        change s r * pr1 (φF a) * (s (r * QuotientGroup.mk (pr1 (φF a))))⁻¹ = _
        rw [hqm, mul_one, hpr1_φF a, ← hgHat, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
          hπ_comp a]
      have hsub : (ι (pr1 (φF a))).fn r =
          ⟨qZ (π (gHat * qD a * gHat⁻¹)),
            ⟨π (gHat * qD a * gHat⁻¹),
              hAhat_map ▸ ⟨gHat * qD a * gHat⁻¹, hAhatN.conj_mem (qD a) ⟨a, ha, rfl⟩ gHat, rfl⟩,
              rfl⟩⟩ := Subtype.ext hval
      rw [hsub]
      exact congrArg Multiplicative.toAdd
        (hψM_apply ⟨gHat * qD a * gHat⁻¹, hAhatN.conj_mem (qD a) ⟨a, ha, rfl⟩ gHat⟩)
    obtain ⟨g0, hg0⟩ := hqZ_surj (s r)
    obtain ⟨gHat, hgHat⟩ := hπ_surj g0
    have hqπ : qZ (π gHat) = s r := by rw [hgHat, hg0]
    rw [hfst a₁ ha₁ gHat hqπ, hfst a₂ ha₂ gHat hqπ]
    have hinv_eq : ∀ (x : Ahat),
        (⟨gHat * x.1 * gHat⁻¹, hAhatN.conj_mem x.1 x.2 gHat⟩ : Ahat) =
        ⟨(gHat⁻¹)⁻¹ * x.1 * gHat⁻¹, hAhatN.conj_mem' x.1 x.2 gHat⁻¹⟩ := by
      intro x
      apply Subtype.ext
      change gHat * x.1 * gHat⁻¹ = (gHat⁻¹)⁻¹ * x.1 * gHat⁻¹
      rw [inv_inv]
    rw [hinv_eq ⟨qD a₁, ⟨a₁, ha₁, rfl⟩⟩, hinv_eq ⟨qD a₂, ⟨a₂, ha₂, rfl⟩⟩]
    exact hβ_inv ⟨qD a₁, ⟨a₁, ha₁, rfl⟩⟩ ⟨qD a₂, ⟨a₂, ha₂, rfl⟩⟩ gHat⁻¹
  have hD_le_kerφ : D ≤ φF.ker := by
    refine sup_le ?_ ?_
    · rw [Subgroup.commutator_le]
      intro b hb a ha
      rw [MonoidHom.mem_ker]
      apply Subtype.ext; apply Prod.ext
      · change pr1 (φF ⁅b, a⁆) = 1
        rw [hpr1_φF, map_commutatorElement]
        have hbZ : πF b ∈ Z := hb
        have hmem := hZcent ▸ Subgroup.commutator_mem_commutator hbZ (Subgroup.mem_top (πF a))
        rw [Subgroup.mem_bot.mp hmem, map_one]
      · obtain ⟨hqb, hfb⟩ := hφF_BF b hb
        have hqa := hφF_AF a ha
        have hcomm : (φF ⁅b, a⁆).1.2 = ⁅(φF b).1.2, (φF a).1.2⁆ := by
          rw [map_commutatorElement]; rfl
        rw [hcomm]
        apply Wreath.ext
        · funext r
          simp only [commutatorElement_def]
          change (((φF b).1.2.fn r * (φF a).1.2.fn (r * (φF b).1.2.q)) *
            ((φF b).1.2.fn ((r * ((φF b).1.2.q * (φF a).1.2.q)) * ((φF b).1.2.q)⁻¹))⁻¹) *
            ((φF a).1.2.fn ((r * ((φF b).1.2.q * (φF a).1.2.q * ((φF b).1.2.q)⁻¹)) * ((φF a).1.2.q)⁻¹))⁻¹ = 1
          rw [hqb, hqa]
          simp only [mul_one, one_mul, inv_one]
          have hbe : (φF b).1.2.fn r = ⟨0, ((φF b).1.2.fn r).snd⟩ :=
            Heis.ext (hfb r) rfl
          rw [hbe]
          have hc := Heis.mul_center_comm ((φF a).1.2.fn r) ((φF b).1.2.fn r).snd
          calc (⟨0, ((φF b).1.2.fn r).snd⟩ * (φF a).1.2.fn r) *
                (⟨0, ((φF b).1.2.fn r).snd⟩)⁻¹ * ((φF a).1.2.fn r)⁻¹
              = ((φF a).1.2.fn r * ⟨0, ((φF b).1.2.fn r).snd⟩) *
                (⟨0, ((φF b).1.2.fn r).snd⟩)⁻¹ * ((φF a).1.2.fn r)⁻¹ := by rw [hc]
            _ = 1 := by group
        · simp only [commutatorElement_def]
          change (φF b).1.2.q * (φF a).1.2.q * ((φF b).1.2.q)⁻¹ * ((φF a).1.2.q)⁻¹ = 1
          rw [hqb, hqa]; simp
    · rw [Subgroup.commutator_le]
      intro c hc x _
      -- Any c ∈ ⁅AF, AF⁆ maps into constant central elements of Eβ!
      have hconst : ∀ z ∈ ⁅AF, AF⁆,
          (φF z).1.1 = 1 ∧ (φF z).1.2.q = 1 ∧
          ∃ t : ZMod p, ∀ r : Q0, (φF z).1.2.fn r = ⟨0, t⟩ := by
        let Csub : Subgroup F :=
          { carrier := {z | (φF z).1.1 = 1 ∧ (φF z).1.2.q = 1 ∧
              ∃ t : ZMod p, ∀ r : Q0, (φF z).1.2.fn r = ⟨0, t⟩}
            one_mem' := ⟨rfl, rfl, 0, fun _ => rfl⟩
            mul_mem' := by
              rintro u v ⟨hu1, huq, tu, htu⟩ ⟨hv1, hvq, tv, htv⟩
              refine ⟨by rw [map_mul]; change (φF u).1.1 * (φF v).1.1 = 1; rw [hu1, hv1, mul_one],
                by rw [map_mul]; change (φF u).1.2.q * (φF v).1.2.q = 1; rw [huq, hvq, mul_one],
                tu + tv, fun r => ?_⟩
              rw [map_mul]
              change (φF u).1.2.fn r * (φF v).1.2.fn (r * (φF u).1.2.q) = ⟨0, tu + tv⟩
              rw [huq, mul_one, htu r, htv r]
              apply Heis.ext <;> simp [Heis.mul_fst, Heis.mul_snd]
            inv_mem' := by
              rintro u ⟨hu1, huq, tu, htu⟩
              refine ⟨by rw [map_inv]; change ((φF u).1.1)⁻¹ = 1; rw [hu1, inv_one],
                by rw [map_inv]; change ((φF u).1.2.q)⁻¹ = 1; rw [huq, inv_one],
                -tu, fun r => ?_⟩
              rw [map_inv]
              change ((φF u).1.2.fn (r * ((φF u).1.2.q)⁻¹))⁻¹ = ⟨0, -tu⟩
              rw [huq, inv_one, mul_one, htu r]
              apply Heis.ext <;> simp [Heis.inv_fst, Heis.inv_snd] }
        have hle : ⁅AF, AF⁆ ≤ Csub := by
          rw [Subgroup.commutator_le]
          intro a₁ ha₁ a₂ ha₂
          obtain ⟨h1, hq, hfn⟩ := hφF_comm_A a₁ a₂ ha₁ ha₂
          exact ⟨h1, hq, _, hfn⟩
        exact fun z hz => hle hz
      obtain ⟨hc1, hcq, t, ht⟩ := hconst c hc
      rw [MonoidHom.mem_ker]
      apply Subtype.ext; apply Prod.ext
      · rw [map_commutatorElement]
        change ⁅(φF c).1.1, (φF x).1.1⁆ = 1
        rw [hc1]; simp
      · have hcomm : (φF ⁅c, x⁆).1.2 = ⁅(φF c).1.2, (φF x).1.2⁆ := by
          rw [map_commutatorElement]; rfl
        rw [hcomm]
        have hmul_comm : (φF c).1.2 * (φF x).1.2 = (φF x).1.2 * (φF c).1.2 := by
          apply Wreath.ext
          · funext r
            change (φF c).1.2.fn r * (φF x).1.2.fn (r * (φF c).1.2.q) =
              (φF x).1.2.fn r * (φF c).1.2.fn (r * (φF x).1.2.q)
            rw [hcq, mul_one, ht r, ht (r * (φF x).1.2.q)]
            exact (Heis.mul_center_comm _ t).symm
          · change (φF c).1.2.q * (φF x).1.2.q = (φF x).1.2.q * (φF c).1.2.q
            rw [hcq, one_mul, mul_one]
        exact commutatorElement_eq_one_iff_mul_comm.mpr hmul_comm
  -- Step 6: Factor φF through Ghat = F ⧸ D and extract lam : ⁅Ahat, Ahat⁆ →* Multiplicative (ZMod p)
  let φhat : Ghat →* Eβ := QuotientGroup.lift D φF fun d hd => hD_le_kerφ hd
  have hφhat_A' : ∀ z ∈ ⁅Ahat, Ahat⁆,
      (φhat z).1.2.q = 1 ∧ ((φhat z).1.2.fn 1).fst = 0 := by
    have hmap : ⁅Ahat, Ahat⁆ = (⁅AF, AF⁆).map qD := (Subgroup.map_commutator AF AF qD).symm
    intro z hz
    rw [hmap] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    let Csub : Subgroup F :=
      { carrier := {u | (φF u).1.2.q = 1 ∧ ((φF u).1.2.fn 1).fst = 0}
        one_mem' := ⟨rfl, rfl⟩
        mul_mem' := by
          rintro u v ⟨huq, huf⟩ ⟨hvq, hvf⟩
          refine ⟨by rw [map_mul]; change (φF u).1.2.q * (φF v).1.2.q = 1; rw [huq, hvq, mul_one], ?_⟩
          rw [map_mul]
          change ((φF u).1.2.fn 1).fst + ((φF v).1.2.fn (1 * (φF u).1.2.q)).fst = 0
          rw [huq, mul_one, huf, hvf, add_zero]
        inv_mem' := by
          rintro u ⟨huq, huf⟩
          refine ⟨by rw [map_inv]; change ((φF u).1.2.q)⁻¹ = 1; rw [huq, inv_one], ?_⟩
          rw [map_inv]
          change -((φF u).1.2.fn (1 * ((φF u).1.2.q)⁻¹)).fst = 0
          rw [huq, inv_one, mul_one, huf, neg_zero] }
    have hle : ⁅AF, AF⁆ ≤ Csub := by
      rw [Subgroup.commutator_le]
      intro a₁ ha₁ a₂ ha₂
      obtain ⟨_, hq, hfn⟩ := hφF_comm_A a₁ a₂ ha₁ ha₂
      refine ⟨hq, ?_⟩
      rw [hfn 1]
    exact hle hw
  let lam : (⁅Ahat, Ahat⁆ : Subgroup Ghat) →* Multiplicative (ZMod p) :=
    { toFun := fun z => Multiplicative.ofAdd ((φhat z.1).1.2.fn 1).snd
      map_one' := rfl
      map_mul' := fun z₁ z₂ => by
        obtain ⟨hq1, hf1⟩ := hφhat_A' z₁.1 z₁.2
        obtain ⟨_, hf2⟩ := hφhat_A' z₂.1 z₂.2
        change Multiplicative.ofAdd ((φhat (z₁.1 * z₂.1)).1.2.fn 1).snd =
          Multiplicative.ofAdd (((φhat z₁.1).1.2.fn 1).snd + ((φhat z₂.1).1.2.fn 1).snd)
        rw [map_mul]
        change Multiplicative.ofAdd
          (((φhat z₁.1).1.2.fn 1 * (φhat z₂.1).1.2.fn (1 * (φhat z₁.1).1.2.q)).snd) = _
        rw [hq1, mul_one, Heis.mul_snd, hf1, hf2]
        simp }
  refine ⟨lam, fun a₁ a₂ => ?_⟩
  obtain ⟨w₁, hw₁, ha₁⟩ := a₁.2
  obtain ⟨w₂, hw₂, ha₂⟩ := a₂.2
  have heq_a1 : a₁ = ⟨qD w₁, ⟨w₁, hw₁, rfl⟩⟩ := Subtype.ext ha₁.symm
  have heq_a2 : a₂ = ⟨qD w₂, ⟨w₂, hw₂, rfl⟩⟩ := Subtype.ext ha₂.symm
  subst heq_a1; subst heq_a2
  change ((φhat ⁅qD w₁, qD w₂⁆).1.2.fn 1).snd = _
  have h1 : φhat ⁅qD w₁, qD w₂⁆ = φF ⁅w₁, w₂⁆ := by
    rw [← map_commutatorElement]; rfl
  rw [h1]
  obtain ⟨_, _, hfn⟩ := hφF_comm_A w₁ w₂ hw₁ hw₂
  rw [hfn 1]

end FreeCover

end UniversalCover

end NSSoluble

end Part5a

section Part5b

open Function Subgroup
open scoped commutatorElement

namespace NSSoluble

section QuadMap

universe u

lemma listProd_succ' {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    listProd f = listProd (fun i : Fin n => f i.castSucc) * f (Fin.last n) := by
  unfold listProd
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

private lemma coe_listProd_subgroup {G : Type*} [Group G] (H : Subgroup G) {n : ℕ} (f : Fin n → H) :
    ((listProd f : H) : G) = listProd (fun j => (f j : G)) :=
  map_listProd H.subtype f

/-! ### Helper: `ZMod p`-module structure on an additive group of exponent `p` -/

section ZModExp

variable {p : ℕ} [Fact p.Prime]

/-- Equip an additive abelian group of exponent `p` with a `ZMod p`-module structure. -/
def zmodModuleOfExp {A : Type*} [AddCommGroup A] (hexp : ∀ a : A, p • a = 0) :
    Module (ZMod p) A where
  smul c a := c.val • a
  one_smul a := by
    change (1 : ZMod p).val • a = a
    rw [ZMod.val_one, one_nsmul]
  mul_smul c₁ c₂ a := by
    change (c₁ * c₂).val • a = c₁.val • (c₂.val • a)
    rw [ZMod.val_mul, ← mul_nsmul, mul_comm c₂.val c₁.val]
    have hmod : ∀ n : ℕ, (n % p) • a = n • a := by
      intro n
      have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
      calc (n % p) • a = (n / p) • (p • a) + (n % p) • a := by rw [hexp, smul_zero, zero_add]
        _ = (p * (n / p) + n % p) • a := by rw [← mul_nsmul, mul_comm p, add_nsmul]
        _ = n • a := by rw [hdiv]
    exact hmod (c₁.val * c₂.val)
  smul_zero c := nsmul_zero c.val
  smul_add c a b := nsmul_add a b c.val
  add_smul c₁ c₂ a := by
    change (c₁ + c₂).val • a = c₁.val • a + c₂.val • a
    rw [ZMod.val_add, ← add_nsmul]
    have hmod : ∀ n : ℕ, (n % p) • a = n • a := by
      intro n
      have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
      calc (n % p) • a = (n / p) • (p • a) + (n % p) • a := by rw [hexp, smul_zero, zero_add]
        _ = (p * (n / p) + n % p) • a := by rw [← mul_nsmul, mul_comm p, add_nsmul]
        _ = n • a := by rw [hdiv]
    exact hmod (c₁.val + c₂.val)
  zero_smul a := by
    change (0 : ZMod p).val • a = 0
    rw [ZMod.val_zero, zero_nsmul]

/-- Any `AddMonoidHom` between `ZMod p`-modules is automatically `ZMod p`-linear. -/
def addHomToZModLinear {A B : Type*} [AddCommGroup A] [Module (ZMod p) A]
    [AddCommGroup B] [Module (ZMod p) B] (f : A →+ B) : A →ₗ[ZMod p] B where
  toFun := f
  map_add' := f.map_add
  map_smul' c a := by
    simp only [RingHom.id_apply]
    have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
    rw [hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact map_nsmul f c.val a

end ZModExp

/-! ### Central-commutator identities and Lemma 6.3 (`lem1`) -/

section CentralComm

variable {G : Type*} [Group G]

/-- Right action of `Gbar = G ⧸ B` on `A` by conjugation, when `[B, A] = 1`. -/
noncomputable def conjRA {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) (g : G ⧸ B) : A :=
  let x : G := Quotient.out g
  ⟨x⁻¹ * (a : G) * x, (inferInstance : A.Normal).conj_mem' a.1 a.2 x⟩

lemma conjRA_mk {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) (x : G) :
    (conjRA hBA a (QuotientGroup.mk x) : G) = x⁻¹ * (a : G) * x := by
  dsimp only [conjRA]
  have hrel : (Quotient.out (QuotientGroup.mk x : G ⧸ B))⁻¹ * x ∈ B := by
    rw [← QuotientGroup.eq]
    exact Quotient.out_eq (QuotientGroup.mk x)
  set y := Quotient.out (QuotientGroup.mk x : G ⧸ B)
  have hcomm : (y⁻¹ * x) * (x⁻¹ * (a : G) * x) = (x⁻¹ * (a : G) * x) * (y⁻¹ * x) :=
    commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hBA ▸ Subgroup.commutator_mem_commutator hrel
        ((inferInstance : A.Normal).conj_mem' a.1 a.2 x)))
  calc y⁻¹ * (a : G) * y
      = (y⁻¹ * x) * (x⁻¹ * (a : G) * x) * (y⁻¹ * x)⁻¹ := by group
    _ = ((x⁻¹ * (a : G) * x) * (y⁻¹ * x)) * (y⁻¹ * x)⁻¹ := by rw [hcomm]
    _ = x⁻¹ * (a : G) * x := by group

lemma conjRA_one {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) : conjRA hBA a 1 = a := by
  apply Subtype.ext
  change (conjRA hBA a (QuotientGroup.mk 1) : G) = a
  rw [conjRA_mk]; group

lemma conjRA_one_left {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (g : G ⧸ B) : conjRA hBA 1 g = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  apply Subtype.ext
  rw [conjRA_mk]; simp

lemma conjRA_mul_act {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) (g₁ g₂ : G ⧸ B) :
    conjRA hBA (conjRA hBA a g₁) g₂ = conjRA hBA a (g₁ * g₂) := by
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective g₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective g₂
  apply Subtype.ext
  rw [← QuotientGroup.mk_mul, conjRA_mk, conjRA_mk, conjRA_mk]
  group

lemma conjRA_mul_left {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a₁ a₂ : A) (g : G ⧸ B) :
    conjRA hBA (a₁ * a₂) g = conjRA hBA a₁ g * conjRA hBA a₂ g := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  apply Subtype.ext
  simp only [Subgroup.coe_mul, conjRA_mk]
  group

lemma conjRA_inv_left {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) (g : G ⧸ B) :
    conjRA hBA a⁻¹ g = (conjRA hBA a g)⁻¹ := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  apply Subtype.ext
  simp only [Subgroup.coe_inv, conjRA_mk]
  group

/-- Evaluate a signed word `L : List (Gbar × Bool)` in `MonoidAlgebra ℤ Gbar`. -/
noncomputable def evalAlg {Gbar : Type*} [Group Gbar] (L : List (Gbar × Bool)) : MonoidAlgebra ℤ Gbar :=
  (L.map fun p => MonoidAlgebra.single p.1 (if p.2 then (1 : ℤ) else -1)).sum

lemma evalAlg_nil {Gbar : Type*} [Group Gbar] : evalAlg ([] : List (Gbar × Bool)) = 0 := rfl

lemma evalAlg_cons {Gbar : Type*} [Group Gbar] (p : Gbar × Bool) (L : List (Gbar × Bool)) :
    evalAlg (p :: L) = MonoidAlgebra.single p.1 (if p.2 then (1 : ℤ) else -1) + evalAlg L := rfl

lemma evalAlg_append {Gbar : Type*} [Group Gbar] (L₁ L₂ : List (Gbar × Bool)) :
    evalAlg (L₁ ++ L₂) = evalAlg L₁ + evalAlg L₂ := by
  simp [evalAlg]

lemma exists_list_evalAlg {Gbar : Type*} [Group Gbar] [Finite Gbar] (r : MonoidAlgebra ℤ Gbar) :
    ∃ L : List (Gbar × Bool), evalAlg L = r := by
  induction r using RightAct.monoidAlgebra_ind with
  | h0 => exact ⟨[], rfl⟩
  | hadd a b iha ihb =>
    obtain ⟨La, rfl⟩ := iha
    obtain ⟨Lb, rfl⟩ := ihb
    exact ⟨La ++ Lb, evalAlg_append La Lb⟩
  | hsingle g z =>
    refine ⟨List.replicate z.natAbs (g, decide (0 ≤ z)), ?_⟩
    have hrep : ∀ (n : ℕ) (b : Bool),
        evalAlg (List.replicate n (g, b)) = MonoidAlgebra.single g (if b then (n : ℤ) else -(n : ℤ)) := by
      intro n b
      induction n with
      | zero => simp [evalAlg]
      | succ n ih =>
        rw [List.replicate_succ, evalAlg_cons, ih]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, ← MonoidAlgebra.single_add]
          congr 1; push_cast; ring
        · simp only [↓reduceIte, ← MonoidAlgebra.single_add]
          congr 1; push_cast; ring
    rw [hrep]
    by_cases hz : 0 ≤ z
    · simp [hz, Int.natAbs_of_nonneg hz]
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1
      omega

/-- Evaluate a signed word `L : List (Gbar × Bool)` as a product of conjugates of `a ∈ A`. -/
noncomputable def evalProd {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) (L : List ((G ⧸ B) × Bool)) : A :=
  (L.map fun p => if p.2 then conjRA hBA a p.1 else (conjRA hBA a p.1)⁻¹).prod

lemma evalProd_nil {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) : evalProd hBA a [] = 1 := rfl

lemma evalProd_cons {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) (p : (G ⧸ B) × Bool) (L : List ((G ⧸ B) × Bool)) :
    evalProd hBA a (p :: L) =
      (if p.2 then conjRA hBA a p.1 else (conjRA hBA a p.1)⁻¹) * evalProd hBA a L := rfl

lemma evalProd_append {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (a : A) (L₁ L₂ : List ((G ⧸ B) × Bool)) :
    evalProd hBA a (L₁ ++ L₂) = evalProd hBA a L₁ * evalProd hBA a L₂ := by
  simp [evalProd]

/-- Central-commutator rules inside `A` when `⁅⁅A, A⁆, ⊤⁆ = ⊥`. -/
lemma comm_mul_right_of_central {A : Subgroup G}
    (hA' : ⁅⁅A, A⁆, (⊤ : Subgroup G)⁆ = ⊥) {x y z : G} (hx : x ∈ A) (_ : y ∈ A) (hz : z ∈ A) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  have h1 : ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
    simp only [commutatorElement_def]; group
  have hc := hA' ▸ Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator hx hz) (Subgroup.mem_top y)
  have hcomm := commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc)
  rw [h1]
  congr 1
  calc y * ⁅x, z⁆ * y⁻¹ = (⁅x, z⁆ * y) * y⁻¹ := by rw [hcomm]
    _ = ⁅x, z⁆ := by group

lemma comm_mul_left_of_central {A : Subgroup G}
    (hA' : ⁅⁅A, A⁆, (⊤ : Subgroup G)⁆ = ⊥) {x y z : G} (_ : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  have h1 : ⁅x * y, z⁆ = (x * ⁅y, z⁆ * x⁻¹) * ⁅x, z⁆ := by
    simp only [commutatorElement_def]; group
  have hc1 := hA' ▸ Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator hy hz) (Subgroup.mem_top x)
  have hcomm1 := commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc1)
  have hc2 := hA' ▸ Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator hy hz) (Subgroup.mem_top ⁅x, z⁆)
  have hcomm2 := commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc2)
  rw [h1]
  calc (x * ⁅y, z⁆ * x⁻¹) * ⁅x, z⁆ = ((⁅y, z⁆ * x) * x⁻¹) * ⁅x, z⁆ := by rw [hcomm1]
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by group
    _ = ⁅x, z⁆ * ⁅y, z⁆ := hcomm2

lemma comm_inv_left_of_central {A : Subgroup G}
    (hA' : ⁅⁅A, A⁆, (⊤ : Subgroup G)⁆ = ⊥) {x y : G} (hx : x ∈ A) (hy : y ∈ A) :
    ⁅x⁻¹, y⁆ = ⁅y, x⁆ := by
  have h := comm_mul_left_of_central hA' (A.inv_mem hx) hx hy
  rw [inv_mul_cancel, commutatorElement_one_left] at h
  calc ⁅x⁻¹, y⁆ = (⁅x⁻¹, y⁆ * ⁅x, y⁆) * ⁅x, y⁆⁻¹ := by group
    _ = 1 * ⁅x, y⁆⁻¹ := by rw [← h]
    _ = ⁅y, x⁆ := by rw [one_mul, commutatorElement_inv]

lemma comm_inv_right_of_central {A : Subgroup G}
    (hA' : ⁅⁅A, A⁆, (⊤ : Subgroup G)⁆ = ⊥) {x y : G} (hx : x ∈ A) (hy : y ∈ A) :
    ⁅x, y⁻¹⁆ = ⁅y, x⁆ := by
  have h := comm_mul_right_of_central hA' hx (A.inv_mem hy) hy
  rw [inv_mul_cancel, commutatorElement_one_right] at h
  calc ⁅x, y⁻¹⁆ = (⁅x, y⁻¹⁆ * ⁅x, y⁆) * ⁅x, y⁆⁻¹ := by group
    _ = 1 * ⁅x, y⁆⁻¹ := by rw [← h]
    _ = ⁅y, x⁆ := by rw [one_mul, commutatorElement_inv]

/-- Nikolov-Segal (Annals 2007) Lemma 6.3 (`lem1`). -/
lemma lemma_6_3 {A B : Subgroup G} [A.Normal] [B.Normal]
    (hBA : ⁅B, A⁆ = ⊥) (hA' : ⁅⁅A, A⁆, (⊤ : Subgroup G)⁆ = ⊥)
    (L : List ((G ⧸ B) × Bool)) (hL : evalAlg L = 0) :
    ∃ pairs : List ((G ⧸ B) × (G ⧸ B)), ∀ a : A,
      (evalProd hBA a L : G) =
        (pairs.map fun p => ⁅(conjRA hBA a p.1 : G), (conjRA hBA a p.2 : G)⁆).prod := by
  classical
  have hcoeff : ∀ (M : List ((G ⧸ B) × Bool)) (g : G ⧸ B),
      (evalAlg M).coeff g =
        ((M.count (g, true) : ℤ) - (M.count (g, false) : ℤ)) := by
    intro M g
    induction M with
    | nil => simp [evalAlg]
    | cons p rest ih =>
      rw [evalAlg_cons, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
        Finsupp.add_apply, Finsupp.single_apply, ih]
      rcases p with ⟨h, b⟩
      by_cases hhg : h = g
      · subst hhg
        cases b <;> simp [List.count_cons] <;> ring
      · have hne1 : ((h, b) == (g, true)) = false := by simp [hhg]
        have hne2 : ((h, b) == (g, false)) = false := by simp [hhg]
        simp [hhg, List.count_cons, hne1, hne2]
  suffices ∀ n : ℕ, ∀ L : List ((G ⧸ B) × Bool), L.length ≤ n → evalAlg L = 0 →
      ∃ pairs : List ((G ⧸ B) × (G ⧸ B)), ∀ a : A,
        (evalProd hBA a L : G) =
          (pairs.map fun p => ⁅(conjRA hBA a p.1 : G), (conjRA hBA a p.2 : G)⁆).prod by
    exact this L.length L le_rfl hL
  intro n
  induction n with
  | zero =>
    intro L hlen _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], fun _ => rfl⟩
  | succ n ih =>
    intro L hlen hL0
    cases L with
    | nil => exact ⟨[], fun _ => rfl⟩
    | cons p rest =>
      rcases p with ⟨g, sgn⟩
      have hmem : (g, !sgn) ∈ rest := by
        by_contra hnot
        have h0 : (evalAlg ((g, sgn) :: rest)).coeff g = 0 := by rw [hL0]; simp
        rw [hcoeff] at h0
        have hcnt0 : rest.count (g, !sgn) = 0 := List.count_eq_zero.mpr hnot
        cases sgn
        · have hne : ((g, false) == (g, true)) = false := by simp
          have heq : ((g, false) == (g, false)) = true := by simp
          simp only [Bool.not_false] at hcnt0
          simp only [List.count_cons, hne, heq, ↓reduceIte, Bool.false_eq_true, hcnt0] at h0
          omega
        · have hne : ((g, true) == (g, false)) = false := by simp
          have heq : ((g, true) == (g, true)) = true := by simp
          simp only [Bool.not_true] at hcnt0
          simp only [List.count_cons, hne, heq, ↓reduceIte, Bool.false_eq_true, hcnt0] at h0
          omega
      obtain ⟨L₁, L₂, hrest⟩ := List.append_of_mem hmem
      have hL'_len : (L₁ ++ L₂).length ≤ n := by
        have : ((g, sgn) :: (L₁ ++ (g, !sgn) :: L₂)).length = (L₁ ++ L₂).length + 2 := by
          simp; omega
        rw [hrest] at hlen
        omega
      have hL'_alg : evalAlg (L₁ ++ L₂) = 0 := by
        have h1 : evalAlg ((g, sgn) :: rest) = 0 := hL0
        rw [hrest, evalAlg_cons, evalAlg_append, evalAlg_cons] at h1
        have hcancel :
            MonoidAlgebra.single g (if sgn then (1 : ℤ) else -1) +
            MonoidAlgebra.single g (if !sgn then (1 : ℤ) else -1) = 0 := by
          cases sgn <;> simp [← MonoidAlgebra.single_add]
        rw [evalAlg_append]
        calc evalAlg L₁ + evalAlg L₂
            = (MonoidAlgebra.single g (if sgn then (1 : ℤ) else -1) +
               MonoidAlgebra.single g (if !sgn then (1 : ℤ) else -1)) +
              (evalAlg L₁ + evalAlg L₂) := by rw [hcancel, zero_add]
          _ = MonoidAlgebra.single g (if sgn then (1 : ℤ) else -1) +
              (evalAlg L₁ + (MonoidAlgebra.single g (if !sgn then (1 : ℤ) else -1) + evalAlg L₂)) := by
              abel
          _ = 0 := h1
      obtain ⟨pairs', hpairs'⟩ := ih (L₁ ++ L₂) hL'_len hL'_alg
      let pref : List ((G ⧸ B) × (G ⧸ B)) :=
        L₁.map fun q => if sgn = q.2 then (g, q.1) else (q.1, g)
      refine ⟨pref ++ pairs', fun a => ?_⟩
      rw [hrest, evalProd_cons, evalProd_append, evalProd_cons]
      set x : A := if sgn then conjRA hBA a g else (conjRA hBA a g)⁻¹
      have hxinv : (if !sgn then conjRA hBA a g else (conjRA hBA a g)⁻¹) = x⁻¹ := by
        cases sgn <;> simp [x]
      rw [hxinv]
      have hmove : ((x * (evalProd hBA a L₁ * (x⁻¹ * evalProd hBA a L₂)) : A) : G) =
          ⁅(x : G), (evalProd hBA a L₁ : G)⁆ * (evalProd hBA a (L₁ ++ L₂) : G) := by
        rw [evalProd_append]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
        group
      rw [hmove, hpairs' a, List.map_append, List.prod_append]
      congr 1
      dsimp only [pref]
      clear hrest hL'_len hL'_alg hpairs' hmove pref
      induction L₁ with
      | nil => simp [evalProd]
      | cons q rest₁ ih₁ =>
        have hqA : ((if q.2 then conjRA hBA a q.1 else (conjRA hBA a q.1)⁻¹ : A) : G) ∈ A :=
          (if q.2 then conjRA hBA a q.1 else (conjRA hBA a q.1)⁻¹).2
        rw [evalProd_cons, Subgroup.coe_mul,
          comm_mul_right_of_central hA' x.2 hqA (evalProd hBA a rest₁).2,
          List.map_cons, List.map_cons, List.prod_cons, ih₁]
        congr 1
        rcases q with ⟨h, b⟩
        cases sgn <;> cases b <;> dsimp only [x] <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        · rw [Subgroup.coe_inv, Subgroup.coe_inv,
            comm_inv_left_of_central hA' (conjRA hBA a g).2 (A.inv_mem (conjRA hBA a h).2),
            comm_inv_left_of_central hA' (conjRA hBA a h).2 (conjRA hBA a g).2]
        · rw [Subgroup.coe_inv, comm_inv_left_of_central hA' (conjRA hBA a g).2 (conjRA hBA a h).2]
        · rw [Subgroup.coe_inv, comm_inv_right_of_central hA' (conjRA hBA a g).2 (conjRA hBA a h).2]

end CentralComm

/-! ### Section 6: 1-dimensional `K`-space structure on `A'` and Proposition 6.1 (`quadmap`) -/

section Section6

variable {G : Type u} [Group G]
variable {p : ℕ} [Fact p.Prime]

/-- Bundle of Section 6 cover data so signatures stay clean and readable. -/
structure CoverData (G : Type u) [Group G] (p : ℕ) [Fact p.Prime] where
  A : Subgroup G
  B : Subgroup G
  hAn : A.Normal
  hBn : B.Normal
  hBA_le : B ≤ A
  hA'B : ⁅A, A⁆ ≤ B
  hBA_bot : ⁅B, A⁆ = ⊥
  hA'G_bot : ⁅⁅A, A⁆, (⊤ : Subgroup G)⁆ = ⊥
  hGbar_fin : Finite (G ⧸ B)
  hM_exp : ∀ x : A, x ^ p ∈ B.subgroupOf A
  hA'_exp : ∀ z : (⁅A, A⁆ : Subgroup G), z ^ p = 1
  hM_nontriv : B < A
  hM_simple : ∀ K : Subgroup G, K.Normal → B ≤ K → K ≤ A → K = B ∨ K = A
  hM_nontriv_act : ∃ a : A, ∃ g : G, g⁻¹ * (a : G) * g * (a : G)⁻¹ ∉ B
  hA'_gt2 : 2 < Nat.card ((⁅A, A⁆ : Subgroup G) ⧸ ((⁅B, (⊤ : Subgroup G)⁆).subgroupOf ⁅A, A⁆))
  huniv : ∀ (M : Type u) [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    (toM : A →* Multiplicative M)
    (_ : toM.ker = B.subgroupOf A)
    (β : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p),
    (∀ (a₁ a₂ : A) (g : G),
      β (Multiplicative.toAdd (toM ⟨g⁻¹ * a₁ * g, hAn.conj_mem' a₁.1 a₁.2 g⟩))
        (Multiplicative.toAdd (toM ⟨g⁻¹ * a₂ * g, hAn.conj_mem' a₂.1 a₂.2 g⟩)) =
      β (Multiplicative.toAdd (toM a₁)) (Multiplicative.toAdd (toM a₂))) →
    (∀ m : M, β m m = 0) →
    ∃ lam : (⁅A, A⁆ : Subgroup G) →* Multiplicative (ZMod p),
      ∀ a₁ a₂ : A,
        Multiplicative.toAdd (lam ⟨⁅(a₁ : G), (a₂ : G)⁆,
          Subgroup.commutator_mem_commutator a₁.2 a₂.2⟩) =
        β (Multiplicative.toAdd (toM a₁)) (Multiplicative.toAdd (toM a₂))

/-- Field and `K`-bilinear bracket structure extracted from `CoverData` via Segal Prop. 4.4. -/
private structure CoverK (C : CoverData G p) [C.A.Normal] [C.B.Normal] [Finite (G ⧸ C.B)]
    (M : Type u) [AddCommGroup M] [Module (ZMod p) M] [Finite M] (toM : C.A → M)
    (K : Type u) [Field K] [Finite K] [Module K M] where
  αM : RightAct (G ⧸ C.B) M
  hαM_apply : ∀ (a : C.A) (g : G ⧸ C.B), αM.act (toM a) g = toM (conjRA C.hBA_bot a g)
  hαM_simple : ∀ S : AddSubgroup M, (∀ m ∈ S, ∀ g : G ⧸ C.B, αM.act m g ∈ S) → S = ⊥ ∨ S = ⊤
  hK_act : ∀ (t : K) (m : M) (g : G ⧸ C.B), αM.act (t • m) g = t • αM.act m g
  hK_alg : ∀ (t : K) (m : M) (r : MonoidAlgebra ℤ (G ⧸ C.B)), αM.actAlg (t • m) r = t • αM.actAlg m r
  hK2_le_M : Nat.card K ^ 2 ≤ Nat.card M
  hK_gt2 : 2 < Nat.card K
  hcharK : ∀ t : K, ((2 : ZMod p) = 0 → t + t = 0) ∧ ((2 : ZMod p) ≠ 0 → (2 : K) ≠ 0)
  eK : K ≃ (⁅C.A, C.A⁆ : Subgroup G)
  heK_zero : eK 0 = 1
  heK_add : ∀ t₁ t₂ : K, eK (t₁ + t₂) = eK t₁ * eK t₂
  heK_add_coe : ∀ t₁ t₂ : K, (eK (t₁ + t₂) : G) = (eK t₁ : G) * (eK t₂ : G)
  heK_sub : ∀ t₁ t₂ : K, eK (t₁ - t₂) = eK t₁ * (eK t₂)⁻¹
  brK : M → M → K
  hbrK_apply : ∀ a₁ a₂ : C.A, (eK (brK (toM a₁) (toM a₂)) : G) = ⁅(a₁ : G), (a₂ : G)⁆
  hbrK_add_left : ∀ m₁ m₂ n : M, brK (m₁ + m₂) n = brK m₁ n + brK m₂ n
  hbrK_add_right : ∀ m n₁ n₂ : M, brK m (n₁ + n₂) = brK m n₁ + brK m n₂
  hbrK_smul_left : ∀ (t : K) (m₁ m₂ : M), brK (t • m₁) m₂ = t * brK m₁ m₂
  hbrK_smul_right : ∀ (t : K) (m₁ m₂ : M), brK m₁ (t • m₂) = t * brK m₁ m₂
  hbrK_inv : ∀ (m₁ m₂ : M) (g : G ⧸ C.B), brK (αM.act m₁ g) (αM.act m₂ g) = brK m₁ m₂
  hbrK_alt : ∀ m : M, brK m m = 0
  c : C.A
  c_bar : M
  hc_bar : toM c = c_bar
  hc_bar_ne : c_bar ≠ 0
  d_el : C.A
  hd_ne : brK c_bar (toM d_el) ≠ 0
  S : Subring (MonoidAlgebra ℤ (G ⧸ C.B))
  toK : S →+* K
  htoK_surj : Surjective toK
  hS_act : ∀ (s : S) (r : MonoidAlgebra ℤ (G ⧸ C.B)),
    αM.actAlg c_bar (s.1 * r) = toK s • αM.actAlg c_bar r
  hI_sub_S : ∀ r : MonoidAlgebra ℤ (G ⧸ C.B), αM.actAlg c_bar r = 0 → r ∈ S
  hactAlg_surj : Surjective (αM.actAlg c_bar)

/-- Build `CoverK` from abstract additive realizations of `M = A/B` and `A' = [A, A]`. -/
private lemma cover_build_K (C : CoverData G p) [C.A.Normal] [C.B.Normal] [Finite (G ⧸ C.B)]
    (M : Type u) [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    (toM : C.A → M)
    (htoM_mul : ∀ a₁ a₂ : C.A, toM (a₁ * a₂) = toM a₁ + toM a₂)
    (htoM_eq_iff : ∀ a₁ a₂ : C.A, toM a₁ = toM a₂ ↔ (a₁ : G)⁻¹ * (a₂ : G) ∈ C.B)
    (htoM_surj : Surjective toM)
    (A' : Type u) [AddCommGroup A'] [Module (ZMod p) A']
    (eA' : A' ≃ (⁅C.A, C.A⁆ : Subgroup G))
    (heA'_zero : eA' 0 = 1)
    (heA'_add : ∀ x y : A', eA' (x + y) = eA' x * eA' y) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Module K M),
      Nonempty (CoverK C M toM K) := by
  classical
  let Gbar := G ⧸ C.B
  have htoM_one : toM 1 = 0 := by
    have h := htoM_mul 1 1; rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add (toM 1)).symm)
  have htoM_inv : ∀ a : C.A, toM a⁻¹ = -(toM a) := fun a => by
    have h := htoM_mul a a⁻¹; rw [mul_inv_cancel, htoM_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have htoM_zero_iff : ∀ a : C.A, toM a = 0 ↔ (a : G) ∈ C.B := fun a => by
    rw [← htoM_one, htoM_eq_iff, Subgroup.coe_one, mul_one, C.B.inv_mem_iff]
  have hM_nontriv : Nontrivial M := by
    have hne : ∃ a : C.A, (a : G) ∉ C.B := by
      by_contra hall; push Not at hall
      exact C.hM_nontriv.ne (le_antisymm C.hBA_le fun x hx => hall ⟨x, hx⟩)
    obtain ⟨a, ha⟩ := hne
    exact ⟨⟨toM a, 0, fun h => ha ((htoM_zero_iff a).mp h)⟩⟩
  have hconj_BA : ∀ (a₁ a₂ : C.A) (g : Gbar), toM a₁ = toM a₂ →
      toM (conjRA C.hBA_bot a₁ g) = toM (conjRA C.hBA_bot a₂ g) := by
    intro a₁ a₂ g heq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    have hB : (a₁ : G)⁻¹ * (a₂ : G) ∈ C.B := (htoM_eq_iff a₁ a₂).mp heq
    rw [htoM_eq_iff, conjRA_mk, conjRA_mk]
    have hconj : x⁻¹ * ((a₁ : G)⁻¹ * (a₂ : G)) * x ∈ C.B := C.hBn.conj_mem' _ hB x
    convert hconj using 1; group
  choose liftM hliftM using fun m : M => htoM_surj m
  let αM : RightAct Gbar M :=
    { act := fun m g => toM (conjRA C.hBA_bot (liftM m) g)
      act_one := fun m => by rw [conjRA_one, hliftM]
      act_mul := fun m g₁ g₂ => by rw [hconj_BA _ _ g₂ (hliftM _), conjRA_mul_act]
      act_add := fun m₁ m₂ g => by
        have h12 : toM (liftM (m₁ + m₂)) = toM (liftM m₁ * liftM m₂) := by
          rw [htoM_mul, hliftM, hliftM, hliftM]
        rw [hconj_BA _ _ g h12, conjRA_mul_left, htoM_mul] }
  have hαM_apply : ∀ (a : C.A) (g : Gbar), αM.act (toM a) g = toM (conjRA C.hBA_bot a g) :=
    fun a g => hconj_BA _ _ g (hliftM (toM a))
  have hαM_simple : ∀ S : AddSubgroup M, (∀ m ∈ S, ∀ g : Gbar, αM.act m g ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    let K : Subgroup G :=
      { carrier := {x : G | ∃ h : x ∈ C.A, toM ⟨x, h⟩ ∈ S}
        one_mem' := ⟨C.A.one_mem, by change toM 1 ∈ S; rw [htoM_one]; exact S.zero_mem⟩
        mul_mem' := fun {x y} ⟨hx, hxm⟩ ⟨hy, hym⟩ =>
          ⟨C.A.mul_mem hx hy, by
            have h1 : toM ⟨x * y, C.A.mul_mem hx hy⟩ = toM ⟨x, hx⟩ + toM ⟨y, hy⟩ :=
              htoM_mul ⟨x, hx⟩ ⟨y, hy⟩
            rw [h1]; exact S.add_mem hxm hym⟩
        inv_mem' := fun {x} ⟨hx, hxm⟩ =>
          ⟨C.A.inv_mem hx, by
            have h1 : toM ⟨x⁻¹, C.A.inv_mem hx⟩ = -(toM ⟨x, hx⟩) := htoM_inv ⟨x, hx⟩
            rw [h1]; exact S.neg_mem hxm⟩ }
    have hKn : K.Normal := ⟨fun x ⟨hx, hxm⟩ y => by
      refine ⟨C.hAn.conj_mem x hx y, ?_⟩
      have h1 : toM ⟨y * x * y⁻¹, C.hAn.conj_mem x hx y⟩ =
          αM.act (toM ⟨x, hx⟩) (QuotientGroup.mk y⁻¹) := by
        rw [hαM_apply]; congr 1; apply Subtype.ext; rw [conjRA_mk]; simp
      rw [h1]; exact hS _ hxm _⟩
    have hBK : C.B ≤ K := fun b hb => ⟨C.hBA_le hb, by
      rw [(htoM_zero_iff ⟨b, C.hBA_le hb⟩).mpr hb]; exact S.zero_mem⟩
    have hKA : K ≤ C.A := fun _ ⟨hx, _⟩ => hx
    rcases C.hM_simple K hKn hBK hKA with hbot | htop
    · left
      rw [eq_bot_iff]
      intro m hm
      obtain ⟨a, rfl⟩ := htoM_surj m
      have haK : (a : G) ∈ K := ⟨a.2, hm⟩
      rw [hbot] at haK
      exact (htoM_zero_iff a).mpr haK
    · right
      rw [eq_top_iff]
      intro m _
      obtain ⟨a, rfl⟩ := htoM_surj m
      have haK : (a : G) ∈ K := by rw [htop]; exact a.2
      exact haK.2
  have hαM_nontriv : ∃ m : M, ∃ g : Gbar, αM.act m g ≠ m := by
    obtain ⟨a, g, hne⟩ := C.hM_nontriv_act
    refine ⟨toM a, QuotientGroup.mk g, fun h => hne ?_⟩
    rw [hαM_apply, htoM_eq_iff, conjRA_mk] at h
    have hinv := C.hBn.conj_mem _ (C.B.inv_mem h) a.1
    convert hinv using 1; group
  have hbr_indep : ∀ (a₁ a₂ b₁ b₂ : C.A), toM a₁ = toM b₁ → toM a₂ = toM b₂ →
      ⁅(a₁ : G), (a₂ : G)⁆ = ⁅(b₁ : G), (b₂ : G)⁆ := by
    intro a₁ a₂ b₁ b₂ h1 h2
    have hd1 : (a₁ : G)⁻¹ * (b₁ : G) ∈ C.B := (htoM_eq_iff a₁ b₁).mp h1
    have hd2 : (a₂ : G)⁻¹ * (b₂ : G) ∈ C.B := (htoM_eq_iff a₂ b₂).mp h2
    have hb1 : (b₁ : G) = (a₁ : G) * ((a₁ : G)⁻¹ * (b₁ : G)) := by group
    have hb2 : (b₂ : G) = (a₂ : G) * ((a₂ : G)⁻¹ * (b₂ : G)) := by group
    rw [hb1, comm_mul_left_of_central C.hA'G_bot a₁.2 (C.hBA_le hd1) b₂.2]
    have hkill1 : ⁅(a₁ : G)⁻¹ * (b₁ : G), (b₂ : G)⁆ = 1 :=
      Subgroup.mem_bot.mp (C.hBA_bot ▸ Subgroup.commutator_mem_commutator hd1 b₂.2)
    rw [hkill1, mul_one, hb2, comm_mul_right_of_central C.hA'G_bot a₁.2 a₂.2 (C.hBA_le hd2)]
    have hkill2 : ⁅(a₁ : G), (a₂ : G)⁻¹ * (b₂ : G)⁆ = 1 := by
      rw [← inv_eq_one, commutatorElement_inv]
      exact Subgroup.mem_bot.mp (C.hBA_bot ▸ Subgroup.commutator_mem_commutator hd2 a₁.2)
    rw [hkill2, mul_one]
  let brFun : M → M → A' := fun m₁ m₂ =>
    eA'.symm ⟨⁅(liftM m₁ : G), (liftM m₂ : G)⁆,
      Subgroup.commutator_mem_commutator (liftM m₁).2 (liftM m₂).2⟩
  have hbr_apply : ∀ a₁ a₂ : C.A,
      brFun (toM a₁) (toM a₂) = eA'.symm ⟨⁅(a₁ : G), (a₂ : G)⁆,
        Subgroup.commutator_mem_commutator a₁.2 a₂.2⟩ := fun a₁ a₂ => by
    dsimp only [brFun]; congr 1; apply Subtype.ext
    exact hbr_indep _ _ _ _ (hliftM _) (hliftM _)
  let br : M →ₗ[ZMod p] M →ₗ[ZMod p] A' :=
    addHomToZModLinear
      { toFun := fun m₁ =>
          addHomToZModLinear
            { toFun := fun m₂ => brFun m₁ m₂
              map_zero' := by
                obtain ⟨a₁, rfl⟩ := htoM_surj m₁
                rw [← htoM_one, hbr_apply]
                apply eA'.injective
                rw [eA'.apply_symm_apply, heA'_zero]
                apply Subtype.ext; simp
              map_add' := fun x y => by
                obtain ⟨a₁, rfl⟩ := htoM_surj m₁
                obtain ⟨b₁, rfl⟩ := htoM_surj x
                obtain ⟨b₂, rfl⟩ := htoM_surj y
                rw [← htoM_mul, hbr_apply, hbr_apply, hbr_apply]
                apply eA'.injective
                rw [heA'_add, eA'.apply_symm_apply, eA'.apply_symm_apply, eA'.apply_symm_apply]
                apply Subtype.ext
                exact comm_mul_right_of_central C.hA'G_bot a₁.2 b₁.2 b₂.2 }
        map_zero' := by
          apply LinearMap.ext; intro m₂
          obtain ⟨a₂, rfl⟩ := htoM_surj m₂
          change brFun 0 (toM a₂) = 0
          rw [← htoM_one, hbr_apply]
          apply eA'.injective
          rw [eA'.apply_symm_apply, heA'_zero]
          apply Subtype.ext; simp
        map_add' := fun x y => by
          apply LinearMap.ext; intro m₂
          obtain ⟨a₁, rfl⟩ := htoM_surj x
          obtain ⟨a₂, rfl⟩ := htoM_surj y
          obtain ⟨b, rfl⟩ := htoM_surj m₂
          change brFun (toM a₁ + toM a₂) (toM b) = brFun (toM a₁) (toM b) + brFun (toM a₂) (toM b)
          rw [← htoM_mul, hbr_apply, hbr_apply, hbr_apply]
          apply eA'.injective
          rw [heA'_add, eA'.apply_symm_apply, eA'.apply_symm_apply, eA'.apply_symm_apply]
          apply Subtype.ext
          exact comm_mul_left_of_central C.hA'G_bot a₁.2 a₂.2 b.2 }
  have hbr_alt : ∀ m : M, br m m = 0 := fun m => by
    obtain ⟨a, rfl⟩ := htoM_surj m
    change brFun (toM a) (toM a) = 0
    rw [hbr_apply]
    apply eA'.injective
    rw [eA'.apply_symm_apply, heA'_zero]
    apply Subtype.ext; simp
  have hbr_inv : ∀ m₁ m₂ g, br (αM.act m₁ g) (αM.act m₂ g) = br m₁ m₂ := by
    intro m₁ m₂ g
    obtain ⟨a₁, rfl⟩ := htoM_surj m₁
    obtain ⟨a₂, rfl⟩ := htoM_surj m₂
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
    change brFun (αM.act (toM a₁) _) (αM.act (toM a₂) _) = brFun (toM a₁) (toM a₂)
    rw [hαM_apply, hαM_apply, hbr_apply, hbr_apply]
    apply eA'.injective
    rw [eA'.apply_symm_apply, eA'.apply_symm_apply]
    apply Subtype.ext
    change ⁅(conjRA C.hBA_bot a₁ (QuotientGroup.mk y) : G),
      (conjRA C.hBA_bot a₂ (QuotientGroup.mk y) : G)⁆ = ⁅(a₁ : G), (a₂ : G)⁆
    rw [conjRA_mk, conjRA_mk]
    have hconj : ⁅y⁻¹ * (a₁ : G) * y, y⁻¹ * (a₂ : G) * y⁆ = y⁻¹ * ⁅(a₁ : G), (a₂ : G)⁆ * y := by
      simp only [commutatorElement_def]; group
    rw [hconj]
    have hc := C.hA'G_bot ▸ Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator a₁.2 a₂.2) (Subgroup.mem_top y)
    have hcomm := commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc)
    calc y⁻¹ * ⁅(a₁ : G), (a₂ : G)⁆ * y = y⁻¹ * (y * ⁅(a₁ : G), (a₂ : G)⁆) := by rw [← hcomm]; group
      _ = ⁅(a₁ : G), (a₂ : G)⁆ := by group
  have hbr_span : ∀ S : AddSubgroup A', (∀ m₁ m₂ : M, br m₁ m₂ ∈ S) → S = ⊤ := by
    intro S hS
    rw [eq_top_iff]
    intro z _
    let K : Subgroup G :=
      { carrier := {x : G | ∃ h : x ∈ ⁅C.A, C.A⁆, eA'.symm ⟨x, h⟩ ∈ S}
        one_mem' := ⟨Subgroup.one_mem _, by
          have : eA'.symm 1 = 0 := eA'.injective (by rw [eA'.apply_symm_apply, heA'_zero])
          change eA'.symm 1 ∈ S; rw [this]; exact S.zero_mem⟩
        mul_mem' := fun {x y} ⟨hx, hxs⟩ ⟨hy, hys⟩ =>
          ⟨Subgroup.mul_mem _ hx hy, by
            have h1 : eA'.symm ⟨x * y, Subgroup.mul_mem _ hx hy⟩ =
                eA'.symm ⟨x, hx⟩ + eA'.symm ⟨y, hy⟩ :=
              eA'.injective (by rw [heA'_add, eA'.apply_symm_apply, eA'.apply_symm_apply, eA'.apply_symm_apply]; rfl)
            rw [h1]; exact S.add_mem hxs hys⟩
        inv_mem' := fun {x} ⟨hx, hxs⟩ =>
          ⟨Subgroup.inv_mem _ hx, by
            have h1 : eA'.symm ⟨x⁻¹, Subgroup.inv_mem _ hx⟩ = -(eA'.symm ⟨x, hx⟩) := by
              apply eA'.injective
              have hmul : eA' (-(eA'.symm ⟨x, hx⟩)) * ⟨x, hx⟩ = 1 := by
                calc eA' (-(eA'.symm ⟨x, hx⟩)) * ⟨x, hx⟩
                    = eA' (-(eA'.symm ⟨x, hx⟩)) * eA' (eA'.symm ⟨x, hx⟩) := by rw [eA'.apply_symm_apply]
                  _ = eA' (-(eA'.symm ⟨x, hx⟩) + eA'.symm ⟨x, hx⟩) := (heA'_add _ _).symm
                  _ = 1 := by rw [neg_add_cancel, heA'_zero]
              rw [eA'.apply_symm_apply]
              exact (eq_inv_of_mul_eq_one_left hmul).symm
            rw [h1]; exact S.neg_mem hxs⟩ }
    have hle : ⁅C.A, C.A⁆ ≤ K := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      refine ⟨Subgroup.commutator_mem_commutator ha hb, ?_⟩
      have h1 := hS (toM ⟨a, ha⟩) (toM ⟨b, hb⟩)
      change brFun (toM ⟨a, ha⟩) (toM ⟨b, hb⟩) ∈ S at h1
      rw [hbr_apply] at h1
      exact h1
    have hzK : (eA' z : G) ∈ K := hle (eA' z).2
    have heq : eA'.symm ⟨(eA' z : G), hzK.1⟩ = z := eA'.symm_apply_apply z
    exact heq ▸ hzK.2
  have hA'_fin : Finite A' := by
    letI : Fintype M := Fintype.ofFinite M
    let φ : (M × M → ZMod p) →+ A' :=
      { toFun := fun f => ∑ q : M × M, f q • br q.1 q.2
        map_zero' := by simp
        map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib] }
    have hsurj : Surjective φ := by
      have htop : φ.range = ⊤ := hbr_span φ.range fun m₁ m₂ => by
        refine ⟨fun q => if q = (m₁, m₂) then 1 else 0, ?_⟩
        change ∑ q : M × M, (if q = (m₁, m₂) then (1 : ZMod p) else 0) • br q.1 q.2 = br m₁ m₂
        rw [Finset.sum_eq_single (m₁, m₂)]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro z
      have hz : z ∈ φ.range := htop ▸ AddSubgroup.mem_top z
      exact hz
    exact Finite.of_surjective φ hsurj
  have hA'_mul_fin : Finite (⁅C.A, C.A⁆ : Subgroup G) := Finite.of_equiv A' eA'
  have hA'_card_gt2 : 2 < Nat.card A' := by
    have hle : Nat.card ((⁅C.A, C.A⁆ : Subgroup G) ⧸ ((⁅C.B, (⊤ : Subgroup G)⁆).subgroupOf ⁅C.A, C.A⁆)) ≤
        Nat.card (⁅C.A, C.A⁆ : Subgroup G) :=
      Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective
    have heq : Nat.card A' = Nat.card (⁅C.A, C.A⁆ : Subgroup G) := Nat.card_congr eA'
    have hgt := C.hA'_gt2
    omega
  have hA'_ne0 : ∃ z : A', z ≠ 0 := by
    by_contra hall; push Not at hall
    have hle1 : Nat.card A' ≤ 1 := by
      have := Nat.card_le_card_of_injective (fun _ : A' => ()) (fun a b _ => by rw [hall a, hall b])
      simpa using this
    omega
  let bA := Module.Basis.ofVectorSpace (ZMod p) A'
  obtain ⟨z0, hz0⟩ := hA'_ne0
  have hi0 : ∃ i, bA.repr z0 i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hz0; apply bA.repr.injective; ext i; simp [hall i]
  obtain ⟨i0, hi0⟩ := hi0
  let lam0 : A' →ₗ[ZMod p] ZMod p := bA.coord i0
  let ω : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p :=
    { toFun := fun m₁ => lam0.comp (br m₁)
      map_add' := fun x y => LinearMap.ext fun m₂ => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun r x => LinearMap.ext fun m₂ => by
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul] }
  have hω_inv : ∀ m₁ m₂ g, ω (αM.act m₁ g) (αM.act m₂ g) = ω m₁ m₂ := fun m₁ m₂ g => by
    change lam0 (br (αM.act m₁ g) (αM.act m₂ g)) = lam0 (br m₁ m₂); rw [hbr_inv]
  have hω_alt : ∀ m, ω m m = 0 := fun m => by
    change lam0 (br m m) = 0; rw [hbr_alt, map_zero]
  have hω_ne : ∃ m₁ m₂, ω m₁ m₂ ≠ 0 := by
    by_contra hall; push Not at hall
    have hker : lam0.ker.toAddSubgroup = ⊤ := hbr_span lam0.ker.toAddSubgroup fun m₁ m₂ => hall m₁ m₂
    have hz0k : z0 ∈ lam0.ker.toAddSubgroup := hker ▸ AddSubgroup.mem_top z0
    exact hi0 hz0k
  obtain ⟨c_bar, hc_bar_ne⟩ := exists_ne (0 : M)
  obtain ⟨c, hc_bar⟩ := htoM_surj c_bar
  obtain ⟨K, hFieldK, hFinK, hModKM, hK_act, hK2_le_M, hclass, hK_alt, hK_symm,
    _, S, toK, htoK_surj, hS_act, _, hI_sub_S⟩ :=
    segal_prop_4_4.{u, u, u} αM hαM_simple hαM_nontriv ω hω_inv hω_alt hω_ne c_bar hc_bar_ne
  letI := hFieldK
  letI := hFinK
  letI := hModKM
  have hlam_exists : ∀ t : K, ∃ lam : A' →ₗ[ZMod p] ZMod p,
      ∀ m₁ m₂ : M, lam (br m₁ m₂) = ω (t • m₁) m₂ := by
    intro t
    let βt : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p :=
      { toFun := fun m₁ => addHomToZModLinear
          { toFun := fun m₂ => ω (t • m₁) m₂
            map_zero' := map_zero (ω (t • m₁))
            map_add' := fun x y => map_add (ω (t • m₁)) x y }
        map_add' := fun x y => LinearMap.ext fun m₂ => by
          change ω (t • (x + y)) m₂ = ω (t • x) m₂ + ω (t • y) m₂
          rw [smul_add, map_add, LinearMap.add_apply]
        map_smul' := fun r x => LinearMap.ext fun m₂ => by
          have hr : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
          change ω (t • (r • x)) m₂ = r * ω (t • x) m₂
          rw [hr, Nat.cast_smul_eq_nsmul]
          have hsm : t • (r.val • x) = r.val • (t • x) :=
            map_nsmul (DistribSMul.toAddMonoidHom M t) r.val x
          rw [hsm, map_nsmul]
          exact nsmul_eq_mul r.val (ω (t • x) m₂) }
    have hβt_inv : ∀ (a₁ a₂ : C.A) (g : G),
        βt (toM ⟨g⁻¹ * a₁ * g, C.hAn.conj_mem' a₁.1 a₁.2 g⟩)
          (toM ⟨g⁻¹ * a₂ * g, C.hAn.conj_mem' a₂.1 a₂.2 g⟩) = βt (toM a₁) (toM a₂) := by
      intro a₁ a₂ g
      have hconj : ∀ a : C.A, toM ⟨g⁻¹ * a * g, C.hAn.conj_mem' a.1 a.2 g⟩ =
          αM.act (toM a) (QuotientGroup.mk g) := fun a => by
        rw [hαM_apply]; congr 1; apply Subtype.ext; rw [conjRA_mk]
      rw [hconj a₁, hconj a₂]
      change ω (t • αM.act (toM a₁) _) (αM.act (toM a₂) _) = ω (t • toM a₁) (toM a₂)
      rw [hK_act, hω_inv]
    have hβt_alt : ∀ m : M, βt m m = 0 := fun m => hK_alt t m
    let toM_hom : C.A →* Multiplicative M :=
      { toFun := fun a => Multiplicative.ofAdd (toM a)
        map_one' := by change Multiplicative.ofAdd (toM 1) = Multiplicative.ofAdd 0; rw [htoM_one]
        map_mul' := fun a₁ a₂ => by
          change Multiplicative.ofAdd (toM (a₁ * a₂)) = Multiplicative.ofAdd (toM a₁ + toM a₂)
          rw [htoM_mul] }
    have htoM_hom_ker : toM_hom.ker = C.B.subgroupOf C.A := by
      ext a
      rw [MonoidHom.mem_ker]
      exact htoM_zero_iff a
    obtain ⟨lam_mul, hlam_mul⟩ := C.huniv M toM_hom htoM_hom_ker βt hβt_inv hβt_alt
    let lam_add : A' →+ ZMod p :=
      { toFun := fun z => Multiplicative.toAdd (lam_mul (eA' z))
        map_zero' := by rw [heA'_zero, map_one]; rfl
        map_add' := fun z₁ z₂ => by rw [heA'_add, map_mul]; rfl }
    refine ⟨addHomToZModLinear lam_add, fun m₁ m₂ => ?_⟩
    obtain ⟨a₁, rfl⟩ := htoM_surj m₁
    obtain ⟨a₂, rfl⟩ := htoM_surj m₂
    change Multiplicative.toAdd (lam_mul (eA' (brFun (toM a₁) (toM a₂)))) = _
    rw [hbr_apply, eA'.apply_symm_apply]
    exact hlam_mul a₁ a₂
  choose lamK hlamK using fun t : K => hlam_exists t
  have hlamK_bij : Bijective lamK := by
    constructor
    · intro t₁ t₂ ht
      have heq : ∀ m₁ m₂, ω (t₁ • m₁) m₂ = ω (t₂ • m₁) m₂ := fun m₁ m₂ => by
        rw [← hlamK t₁, ← hlamK t₂, ht]
      let β₁ : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p :=
        { toFun := fun m₁ => (lamK t₁).comp (br m₁)
          map_add' := fun x y => LinearMap.ext fun m₂ => by
            simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
          map_smul' := fun r x => LinearMap.ext fun m₂ => by
            change lamK t₁ (br (r • x) m₂) = (RingHom.id (ZMod p) r) • lamK t₁ (br x m₂)
            rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, map_smul] }
      obtain ⟨_, _, hu⟩ := hclass β₁
        (fun m₁ m₂ g => by change lamK t₁ (br (αM.act m₁ g) (αM.act m₂ g)) = _; rw [hbr_inv]; rfl)
        (fun m => by change lamK t₁ (br m m) = 0; rw [hbr_alt, map_zero])
      exact (hu t₁ fun m₁ m₂ => hlamK t₁ m₁ m₂).trans
        (hu t₂ fun m₁ m₂ => (hlamK t₁ m₁ m₂).trans (heq m₁ m₂)).symm
    · intro lam
      let β : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p :=
        { toFun := fun m₁ => lam.comp (br m₁)
          map_add' := fun x y => LinearMap.ext fun m₂ => by
            simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
          map_smul' := fun r x => LinearMap.ext fun m₂ => by
            change lam (br (r • x) m₂) = (RingHom.id (ZMod p) r) • lam (br x m₂)
            rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, map_smul] }
      obtain ⟨t, ht, _⟩ := hclass β
        (fun m₁ m₂ g => by change lam (br (αM.act m₁ g) (αM.act m₂ g)) = _; rw [hbr_inv]; rfl)
        (fun m => by change lam (br m m) = 0; rw [hbr_alt, map_zero])
      refine ⟨t, ?_⟩
      apply LinearMap.ext; intro z
      have hsub : (lamK t - lam).ker.toAddSubgroup = ⊤ :=
        hbr_span _ fun m₁ m₂ => by
          change lamK t (br m₁ m₂) - lam (br m₁ m₂) = 0
          rw [hlamK t m₁ m₂, ← ht m₁ m₂]; exact sub_self _
      have hz : z ∈ (lamK t - lam).ker.toAddSubgroup := hsub ▸ AddSubgroup.mem_top z
      exact sub_eq_zero.mp hz
  have hcard_K_A' : Nat.card K = Nat.card A' := by
    have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) A') :=
      Finite.of_injective bA bA.injective
    let heDual : Module.Dual (ZMod p) A' ≃ₗ[ZMod p] A' :=
      bA.dualBasis.equivFun.trans bA.equivFun.symm
    exact (Nat.card_congr (Equiv.ofBijective lamK hlamK_bij)).trans (Nat.card_congr heDual.toEquiv)
  obtain ⟨x0, y0, hxy0⟩ := hω_ne
  let eK_hom : K →+ A' :=
    { toFun := fun t => br (t • x0) y0
      map_zero' := by simp
      map_add' := fun t₁ t₂ => by rw [add_smul, map_add, LinearMap.add_apply] }
  have heK_inj : Injective eK_hom := by
    intro t₁ t₂ ht
    by_contra hne
    have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
    have h0 : eK_hom (t₁ - t₂) = 0 := by rw [map_sub, ht, sub_self]
    have happ := congrArg (lamK (t₁ - t₂)⁻¹) h0
    rw [map_zero] at happ
    change lamK (t₁ - t₂)⁻¹ (br ((t₁ - t₂) • x0) y0) = 0 at happ
    rw [hlamK, ← mul_smul, inv_mul_cancel₀ hsub, one_smul] at happ
    exact hxy0 happ
  have heK_bij : Bijective eK_hom := by
    refine ⟨heK_inj, ?_⟩
    have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) A') :=
      Finite.of_injective bA bA.injective
    let eKA : K ≃ A' :=
      (Equiv.ofBijective lamK hlamK_bij).trans (bA.dualBasis.equivFun.trans bA.equivFun.symm).toEquiv
    have hinj : Injective (eKA.symm ∘ eK_hom) := eKA.symm.injective.comp heK_inj
    have hsurj : Surjective (eKA.symm ∘ eK_hom) := Finite.injective_iff_surjective.mp hinj
    intro z
    obtain ⟨t, ht⟩ := hsurj (eKA.symm z)
    exact ⟨t, eKA.symm.injective ht⟩
  let eK_add : K ≃+ A' := AddEquiv.ofBijective eK_hom heK_bij
  have hA'_sep : ∀ z₁ z₂ : A', (∀ u : K, lamK u z₁ = lamK u z₂) → z₁ = z₂ := by
    intro z₁ z₂ hall
    apply bA.repr.injective; apply Finsupp.ext; intro i
    obtain ⟨u, hu⟩ := hlamK_bij.2 (bA.coord i)
    have h1 := hall u; rw [hu] at h1; exact h1
  let brK : M → M → K := fun m₁ m₂ => eK_add.symm (br m₁ m₂)
  have hbrK_add_left : ∀ m₁ m₂ n : M, brK (m₁ + m₂) n = brK m₁ n + brK m₂ n := fun m₁ m₂ n => by
    dsimp [brK]; rw [map_add, LinearMap.add_apply, map_add]
  have hbrK_add_right : ∀ m n₁ n₂ : M, brK m (n₁ + n₂) = brK m n₁ + brK m n₂ := fun m n₁ n₂ => by
    dsimp [brK]; rw [map_add, map_add]
  have hbrK_smul_left : ∀ (t : K) (m₁ m₂ : M), brK (t • m₁) m₂ = t * brK m₁ m₂ := by
    intro t m₁ m₂
    apply eK_add.injective; rw [AddEquiv.apply_symm_apply]
    apply hA'_sep; intro u
    have hv := AddEquiv.apply_symm_apply eK_add (br m₁ m₂)
    change lamK u (br (t • m₁) m₂) = lamK u (br ((t * brK m₁ m₂) • x0) y0)
    rw [hlamK u (t • m₁) m₂, hlamK u ((t * brK m₁ m₂) • x0) y0, ← mul_smul, ← mul_smul,
      ← hlamK (u * t) m₁ m₂, ← hv]
    change lamK (u * t) (br (brK m₁ m₂ • x0) y0) = _
    rw [hlamK (u * t), ← mul_smul, mul_assoc]
  have hbrK_smul_right : ∀ (t : K) (m₁ m₂ : M), brK m₁ (t • m₂) = t * brK m₁ m₂ := by
    intro t m₁ m₂
    rw [← hbrK_smul_left]
    apply eK_add.injective; rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    apply hA'_sep; intro u
    rw [hlamK u m₁ (t • m₂), hlamK u (t • m₁) m₂, ← hK_symm t (u • m₁) m₂,
      ← mul_smul, mul_comm t u, mul_smul]
  have hbrK_inv : ∀ m₁ m₂ g, brK (αM.act m₁ g) (αM.act m₂ g) = brK m₁ m₂ := fun m₁ m₂ g => by
    dsimp [brK]; rw [hbr_inv]
  have hbrK_alt : ∀ m, brK m m = 0 := fun m => by
    dsimp [brK]; rw [hbr_alt, map_zero]
  let eK : K ≃ (⁅C.A, C.A⁆ : Subgroup G) := eK_add.toEquiv.trans eA'
  have heK_zero : eK 0 = 1 := by simp [eK, heA'_zero]
  have heK_add : ∀ t₁ t₂ : K, eK (t₁ + t₂) = eK t₁ * eK t₂ := fun t₁ t₂ => by
    simp [eK, heA'_add]
  have heK_add_coe : ∀ t₁ t₂ : K, (eK (t₁ + t₂) : G) = (eK t₁ : G) * (eK t₂ : G) := fun t₁ t₂ => by
    rw [heK_add]; rfl
  have heK_sub : ∀ t₁ t₂ : K, eK (t₁ - t₂) = eK t₁ * (eK t₂)⁻¹ := fun t₁ t₂ => by
    apply eq_mul_inv_of_mul_eq
    rw [← heK_add, sub_add_cancel]
  have hbrK_apply : ∀ a₁ a₂ : C.A, (eK (brK (toM a₁) (toM a₂)) : G) = ⁅(a₁ : G), (a₂ : G)⁆ := fun a₁ a₂ => by
    dsimp [eK, brK]
    rw [AddEquiv.apply_symm_apply]
    change (eA' (brFun (toM a₁) (toM a₂)) : G) = _
    rw [hbr_apply, eA'.apply_symm_apply]
  have hK_gt2 : 2 < Nat.card K := hcard_K_A'.symm ▸ hA'_card_gt2
  have hcharK : ∀ t : K, ((2 : ZMod p) = 0 → t + t = 0) ∧ ((2 : ZMod p) ≠ 0 → (2 : K) ≠ 0) := by
    intro t
    constructor
    · intro hp2
      apply eK_add.injective; rw [map_add, map_zero]
      have h2m : ∀ z : A', z + z = 0 := fun z => by
        calc z + z = (1 : ZMod p) • z + (1 : ZMod p) • z := by simp
          _ = ((1 : ZMod p) + 1) • z := (add_smul _ _ _).symm
          _ = (2 : ZMod p) • z := by rw [one_add_one_eq_two]
          _ = 0 := by rw [hp2, zero_smul]
      exact h2m (eK_add t)
    · intro hp2 h2K
      have h2A : eK_add 1 + eK_add 1 = 0 := by
        rw [← map_add, one_add_one_eq_two, h2K, map_zero]
      have h2z : (2 : ZMod p) • eK_add 1 = 0 := by
        rw [← one_add_one_eq_two, add_smul, one_smul]; exact h2A
      have h10 : eK_add 1 = 0 := by
        calc eK_add 1 = ((2 : ZMod p)⁻¹ * 2) • eK_add 1 := by rw [inv_mul_cancel₀ hp2, one_smul]
          _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • eK_add 1) := mul_smul _ _ _
          _ = 0 := by rw [h2z, smul_zero]
      exact one_ne_zero (eK_add.injective (h10.trans (map_zero eK_add).symm))
  have hK_alg : ∀ (t : K) (u : M) (r : MonoidAlgebra ℤ Gbar),
      αM.actAlg (t • u) r = t • αM.actAlg u r := by
    intro t u r
    induction r using RightAct.monoidAlgebra_ind with
    | h0 => simp [RightAct.actAlg_zero_right]
    | hadd a b iha ihb =>
      rw [RightAct.actAlg_add_right, RightAct.actAlg_add_right, smul_add, iha, ihb]
    | hsingle g z =>
      rw [RightAct.actAlg_single, RightAct.actAlg_single, ← hK_act t u g]
      exact (map_zsmul (DistribSMul.toAddMonoidHom M t) z (αM.act u g)).symm
  have hd_exists : ∃ d_el : C.A, brK c_bar (toM d_el) ≠ 0 := by
    by_contra hall; push Not at hall
    have hkill : ∀ m : M, br c_bar m = 0 := fun m => by
      obtain ⟨a, rfl⟩ := htoM_surj m
      have := congrArg eK_add (hall a)
      rw [AddEquiv.apply_symm_apply, map_zero] at this
      exact this
    have hker_inv : ∀ m ∈ (LinearMap.ker br).toAddSubgroup, ∀ g : Gbar,
        αM.act m g ∈ (LinearMap.ker br).toAddSubgroup := by
      intro m hm g
      change br (αM.act m g) = 0
      apply LinearMap.ext; intro n
      have hgn : αM.act (αM.act n g⁻¹) g = n := by rw [αM.act_mul, inv_mul_cancel, αM.act_one]
      rw [← hgn, hbr_inv]
      exact congrArg (fun l => l (αM.act n g⁻¹)) hm
    have hc_ker : c_bar ∈ (LinearMap.ker br).toAddSubgroup :=
      LinearMap.ext fun n => hkill n
    have hne_bot : (LinearMap.ker br).toAddSubgroup ≠ ⊥ := fun hbot =>
      hc_bar_ne (AddSubgroup.mem_bot.mp (hbot ▸ hc_ker))
    have htop := (hαM_simple _ hker_inv).resolve_left hne_bot
    have hx0k : x0 ∈ (LinearMap.ker br).toAddSubgroup := htop ▸ AddSubgroup.mem_top x0
    have hbr0 : br x0 y0 = 0 := congrArg (fun l => l y0) hx0k
    exact hxy0 (by change lam0 (br x0 y0) = 0; rw [hbr0, map_zero])
  obtain ⟨d_el, hd_ne⟩ := hd_exists
  have hactAlg_surj : Surjective (αM.actAlg c_bar) := by
    let Im : AddSubgroup M :=
      { carrier := Set.range (αM.actAlg c_bar)
        zero_mem' := ⟨0, αM.actAlg_zero_right c_bar⟩
        add_mem' := by
          rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
          exact ⟨r₁ + r₂, αM.actAlg_add_right c_bar r₁ r₂⟩
        neg_mem' := by
          rintro _ ⟨r, rfl⟩; refine ⟨-r, ?_⟩
          have h := αM.actAlg_add_right c_bar r (-r)
          rw [add_neg_cancel, αM.actAlg_zero_right] at h
          exact eq_neg_of_add_eq_zero_right h.symm }
    have hIm_inv : ∀ m ∈ Im, ∀ g : Gbar, αM.act m g ∈ Im := by
      rintro _ ⟨r, rfl⟩ g
      exact ⟨r * MonoidAlgebra.single g 1, by rw [αM.actAlg_mul_right, αM.actAlg_single, one_zsmul]⟩
    have hIm_ne : Im ≠ ⊥ := fun hbot =>
      hc_bar_ne (AddSubgroup.mem_bot.mp (hbot ▸ (⟨1, αM.actAlg_one_right c_bar⟩ : c_bar ∈ Im)))
    have hIm_top := (hαM_simple Im hIm_inv).resolve_left hIm_ne
    intro m
    have hm : m ∈ Im := hIm_top ▸ AddSubgroup.mem_top m
    exact hm
  refine ⟨K, hFieldK, hFinK, hModKM, ⟨?_⟩⟩
  exact CoverK.mk
    αM hαM_apply hαM_simple (fun t m g => (hK_act t m g).symm) hK_alg hK2_le_M hK_gt2 hcharK
    eK heK_zero heK_add heK_add_coe heK_sub brK hbrK_apply
    hbrK_add_left hbrK_add_right hbrK_smul_left hbrK_smul_right hbrK_inv hbrK_alt
    c c_bar hc_bar hc_bar_ne d_el hd_ne S toK htoK_surj hS_act hI_sub_S hactAlg_surj

/-- Bundle of `Atilde = A / A'` action, commutator map `commAt`, Corollary 6.4, and Lemma 6.6. -/
private structure CoverAtilde (C : CoverData G p) [C.A.Normal] [C.B.Normal] [Finite (G ⧸ C.B)]
    (M : Type u) [AddCommGroup M] [Module (ZMod p) M] [Finite M] (toM : C.A → M)
    (K : Type u) [Field K] [Finite K] [Module K M] (F : CoverK C M toM K)
    (Atilde : Type u) [AddCommGroup Atilde] (toAt : C.A → Atilde) where
  αAt : RightAct (G ⧸ C.B) Atilde
  hαAt_apply : ∀ (a : C.A) (g : G ⧸ C.B), αAt.act (toAt a) g = toAt (conjRA C.hBA_bot a g)
  atToM : Atilde →+ M
  hatToM_apply : ∀ a : C.A, atToM (toAt a) = toM a
  hatToM_act : ∀ (a : Atilde) (g : G ⧸ C.B), atToM (αAt.act a g) = F.αM.act (atToM a) g
  hatToM_alg : ∀ (a : Atilde) (r : MonoidAlgebra ℤ (G ⧸ C.B)),
    atToM (αAt.actAlg a r) = F.αM.actAlg (atToM a) r
  commAt : Atilde → (G ⧸ C.B) → C.A
  hcommAt_apply : ∀ (a : C.A) (y : G),
    (commAt (toAt a) (QuotientGroup.mk' C.B y) : G) = ⁅(a : G), y⁆
  hcommAt_toAt : ∀ (a : Atilde) (g : G ⧸ C.B),
    toAt (commAt a g) = αAt.actAlg a (1 - MonoidAlgebra.single g⁻¹ 1)
  hcommAt_toM : ∀ (a : Atilde) (g : G ⧸ C.B),
    toM (commAt a g) = F.αM.actAlg (atToM a) (1 - MonoidAlgebra.single g⁻¹ 1)
  hcommAt_add : ∀ (a b : Atilde) (g : G ⧸ C.B),
    (commAt (a + b) g : G) =
      (commAt a g : G) * (commAt b g : G) *
      (F.eK (F.brK (toM (commAt b g)) (toM (commAt a g)) +
        F.brK (atToM a) (toM (commAt b g))) : G)
  hcor_6_4 : ∀ (L : List ((G ⧸ C.B) × Bool)), evalAlg L = 0 →
    ∀ (a : C.A) (μ : F.S), toM a = F.toK μ • F.c_bar →
    ∃ hL_c : (evalProd C.hBA_bot F.c L : G) ∈ ⁅C.A, C.A⁆,
    ∃ hL_a : (evalProd C.hBA_bot a L : G) ∈ ⁅C.A, C.A⁆,
    F.eK.symm ⟨(evalProd C.hBA_bot a L : G), hL_a⟩ =
      F.toK μ ^ 2 * F.eK.symm ⟨(evalProd C.hBA_bot F.c L : G), hL_c⟩
  hcomm_word : ∀ (r : MonoidAlgebra ℤ (G ⧸ C.B)) (g : G ⧸ C.B),
    ∃ L : List ((G ⧸ C.B) × Bool),
      evalAlg L = r * (1 - MonoidAlgebra.single g⁻¹ 1) ∧
      ∀ a : C.A, evalProd C.hBA_bot a L = commAt (αAt.actAlg (toAt a) r) g
  hlem_6_6 : ∀ s : F.S,
    s.1 * (1 - MonoidAlgebra.single (QuotientGroup.mk' C.B F.d_el.1)⁻¹ 1) = 0 → F.toK s = 0

/-- Build `CoverAtilde` (Corollary 6.4, commutator words, and Lemma 6.6). -/
private lemma cover_build_Atilde (C : CoverData G p) [C.A.Normal] [C.B.Normal] [Finite (G ⧸ C.B)]
    (M : Type u) [AddCommGroup M] [Module (ZMod p) M] [Finite M] (toM : C.A → M)
    (htoM_mul : ∀ a₁ a₂ : C.A, toM (a₁ * a₂) = toM a₁ + toM a₂)
    (htoM_eq_iff : ∀ a₁ a₂ : C.A, toM a₁ = toM a₂ ↔ (a₁ : G)⁻¹ * (a₂ : G) ∈ C.B)
    (K : Type u) [Field K] [Finite K] [Module K M] (F : CoverK C M toM K)
    (Atilde : Type u) [AddCommGroup Atilde] (toAt : C.A → Atilde)
    (htoAt_mul : ∀ a₁ a₂ : C.A, toAt (a₁ * a₂) = toAt a₁ + toAt a₂)
    (htoAt_eq_iff : ∀ a₁ a₂ : C.A, toAt a₁ = toAt a₂ ↔ (a₁ : G)⁻¹ * (a₂ : G) ∈ ⁅C.A, C.A⁆)
    (htoAt_surj : Surjective toAt) :
    Nonempty (CoverAtilde C M toM K F Atilde toAt) := by
  classical
  let Gbar := G ⧸ C.B
  let qB : G →* Gbar := QuotientGroup.mk' C.B
  have hqB_surj : Surjective qB := QuotientGroup.mk'_surjective C.B
  have htoAt_one : toAt 1 = 0 := by
    have h := htoAt_mul 1 1; rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add (toAt 1)).symm)
  have htoAt_inv : ∀ a : C.A, toAt a⁻¹ = -(toAt a) := fun a => by
    have h := htoAt_mul a a⁻¹; rw [mul_inv_cancel, htoAt_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have htoM_one : toM 1 = 0 := by
    have h := htoM_mul 1 1; rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add (toM 1)).symm)
  choose liftAt hliftAt using fun a : Atilde => htoAt_surj a
  have hconj_A' : ∀ (a₁ a₂ : C.A) (g : Gbar), toAt a₁ = toAt a₂ →
      toAt (conjRA C.hBA_bot a₁ g) = toAt (conjRA C.hBA_bot a₂ g) := by
    intro a₁ a₂ g heq
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
    have hA'mem : (a₁ : G)⁻¹ * (a₂ : G) ∈ ⁅C.A, C.A⁆ := (htoAt_eq_iff a₁ a₂).mp heq
    rw [htoAt_eq_iff, conjRA_mk, conjRA_mk]
    have hN : (⁅C.A, C.A⁆ : Subgroup G).Normal := inferInstance
    have hconj := hN.conj_mem' _ hA'mem y
    convert hconj using 1; group
  let αAt : RightAct Gbar Atilde :=
    { act := fun a g => toAt (conjRA C.hBA_bot (liftAt a) g)
      act_one := fun a => by rw [conjRA_one, hliftAt]
      act_mul := fun a g₁ g₂ => by rw [hconj_A' _ _ g₂ (hliftAt _), conjRA_mul_act]
      act_add := fun a₁ a₂ g => by
        have h12 : toAt (liftAt (a₁ + a₂)) = toAt (liftAt a₁ * liftAt a₂) := by
          rw [htoAt_mul, hliftAt, hliftAt, hliftAt]
        rw [hconj_A' _ _ g h12, conjRA_mul_left, htoAt_mul] }
  have hαAt_apply : ∀ (a : C.A) (g : Gbar), αAt.act (toAt a) g = toAt (conjRA C.hBA_bot a g) :=
    fun a g => hconj_A' _ _ g (hliftAt (toAt a))
  have htoM_of_toAt : ∀ a₁ a₂ : C.A, toAt a₁ = toAt a₂ → toM a₁ = toM a₂ := fun a₁ a₂ h =>
    (htoM_eq_iff a₁ a₂).mpr (C.hA'B ((htoAt_eq_iff a₁ a₂).mp h))
  let atToM : Atilde →+ M :=
    { toFun := fun a => toM (liftAt a)
      map_zero' := (htoM_of_toAt _ 1 ((hliftAt 0).trans htoAt_one.symm)).trans htoM_one
      map_add' := fun a₁ a₂ => by
        have h1 : toAt (liftAt (a₁ + a₂)) = toAt (liftAt a₁ * liftAt a₂) := by
          rw [htoAt_mul, hliftAt, hliftAt, hliftAt]
        exact (htoM_of_toAt _ _ h1).trans (htoM_mul _ _) }
  have hatToM_apply : ∀ a : C.A, atToM (toAt a) = toM a := fun a =>
    htoM_of_toAt _ a (hliftAt (toAt a))
  have hatToM_act : ∀ (a : Atilde) (g : Gbar), atToM (αAt.act a g) = F.αM.act (atToM a) g := by
    intro a g
    obtain ⟨u, rfl⟩ := htoAt_surj a
    rw [hαAt_apply, hatToM_apply, hatToM_apply, F.hαM_apply]
  have hatToM_alg : ∀ (a : Atilde) (r : MonoidAlgebra ℤ Gbar),
      atToM (αAt.actAlg a r) = F.αM.actAlg (atToM a) r := by
    intro a r
    induction r using RightAct.monoidAlgebra_ind with
    | h0 => simp only [RightAct.actAlg_zero_right, map_zero]
    | hadd r₁ r₂ ih₁ ih₂ =>
      rw [RightAct.actAlg_add_right, RightAct.actAlg_add_right, map_add, ih₁, ih₂]
    | hsingle g z =>
      rw [RightAct.actAlg_single, RightAct.actAlg_single, map_zsmul, hatToM_act]
  have hcomm_indep : ∀ (a₁ a₂ : C.A) (y₁ y₂ : G),
      toAt a₁ = toAt a₂ → qB y₁ = qB y₂ → ⁅(a₁ : G), y₁⁆ = ⁅(a₂ : G), y₂⁆ := by
    intro a₁ a₂ y₁ y₂ ha hy
    have hA'mem : (a₁ : G)⁻¹ * (a₂ : G) ∈ ⁅C.A, C.A⁆ := (htoAt_eq_iff a₁ a₂).mp ha
    have hBmem : y₁⁻¹ * y₂ ∈ C.B := by
      have h1 : qB (y₁⁻¹ * y₂) = 1 := by rw [map_mul, map_inv, hy, inv_mul_cancel]
      exact (QuotientGroup.ker_mk' C.B ▸ h1 : y₁⁻¹ * y₂ ∈ C.B)
    have ha2 : (a₂ : G) = (a₁ : G) * ((a₁ : G)⁻¹ * (a₂ : G)) := by group
    have hy2 : y₂ = y₁ * (y₁⁻¹ * y₂) := by group
    have hcommA' : ⁅(a₁ : G)⁻¹ * (a₂ : G), y₁⁆ = 1 :=
      Subgroup.mem_bot.mp (C.hA'G_bot ▸ Subgroup.commutator_mem_commutator hA'mem (Subgroup.mem_top y₁))
    have hcommB : ⁅(a₂ : G), y₁⁻¹ * y₂⁆ = 1 := by
      rw [← inv_eq_one, commutatorElement_inv]
      exact Subgroup.mem_bot.mp (C.hBA_bot ▸ Subgroup.commutator_mem_commutator hBmem a₂.2)
    have hstep1 : ⁅(a₂ : G), y₁⁆ = ⁅(a₁ : G), y₁⁆ := by
      rw [ha2]
      have hid : ⁅(a₁ : G) * ((a₁ : G)⁻¹ * (a₂ : G)), y₁⁆ =
          ((a₁ : G) * ⁅(a₁ : G)⁻¹ * (a₂ : G), y₁⁆ * (a₁ : G)⁻¹) * ⁅(a₁ : G), y₁⁆ := by
        simp only [commutatorElement_def]; group
      rw [hid, hcommA']; group
    have hstep2 : ⁅(a₂ : G), y₂⁆ = ⁅(a₂ : G), y₁⁆ := by
      rw [hy2]
      have hid : ⁅(a₂ : G), y₁ * (y₁⁻¹ * y₂)⁆ =
          ⁅(a₂ : G), y₁⁆ * (y₁ * ⁅(a₂ : G), y₁⁻¹ * y₂⁆ * y₁⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [hid, hcommB]; group
    exact (hstep2.trans hstep1).symm
  let commAt (a : Atilde) (g : Gbar) : C.A :=
    ⟨⁅(liftAt a : G), Quotient.out g⁆, by
      have hmem : ⁅(liftAt a : G), Quotient.out g⁆ =
          (liftAt a : G) * (Quotient.out g * (liftAt a : G)⁻¹ * (Quotient.out g)⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [hmem]
      exact C.A.mul_mem (liftAt a).2 (C.hAn.conj_mem _ (C.A.inv_mem (liftAt a).2) _)⟩
  have hcommAt_apply : ∀ (a : C.A) (y : G), (commAt (toAt a) (qB y) : G) = ⁅(a : G), y⁆ := fun a y =>
    hcomm_indep _ a _ y (hliftAt (toAt a)) (Quotient.out_eq (qB y))
  have hcommAt_toAt : ∀ (a : Atilde) (g : Gbar),
      toAt (commAt a g) = αAt.actAlg a (1 - MonoidAlgebra.single g⁻¹ 1) := by
    intro a g
    obtain ⟨u, rfl⟩ := htoAt_surj a
    obtain ⟨y, rfl⟩ := hqB_surj g
    have h1 : (commAt (toAt u) (qB y) : G) = (u : G) * (conjRA C.hBA_bot u (qB y)⁻¹ : G)⁻¹ := by
      rw [hcommAt_apply u y,
        show (qB y)⁻¹ = QuotientGroup.mk y⁻¹ from (map_inv qB y).symm, conjRA_mk]
      simp only [commutatorElement_def]; group
    have hsub : commAt (toAt u) (qB y) = u * (conjRA C.hBA_bot u (qB y)⁻¹)⁻¹ := Subtype.ext h1
    rw [hsub, htoAt_mul, htoAt_inv, ← hαAt_apply u (qB y)⁻¹,
      sub_eq_add_neg, RightAct.actAlg_add_right, RightAct.actAlg_one_right]
    congr 1
    have hneg : -(MonoidAlgebra.single (qB y)⁻¹ (1 : ℤ)) = MonoidAlgebra.single (qB y)⁻¹ (-1) := by
      ext h; simp [MonoidAlgebra.coeff_single]
    rw [hneg, RightAct.actAlg_single, neg_one_zsmul]
  have hcommAt_toM : ∀ (a : Atilde) (g : Gbar),
      toM (commAt a g) = F.αM.actAlg (atToM a) (1 - MonoidAlgebra.single g⁻¹ 1) := fun a g => by
    rw [← hatToM_apply, hcommAt_toAt, hatToM_alg]
  have hcommAt_add : ∀ (a b : Atilde) (g : Gbar),
      (commAt (a + b) g : G) =
        (commAt a g : G) * (commAt b g : G) *
        (F.eK (F.brK (toM (commAt b g)) (toM (commAt a g)) +
          F.brK (atToM a) (toM (commAt b g))) : G) := by
    intro a b g
    obtain ⟨u, rfl⟩ := htoAt_surj a
    obtain ⟨v, rfl⟩ := htoAt_surj b
    obtain ⟨y, rfl⟩ := hqB_surj g
    rw [← htoAt_mul, hcommAt_apply (u * v) y, hcommAt_apply u y, hcommAt_apply v y,
      F.heK_add_coe, hatToM_apply,
      F.hbrK_apply (commAt (toAt v) (qB y)) (commAt (toAt u) (qB y)),
      F.hbrK_apply u (commAt (toAt v) (qB y)),
      hcommAt_apply v y, hcommAt_apply u y]
    have hvyA : ⁅(v : G), y⁆ ∈ C.A := by
      have := (commAt (toAt v) (qB y)).2; rwa [hcommAt_apply v y] at this
    have huyA : ⁅(u : G), y⁆ ∈ C.A := by
      have := (commAt (toAt u) (qB y)).2; rwa [hcommAt_apply u y] at this
    have hcent1 : (u : G) * ⁅(v : G), y⁆ * (u : G)⁻¹ = ⁅(u : G), ⁅(v : G), y⁆⁆ * ⁅(v : G), y⁆ := by
      simp only [commutatorElement_def]; group
    have hcent2 : ⁅(v : G), y⁆ * ⁅(u : G), y⁆ = ⁅⁅(v : G), y⁆, ⁅(u : G), y⁆⁆ * ⁅(u : G), y⁆ * ⁅(v : G), y⁆ := by
      simp only [commutatorElement_def]; group
    have hcomm_u : ∀ w : G, ⁅(u : G), ⁅(v : G), y⁆⁆ * w = w * ⁅(u : G), ⁅(v : G), y⁆⁆ := fun w =>
      commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (C.hA'G_bot ▸ Subgroup.commutator_mem_commutator
          (Subgroup.commutator_mem_commutator u.2 hvyA) (Subgroup.mem_top w)))
    have hcomm_vu : ∀ w : G, ⁅⁅(v : G), y⁆, ⁅(u : G), y⁆⁆ * w = w * ⁅⁅(v : G), y⁆, ⁅(u : G), y⁆⁆ := fun w =>
      commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (C.hA'G_bot ▸ Subgroup.commutator_mem_commutator
          (Subgroup.commutator_mem_commutator hvyA huyA) (Subgroup.mem_top w)))
    calc ⁅((u * v : C.A) : G), y⁆
        = ((u : G) * ⁅(v : G), y⁆ * (u : G)⁻¹) * ⁅(u : G), y⁆ := by
          simp only [Subgroup.coe_mul, commutatorElement_def]; group
      _ = ⁅(u : G), ⁅(v : G), y⁆⁆ * (⁅(v : G), y⁆ * ⁅(u : G), y⁆) := by rw [hcent1, mul_assoc]
      _ = ⁅(u : G), ⁅(v : G), y⁆⁆ * (⁅⁅(v : G), y⁆, ⁅(u : G), y⁆⁆ * ⁅(u : G), y⁆ * ⁅(v : G), y⁆) := by
          rw [hcent2]
      _ = ⁅(u : G), y⁆ * ⁅(v : G), y⁆ * (⁅⁅(v : G), y⁆, ⁅(u : G), y⁆⁆ * ⁅(u : G), ⁅(v : G), y⁆⁆) := by
          rw [hcomm_u, mul_assoc ⁅⁅(v : G), y⁆, ⁅(u : G), y⁆⁆, hcomm_vu (⁅(u : G), y⁆ * ⁅(v : G), y⁆)]
          group
  have hcor_6_4 : ∀ (L : List (Gbar × Bool)), evalAlg L = 0 →
      ∀ (a : C.A) (μ : F.S), toM a = F.toK μ • F.c_bar →
      ∃ hL_c : (evalProd C.hBA_bot F.c L : G) ∈ ⁅C.A, C.A⁆,
      ∃ hL_a : (evalProd C.hBA_bot a L : G) ∈ ⁅C.A, C.A⁆,
      F.eK.symm ⟨(evalProd C.hBA_bot a L : G), hL_a⟩ =
        F.toK μ ^ 2 * F.eK.symm ⟨(evalProd C.hBA_bot F.c L : G), hL_c⟩ := by
    intro L hL0 a μ haM
    obtain ⟨pairs, hpairs⟩ := lemma_6_3 C.hBA_bot C.hA'G_bot L hL0
    have hmem : ∀ u : C.A, (evalProd C.hBA_bot u L : G) ∈ ⁅C.A, C.A⁆ := fun u => by
      rw [hpairs u]
      have : ∀ ps : List (Gbar × Gbar),
          (ps.map fun q => ⁅(conjRA C.hBA_bot u q.1 : G), (conjRA C.hBA_bot u q.2 : G)⁆).prod ∈ ⁅C.A, C.A⁆ := by
        intro ps; induction ps with
        | nil => exact Subgroup.one_mem _
        | cons q rest ih =>
          rw [List.map_cons, List.prod_cons]
          exact Subgroup.mul_mem _
            (Subgroup.commutator_mem_commutator (conjRA C.hBA_bot u q.1).2 (conjRA C.hBA_bot u q.2).2) ih
      exact this pairs
    refine ⟨hmem F.c, hmem a, ?_⟩
    have hval : ∀ u : C.A,
        F.eK.symm ⟨(evalProd C.hBA_bot u L : G), hmem u⟩ =
          (pairs.map fun q => F.brK (F.αM.act (toM u) q.1) (F.αM.act (toM u) q.2)).sum := by
      intro u
      apply F.eK.injective
      rw [F.eK.apply_symm_apply]
      apply Subtype.ext
      change (evalProd C.hBA_bot u L : G) = (F.eK _ : G)
      rw [hpairs u]
      clear * - F
      induction pairs with
      | nil => simp [F.heK_zero]
      | cons q rest ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, F.heK_add, Subgroup.coe_mul, ← ih]
        congr 1
        rw [F.hαM_apply, F.hαM_apply, F.hbrK_apply]
    rw [hval a, hval F.c, haM, F.hc_bar]
    clear * - F
    induction pairs with
    | nil => simp
    | cons q rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, ← ih]
      congr 1
      rw [F.hK_act, F.hK_act, F.hbrK_smul_left, F.hbrK_smul_right]
      ring
  have hcomm_word : ∀ (r : MonoidAlgebra ℤ Gbar) (g : Gbar),
      ∃ L : List (Gbar × Bool),
        evalAlg L = r * (1 - MonoidAlgebra.single g⁻¹ 1) ∧
        ∀ a : C.A, evalProd C.hBA_bot a L = commAt (αAt.actAlg (toAt a) r) g := by
    intro r g
    obtain ⟨Lr, hLr⟩ := exists_list_evalAlg r
    let L := Lr ++ (Lr.reverse.map fun q => (q.1 * g⁻¹, !q.2))
    refine ⟨L, ?_, ?_⟩
    · have hrev : ∀ M : List (Gbar × Bool),
          evalAlg (M.reverse.map fun q => (q.1 * g⁻¹, !q.2)) =
            -(evalAlg M * MonoidAlgebra.single g⁻¹ 1) := by
        intro M
        induction M with
        | nil => simp [evalAlg]
        | cons q rest ih =>
          rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            evalAlg_append, ih, evalAlg_cons, evalAlg_nil, add_zero, evalAlg_cons, add_mul,
            MonoidAlgebra.single_mul_single]
          cases q.2 <;> simp [neg_add] <;> abel
      rw [evalAlg_append, hrev, hLr, mul_sub, mul_one]
      abel
    · intro a
      have hprod_rev : ∀ M : List (Gbar × Bool),
          evalProd C.hBA_bot a (M.reverse.map fun q => (q.1 * g⁻¹, !q.2)) =
            (conjRA C.hBA_bot (evalProd C.hBA_bot a M) g⁻¹)⁻¹ := by
        intro M
        induction M with
        | nil =>
          rw [List.reverse_nil, List.map_nil, evalProd_nil, conjRA_one_left, inv_one]
        | cons q rest ih =>
          rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            evalProd_append, ih, evalProd_cons, evalProd_nil, mul_one, evalProd_cons,
            conjRA_mul_left, mul_inv_rev]
          congr 1
          cases q.2
          · simp [conjRA_inv_left, conjRA_mul_act]
          · simp [conjRA_mul_act]
      have htoAt_Lr : ∀ M : List (Gbar × Bool),
          toAt (evalProd C.hBA_bot a M) = αAt.actAlg (toAt a) (evalAlg M) := by
        intro M
        induction M with
        | nil => rw [evalProd_nil, evalAlg_nil, RightAct.actAlg_zero_right, htoAt_one]
        | cons q rest ih =>
          rw [evalProd_cons, evalAlg_cons, htoAt_mul, ih, RightAct.actAlg_add_right,
            RightAct.actAlg_single]
          congr 1
          cases q.2
          · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_zsmul, htoAt_inv, hαAt_apply]
          · simp only [↓reduceIte, one_zsmul, hαAt_apply]
      obtain ⟨y, rfl⟩ := hqB_surj g
      apply Subtype.ext
      rw [evalProd_append, hprod_rev, Subgroup.coe_mul, Subgroup.coe_inv,
        show (qB y)⁻¹ = QuotientGroup.mk y⁻¹ from (map_inv qB y).symm, conjRA_mk]
      have h1 : (evalProd C.hBA_bot a Lr : G) * (y⁻¹⁻¹ * (evalProd C.hBA_bot a Lr : G) * y⁻¹)⁻¹ =
          ⁅(evalProd C.hBA_bot a Lr : G), y⁆ := by
        simp only [commutatorElement_def]; group
      rw [h1, ← hcommAt_apply (evalProd C.hBA_bot a Lr) y, htoAt_Lr, hLr]
  have hlem_6_6 : ∀ s : F.S,
      s.1 * (1 - MonoidAlgebra.single (qB F.d_el.1)⁻¹ 1) = 0 → F.toK s = 0 := by
    intro s hs0
    obtain ⟨L, hLalg, hLprod⟩ := hcomm_word s.1 (qB F.d_el.1)
    have hL0 : evalAlg L = 0 := hLalg.trans hs0
    have ht_ex : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
      by_contra hall; push Not at hall
      have hle2 : Nat.card K ≤ 2 := by
        let f : K → Bool := fun t => decide (t = 0)
        have hinj : Injective f := by
          intro a b hab
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · simp [f, ha, hb] at hab
          · simp [f, ha, hb] at hab
          · rw [hall a ha, hall b hb]
        calc Nat.card K ≤ Nat.card Bool := Nat.card_le_card_of_injective f hinj
          _ = 2 := by simp
      have := F.hK_gt2; omega
    obtain ⟨t, ht0, ht1⟩ := ht_ex
    obtain ⟨μ, hμ⟩ := F.htoK_surj t
    obtain ⟨a, ha⟩ := F.hactAlg_surj (t • F.c_bar)
    obtain ⟨u_a, hu_a⟩ := htoAt_surj (αAt.actAlg (toAt F.c) a)
    have haM : toM u_a = F.toK μ • F.c_bar := by
      rw [← hatToM_apply, hu_a, hatToM_alg, hatToM_apply, F.hc_bar, ha, hμ]
    obtain ⟨hLc, hLa, heq⟩ := hcor_6_4 L hL0 u_a μ haM
    have hval_u : ∀ u : C.A, ∀ hu : (evalProd C.hBA_bot u L : G) ∈ ⁅C.A, C.A⁆,
        F.eK.symm ⟨(evalProd C.hBA_bot u L : G), hu⟩ =
          F.brK (F.αM.actAlg (toM u) s.1) (toM F.d_el) := by
      intro u hu
      apply F.eK.injective
      rw [F.eK.apply_symm_apply]
      apply Subtype.ext
      change (evalProd C.hBA_bot u L : G) = (F.eK (F.brK (F.αM.actAlg (toM u) s.1) (toM F.d_el)) : G)
      rw [hLprod u]
      obtain ⟨v, hv⟩ := htoAt_surj (αAt.actAlg (toAt u) s.1)
      have hvM : toM v = F.αM.actAlg (toM u) s.1 := by
        rw [← hatToM_apply, hv, hatToM_alg, hatToM_apply]
      rw [← hv, ← hvM, F.hbrK_apply, hcommAt_apply v F.d_el.1]
    have hs1 : F.αM.actAlg F.c_bar s.1 = F.toK s • F.c_bar := by
      simpa [mul_one, RightAct.actAlg_one_right] using F.hS_act s 1
    rw [hval_u u_a hLa, hval_u F.c hLc, haM, F.hc_bar, F.hK_alg, hs1,
      F.hbrK_smul_left, F.hbrK_smul_left, hμ] at heq
    have hfac : (t - t ^ 2) * F.toK s * F.brK F.c_bar (toM F.d_el) = 0 := by
      calc (t - t ^ 2) * F.toK s * F.brK F.c_bar (toM F.d_el)
          = t * (F.toK s * F.brK F.c_bar (toM F.d_el)) -
            t ^ 2 * (F.toK s * F.brK F.c_bar (toM F.d_el)) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    have htt : t - t ^ 2 ≠ 0 := by
      intro h0
      have h1 : t * (1 - t) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp h1 with h | h
      · exact ht0 h
      · exact ht1 (sub_eq_zero.mp h).symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right F.hd_ne)).resolve_left htt
  exact ⟨{
    αAt, hαAt_apply, atToM, hatToM_apply, hatToM_act, hatToM_alg,
    commAt, hcommAt_apply, hcommAt_toAt, hcommAt_toM, hcommAt_add,
    hcor_6_4, hcomm_word, hlem_6_6 }⟩

/-- Nikolov-Segal Lemma 6.8 (`dim`): `|M|^m ≤ |U| * |M|^d` and surjectivity of `Ξ` on `1 - y`. -/
private lemma cover_lemma_6_8 (C : CoverData G p) [C.A.Normal] [C.B.Normal] [Finite (G ⧸ C.B)]
    (M : Type u) [AddCommGroup M] [Module (ZMod p) M] [Finite M] (toM : C.A → M)
    (K : Type u) [Field K] [Finite K] [Module K M] (F : CoverK C M toM K)
    (d : ℕ) (g0 : Fin d → G) (hg0 : C.B ⊔ Subgroup.closure (Set.range g0) = ⊤)
    (m : ℕ) (x : Fin m → G) (hx : C.B ⊔ Subgroup.closure (Set.range x) = ⊤) :
    let Gbar := G ⧸ C.B
    let qB : G →* Gbar := QuotientGroup.mk' C.B
    let R := MonoidAlgebra ℤ Gbar
    let dx : Fin m → R := fun j => 1 - MonoidAlgebra.single (qB (x j))⁻¹ 1
    let dd : R := 1 - MonoidAlgebra.single (qB F.d_el.1)⁻¹ 1
    let Ξ : (Fin m → R) → R := fun r => ∑ j : Fin m, r j * dx j
    let V : Set (Fin m → R) := {r | ∃ s : F.S, Ξ r = s.1 * dd}
    let θR : (Fin m → R) → (Fin m → M) := fun r j => F.αM.actAlg F.c_bar (r j)
    (∀ y : Gbar, 1 - MonoidAlgebra.single y 1 ∈ Set.range Ξ) ∧
    (∀ U : Submodule K (Fin m → M), (U : Set (Fin m → M)) = θR '' V →
      Nat.card M ^ m ≤ Nat.card U * Nat.card M ^ d) := by
  classical
  let Gbar := G ⧸ C.B
  let qB : G →* Gbar := QuotientGroup.mk' C.B
  have hqB_surj : Surjective qB := QuotientGroup.mk'_surjective C.B
  let R := MonoidAlgebra ℤ Gbar
  let g : Fin d → Gbar := fun i => qB (g0 i)
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    have hmap : (C.B ⊔ Subgroup.closure (Set.range g0)).map qB = Subgroup.closure (Set.range g) := by
      rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff C.B).mpr (by rw [QuotientGroup.ker_mk']), bot_sup_eq,
        MonoidHom.map_closure, ← Set.range_comp]; rfl
    rw [← hmap, hg0]
    exact Subgroup.map_top_of_surjective qB hqB_surj
  let xbar : Fin m → Gbar := fun j => qB (x j)
  let dx : Fin m → R := fun j => 1 - MonoidAlgebra.single (xbar j)⁻¹ 1
  let dd : R := 1 - MonoidAlgebra.single (qB F.d_el.1)⁻¹ 1
  let Ξ : (Fin m → R) → R := fun r => ∑ j : Fin m, r j * dx j
  let V : Set (Fin m → R) := {r | ∃ s : F.S, Ξ r = s.1 * dd}
  let θR : (Fin m → R) → (Fin m → M) := fun r j => F.αM.actAlg F.c_bar (r j)
  have hΞ_all : ∀ y : Gbar, 1 - MonoidAlgebra.single y 1 ∈ Set.range Ξ := by
    have hIm_zero : (0 : R) ∈ Set.range Ξ := ⟨fun _ => 0, by dsimp [Ξ]; simp⟩
    have hIm_add : ∀ {l₁ l₂}, l₁ ∈ Set.range Ξ → l₂ ∈ Set.range Ξ → l₁ + l₂ ∈ Set.range Ξ := by
      rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
      refine ⟨r₁ + r₂, ?_⟩
      dsimp only [Ξ]; simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hIm_neg : ∀ {l}, l ∈ Set.range Ξ → -l ∈ Set.range Ξ := by
      rintro _ ⟨r, rfl⟩
      refine ⟨fun j => -r j, ?_⟩
      dsimp only [Ξ]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => neg_mul (r j) (dx j)
    have hIm_mul : ∀ (s : R) {l}, l ∈ Set.range Ξ → s * l ∈ Set.range Ξ := by
      rintro s _ ⟨r, rfl⟩
      refine ⟨fun j => s * r j, ?_⟩
      dsimp only [Ξ]; simp_rw [mul_assoc, ← Finset.mul_sum]
    let Hsub : Subgroup Gbar :=
      { carrier := {y | 1 - MonoidAlgebra.single y 1 ∈ Set.range Ξ}
        one_mem' := by
          change (1 : R) - MonoidAlgebra.single 1 1 ∈ Set.range Ξ
          have h1 : (1 : R) = MonoidAlgebra.single 1 1 := rfl
          rw [← h1, sub_self]; exact hIm_zero
        mul_mem' := fun {y₁ y₂} h₁ h₂ => by
          change (1 : R) - MonoidAlgebra.single (y₁ * y₂) 1 ∈ Set.range Ξ
          have hid : (1 : R) - MonoidAlgebra.single (y₁ * y₂) 1 =
              (1 - MonoidAlgebra.single y₁ 1) +
              MonoidAlgebra.single y₁ 1 * (1 - MonoidAlgebra.single y₂ 1) := by
            rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]; abel
          rw [hid]; exact hIm_add h₁ (hIm_mul _ h₂)
        inv_mem' := fun {y} hy => by
          change (1 : R) - MonoidAlgebra.single y⁻¹ 1 ∈ Set.range Ξ
          have hid : (1 : R) - MonoidAlgebra.single y⁻¹ 1 =
              -(MonoidAlgebra.single y⁻¹ 1 * (1 - MonoidAlgebra.single y 1)) := by
            rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel]
            have h1 : (1 : R) = MonoidAlgebra.single 1 1 := rfl
            rw [← h1]; abel
          rw [hid]; exact hIm_neg (hIm_mul _ hy) }
    have htop : Hsub = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨z, rfl⟩ := hqB_surj y
      have hz : z ∈ C.B ⊔ Subgroup.closure (Set.range x) := hx ▸ Subgroup.mem_top z
      have hle : C.B ⊔ Subgroup.closure (Set.range x) ≤ Hsub.comap qB := by
        refine sup_le ?_ ?_
        · intro b hb
          change qB b ∈ Hsub
          have : qB b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
          rw [this]; exact Hsub.one_mem
        · rw [Subgroup.closure_le]
          rintro _ ⟨j, rfl⟩
          have hinv : (xbar j)⁻¹ ∈ Hsub :=
            ⟨fun i => if i = j then 1 else 0, by simp [Ξ, dx]⟩
          have h1 := Hsub.inv_mem hinv
          rw [inv_inv] at h1
          exact h1
      exact hle hz
    intro y
    have hy : y ∈ Hsub := htop ▸ Subgroup.mem_top y
    exact hy
  refine ⟨hΞ_all, fun U hU => ?_⟩
  let dg : Fin d → R := fun i => 1 - MonoidAlgebra.single (g i)⁻¹ 1
  let Laug : Set R := {r : R | ∃ a : Fin d → R, r = ∑ i : Fin d, a i * dg i}
  have hLaug_zero : (0 : R) ∈ Laug := ⟨fun _ => 0, by simp⟩
  have hLaug_add : ∀ {r₁ r₂}, r₁ ∈ Laug → r₂ ∈ Laug → r₁ + r₂ ∈ Laug := by
    rintro r₁ r₂ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
    refine ⟨a₁ + a₂, ?_⟩
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hLaug_neg : ∀ {r}, r ∈ Laug → -r ∈ Laug := by
    rintro r ⟨a, rfl⟩
    refine ⟨fun i => -a i, ?_⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_mul (a i) (dg i)).symm
  have hLaug_mul : ∀ (s : R) {r}, r ∈ Laug → s * r ∈ Laug := by
    rintro s r ⟨a, rfl⟩
    refine ⟨fun i => s * a i, ?_⟩
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hLaug_all : ∀ y : Gbar, 1 - MonoidAlgebra.single y 1 ∈ Laug := by
    let Hsub : Subgroup Gbar :=
      { carrier := {y | 1 - MonoidAlgebra.single y 1 ∈ Laug}
        one_mem' := by
          change (1 : R) - MonoidAlgebra.single 1 1 ∈ Laug
          have h1 : (1 : R) = MonoidAlgebra.single 1 1 := rfl
          rw [← h1, sub_self]; exact hLaug_zero
        mul_mem' := fun {y₁ y₂} h₁ h₂ => by
          change (1 : R) - MonoidAlgebra.single (y₁ * y₂) 1 ∈ Laug
          have hid : (1 : R) - MonoidAlgebra.single (y₁ * y₂) 1 =
              (1 - MonoidAlgebra.single y₁ 1) +
              MonoidAlgebra.single y₁ 1 * (1 - MonoidAlgebra.single y₂ 1) := by
            rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]; abel
          rw [hid]; exact hLaug_add h₁ (hLaug_mul _ h₂)
        inv_mem' := fun {y} hy => by
          change (1 : R) - MonoidAlgebra.single y⁻¹ 1 ∈ Laug
          have hid : (1 : R) - MonoidAlgebra.single y⁻¹ 1 =
              -(MonoidAlgebra.single y⁻¹ 1 * (1 - MonoidAlgebra.single y 1)) := by
            rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel]
            have h1 : (1 : R) = MonoidAlgebra.single 1 1 := rfl
            rw [← h1]; abel
          rw [hid]; exact hLaug_neg (hLaug_mul _ hy) }
    have hle : Subgroup.closure (Set.range g) ≤ Hsub := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      have hinv : (g i)⁻¹ ∈ Hsub := ⟨fun j => if j = i then 1 else 0, by simp [dg]⟩
      have h1 := Hsub.inv_mem hinv
      rw [inv_inv] at h1
      exact h1
    intro y
    have hy : y ∈ Hsub := hle (hg ▸ Subgroup.mem_top y)
    exact hy
  have hΞ_mem : ∀ r : Fin m → R, Ξ r ∈ Laug := by
    intro r
    dsimp only [Ξ]
    have hsum : ∀ s : Finset (Fin m), (∑ j ∈ s, r j * dx j) ∈ Laug := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hLaug_zero]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact hLaug_add (hLaug_mul (r j) (hLaug_all (xbar j)⁻¹)) ih
    exact hsum Finset.univ
  have hΞ_surj : ∀ l ∈ Laug, ∃ r : Fin m → R, Ξ r = l := by
    have hIm_zero : (0 : R) ∈ Set.range Ξ := ⟨fun _ => 0, by dsimp [Ξ]; simp⟩
    have hIm_add : ∀ {l₁ l₂}, l₁ ∈ Set.range Ξ → l₂ ∈ Set.range Ξ → l₁ + l₂ ∈ Set.range Ξ := by
      rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
      refine ⟨r₁ + r₂, ?_⟩
      dsimp only [Ξ]; simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hIm_mul : ∀ (s : R) {l}, l ∈ Set.range Ξ → s * l ∈ Set.range Ξ := by
      rintro s _ ⟨r, rfl⟩
      refine ⟨fun j => s * r j, ?_⟩
      dsimp only [Ξ]; simp_rw [mul_assoc, ← Finset.mul_sum]
    rintro l ⟨a, rfl⟩
    have hsum : ∀ s : Finset (Fin d), (∑ i ∈ s, a i * dg i) ∈ Set.range Ξ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hIm_zero]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact hIm_add (hIm_mul (a i) (hΞ_all (g i)⁻¹)) ih
    exact hsum Finset.univ
  let bM := Module.Basis.ofVectorSpace K M
  have : Finite (Module.Basis.ofVectorSpaceIndex K M) := Finite.of_injective bM bM.injective
  letI : Fintype (Module.Basis.ofVectorSpaceIndex K M) := Fintype.ofFinite _
  let ιM := Module.Basis.ofVectorSpaceIndex K M
  have hcard_M_eq : Nat.card M = Nat.card K ^ Nat.card ιM := by
    have he := bM.equivFun.toEquiv
    rw [Nat.card_congr he, Nat.card_fun]
  have ha0_ex : ∃ a0 : ιM, bM.repr F.c_bar a0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply F.hc_bar_ne; apply bM.repr.injective; ext a; simp [hall a]
  obtain ⟨a0, ha0⟩ := ha0_ex
  choose eR0 heR0 using fun a : ιM => F.hactAlg_surj (bM a)
  let eR : ιM → R := fun a => if a = a0 then 1 else eR0 a
  have hR_gen : ∀ r : R, ∃ s : ιM → F.S, r = ∑ a : ιM, (s a).1 * eR a := by
    intro r
    let coeff0 : K := bM.repr (F.αM.actAlg F.c_bar r) a0 * (bM.repr F.c_bar a0)⁻¹
    let coeff : ιM → K := fun a =>
      if a = a0 then coeff0 else bM.repr (F.αM.actAlg F.c_bar r) a - coeff0 * bM.repr F.c_bar a
    have hexp_M : F.αM.actAlg F.c_bar r = ∑ a : ιM, coeff a • F.αM.actAlg F.c_bar (eR a) := by
      apply bM.repr.injective; ext a
      rw [map_sum, Finsupp.finset_sum_apply]
      have hterm : ∀ b : ιM, (bM.repr (coeff b • F.αM.actAlg F.c_bar (eR b))) a =
          coeff b * (if b = a0 then bM.repr F.c_bar a else if b = a then 1 else 0) := by
        intro b
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        congr 1
        by_cases hb : b = a0
        · simp [eR, hb, RightAct.actAlg_one_right]
        · simp only [eR, hb, ↓reduceIte, heR0]
          rw [Module.Basis.repr_self, Finsupp.single_apply]
      simp_rw [hterm]
      rcases eq_or_ne a a0 with rfl | ha
      · rw [Finset.sum_eq_single a]
        · simp [coeff, coeff0, ha0]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ a) h
      · have hsum2 : (∑ b : ιM, coeff b * (if b = a0 then bM.repr F.c_bar a else if b = a then 1 else 0)) =
            coeff a0 * bM.repr F.c_bar a + coeff a := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single a]
          · simp [ha]
          · intro b hb hba
            have hba0 : b ≠ a0 := Finset.ne_of_mem_erase hb
            simp [hba0, hba]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) h
        rw [hsum2]; simp [coeff, ha]
    choose s0 hs0 using fun a : ιM => F.htoK_surj (coeff a)
    let rem : R := r - ∑ a : ιM, (s0 a).1 * eR a
    have hrem_I : F.αM.actAlg F.c_bar rem = 0 := by
      dsimp only [rem]
      have hsub : F.αM.actAlg F.c_bar (r - ∑ a : ιM, (s0 a).1 * eR a) +
          F.αM.actAlg F.c_bar (∑ a : ιM, (s0 a).1 * eR a) = F.αM.actAlg F.c_bar r := by
        rw [← F.αM.actAlg_add_right, sub_add_cancel]
      have hsum_act : F.αM.actAlg F.c_bar (∑ a : ιM, (s0 a).1 * eR a) =
          ∑ a : ιM, coeff a • F.αM.actAlg F.c_bar (eR a) := by
        have hs_act_sum : ∀ fs : Finset ιM,
            F.αM.actAlg F.c_bar (∑ a ∈ fs, (s0 a).1 * eR a) =
              ∑ a ∈ fs, coeff a • F.αM.actAlg F.c_bar (eR a) := by
          intro fs
          induction fs using Finset.induction_on with
          | empty => simp [RightAct.actAlg_zero_right]
          | @insert a fs ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, F.αM.actAlg_add_right, ih,
              F.hS_act (s0 a) (eR a), hs0 a]
        exact hs_act_sum Finset.univ
      rw [hsum_act, ← hexp_M] at hsub
      exact add_right_cancel (hsub.trans (zero_add _).symm)
    have hrem_S : rem ∈ F.S := F.hI_sub_S rem hrem_I
    refine ⟨fun a => if a = a0 then s0 a0 + ⟨rem, hrem_S⟩ else s0 a, ?_⟩
    have hsplit : (∑ a : ιM, (if a = a0 then s0 a0 + ⟨rem, hrem_S⟩ else s0 a).1 * eR a) =
        (∑ a : ιM, (s0 a).1 * eR a) + rem := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      have heq_rest : (∑ a ∈ Finset.univ.erase a0,
          (if a = a0 then s0 a0 + ⟨rem, hrem_S⟩ else s0 a).1 * eR a) =
          ∑ a ∈ Finset.univ.erase a0, (s0 a).1 * eR a :=
        Finset.sum_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
      rw [heq_rest]
      simp only [↓reduceIte, eR, mul_one]
      change ((s0 a0).1 + rem) + _ = _
      abel
    rw [hsplit]; dsimp only [rem]; abel
  have heRdg_Laug : ∀ (i : Fin d) (a : ιM), eR a * dg i ∈ Laug := fun i a =>
    hLaug_mul (eR a) (hLaug_all (g i)⁻¹)
  choose rGen hrGen using fun (q : Fin d × ιM) => hΞ_surj (eR q.2 * dg q.1) (heRdg_Laug q.1 q.2)
  let qU : (Fin m → M) →ₗ[K] (Fin m → M) ⧸ U := U.mkQ
  let surjMap : (Fin d × ιM → K) → (Fin m → M) ⧸ U :=
    fun fK => ∑ q : Fin d × ιM, fK q • qU (θR (rGen q))
  have hsurjMap : Surjective surjMap := by
    intro q
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective U q
    choose r0 hr0 using fun j : Fin m => F.hactAlg_surj (u j)
    obtain ⟨aD, haD⟩ := hΞ_mem r0
    choose sDA hsDA using fun i : Fin d => hR_gen (aD i)
    let rComb : Fin m → R := fun j => ∑ q : Fin d × ιM, (sDA q.1 q.2).1 * rGen q j
    have hΞ_rComb : Ξ rComb = Ξ r0 := by
      rw [haD]
      dsimp only [Ξ, rComb]
      calc ∑ j : Fin m, (∑ q : Fin d × ιM, (sDA q.1 q.2).1 * rGen q j) * dx j
          = ∑ j : Fin m, ∑ q : Fin d × ιM, (sDA q.1 q.2).1 * (rGen q j * dx j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
        _ = ∑ q : Fin d × ιM, (sDA q.1 q.2).1 * (∑ j : Fin m, rGen q j * dx j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]
        _ = ∑ q : Fin d × ιM, (sDA q.1 q.2).1 * (eR q.2 * dg q.1) := by
            refine Finset.sum_congr rfl fun q _ => congrArg _ (hrGen q)
        _ = ∑ i : Fin d, (∑ a : ιM, (sDA i a).1 * eR a) * dg i := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
        _ = ∑ i : Fin d, aD i * dg i := by
            refine Finset.sum_congr rfl fun i _ => by rw [← hsDA i]
    have hdiff_V : (r0 - rComb) ∈ V := by
      refine ⟨0, ?_⟩
      change ∑ j : Fin m, (r0 j - rComb j) * dx j = 0 * dd
      simp_rw [sub_mul, Finset.sum_sub_distrib, zero_mul]
      exact sub_eq_zero.mpr hΞ_rComb.symm
    have hθ_rComb : θR rComb = ∑ q : Fin d × ιM, F.toK (sDA q.1 q.2) • θR (rGen q) := by
      funext j
      rw [Finset.sum_apply]
      dsimp only [θR, rComb]
      have hsum_act : ∀ fs : Finset (Fin d × ιM),
          F.αM.actAlg F.c_bar (∑ q ∈ fs, (sDA q.1 q.2).1 * rGen q j) =
            ∑ q ∈ fs, F.toK (sDA q.1 q.2) • F.αM.actAlg F.c_bar (rGen q j) := by
        intro fs
        induction fs using Finset.induction_on with
        | empty => simp [RightAct.actAlg_zero_right]
        | @insert q fs hq ih =>
          rw [Finset.sum_insert hq, Finset.sum_insert hq, F.αM.actAlg_add_right, ih, F.hS_act]
      exact hsum_act Finset.univ
    have hdiff_U : u - θR rComb ∈ U := by
      have hmem : u - θR rComb ∈ θR '' V := by
        refine ⟨r0 - rComb, hdiff_V, ?_⟩
        funext j
        change F.αM.actAlg F.c_bar (r0 j - rComb j) = u j - F.αM.actAlg F.c_bar (rComb j)
        rw [← hr0 j]
        have h := F.αM.actAlg_add_right F.c_bar (r0 j - rComb j) (rComb j)
        rw [sub_add_cancel] at h
        exact eq_sub_of_add_eq h.symm
      rw [← SetLike.mem_coe, hU]
      exact hmem
    refine ⟨fun q => F.toK (sDA q.1 q.2), ?_⟩
    have hqeq : qU (θR rComb) = qU u := by
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have := U.neg_mem hdiff_U
      simpa [neg_sub] using this
    calc ∑ q : Fin d × ιM, F.toK (sDA q.1 q.2) • qU (θR (rGen q))
        = qU (∑ q : Fin d × ιM, F.toK (sDA q.1 q.2) • θR (rGen q)) := by simp [map_sum, map_smul]
      _ = qU (θR rComb) := by rw [← hθ_rComb]
      _ = qU u := hqeq
  have hquot_le : Nat.card ((Fin m → M) ⧸ U) ≤ Nat.card M ^ d := by
    have hle := Nat.card_le_card_of_surjective surjMap hsurjMap
    have hdom : Nat.card (Fin d × ιM → K) = Nat.card M ^ d := by
      rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, mul_comm, pow_mul, ← hcard_M_eq]
    exact hdom ▸ hle
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup U.toAddSubgroup
  have hfun : Nat.card (Fin m → M) = Nat.card M ^ m := by rw [Nat.card_fun, Nat.card_fin]
  rw [hfun] at hlag
  calc Nat.card M ^ m = Nat.card ((Fin m → M) ⧸ U) * Nat.card U := hlag
    _ = Nat.card U * Nat.card ((Fin m → M) ⧸ U) := mul_comm _ _
    _ ≤ Nat.card U * Nat.card M ^ d := Nat.mul_le_mul_left _ hquot_le

/-- Proposition 6.1 (`quadmap`) for a fixed generating tuple `x : Fin m → G`, given `CoverK` and `CoverAtilde`. -/
private lemma cover_prop_6_1_for_x (C : CoverData G p) [C.A.Normal] [C.B.Normal] [Finite (G ⧸ C.B)]
    (M : Type u) [AddCommGroup M] [Module (ZMod p) M] [Finite M] (toM : C.A → M)
    (htoM_mul : ∀ a₁ a₂ : C.A, toM (a₁ * a₂) = toM a₁ + toM a₂)
    (htoM_eq_iff : ∀ a₁ a₂ : C.A, toM a₁ = toM a₂ ↔ (a₁ : G)⁻¹ * (a₂ : G) ∈ C.B)
    (K : Type u) [Field K] [Finite K] [Module K M] (F : CoverK C M toM K)
    (Atilde : Type u) [AddCommGroup Atilde] (toAt : C.A → Atilde)
    (htoAt_mul : ∀ a₁ a₂ : C.A, toAt (a₁ * a₂) = toAt a₁ + toAt a₂)
    (htoAt_eq_iff : ∀ a₁ a₂ : C.A, toAt a₁ = toAt a₂ ↔ (a₁ : G)⁻¹ * (a₂ : G) ∈ ⁅C.A, C.A⁆)
    (htoAt_surj : Surjective toAt)
    (At : CoverAtilde C M toM K F Atilde toAt)
    (d : ℕ) (g0 : Fin d → G) (hg0 : C.B ⊔ Subgroup.closure (Set.range g0) = ⊤)
    (m : ℕ) (x : Fin m → G) (hx : C.B ⊔ Subgroup.closure (Set.range x) = ⊤) :
    ∃ (U : Submodule K (Fin m → M))
      (Φ : U → K) (BU : U →ₗ[K] U →ₗ[K] K)
      (α : (Fin m → C.A) → (U →ₗ[K] K)),
      (Nat.card M ^ m ≤ Nat.card U * Nat.card M ^ d) ∧
      (∀ (c : K) (u : U), Φ (c • u) = c ^ 2 * Φ u) ∧
      (∀ u v : U, Φ (u + v) = Φ u + Φ v + BU u v) ∧
      (∀ u v : U, BU u v = BU v u) ∧
      Surjective (α 1) ∧
      (∀ (z : Fin m → C.A) (u : U),
        ∃ a : Fin m → C.A,
          (∀ j : Fin m, toM (a j) = u.1 j) ∧
          (F.eK (Φ u + α z u) : G) =
            commProd (fun j => (z j : G) * (a j : G)) x *
            (commProd (fun j => (z j : G)) x)⁻¹) := by
  classical
  let Gbar := G ⧸ C.B
  let qB : G →* Gbar := QuotientGroup.mk' C.B
  let R := MonoidAlgebra ℤ Gbar
  have htoM_one : toM 1 = 0 := by
    have h := htoM_mul 1 1; rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add (toM 1)).symm)
  have htoM_zero_iff : ∀ a : C.A, toM a = 0 ↔ (a : G) ∈ C.B := fun a => by
    rw [← htoM_one, htoM_eq_iff, Subgroup.coe_one, mul_one, C.B.inv_mem_iff]
  have htoAt_one : toAt 1 = 0 := by
    have h := htoAt_mul 1 1; rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add (toAt 1)).symm)
  have htoAt_zero_iff : ∀ a : C.A, toAt a = 0 ↔ (a : G) ∈ ⁅C.A, C.A⁆ := fun a => by
    rw [← htoAt_one, htoAt_eq_iff, Subgroup.coe_one, mul_one, Subgroup.inv_mem_iff]
  have hbrK_zero_left : ∀ m : M, F.brK 0 m = 0 := fun m => by
    have h := F.hbrK_smul_left 0 0 m; simpa using h
  let c_tilde : Atilde := toAt F.c
  have hc_atToM : At.atToM c_tilde = F.c_bar := (At.hatToM_apply F.c).trans F.hc_bar
  let xbar : Fin m → Gbar := fun j => qB (x j)
  let dx : Fin m → R := fun j => 1 - MonoidAlgebra.single (xbar j)⁻¹ 1
  let dbar : Gbar := qB F.d_el.1
  let dd : R := 1 - MonoidAlgebra.single dbar⁻¹ 1
  let f : (Fin m → R) → C.A :=
    fun r => listProd (fun j => At.commAt (At.αAt.actAlg c_tilde (r j)) (xbar j))
  let Ξ : (Fin m → R) → R := fun r => ∑ j : Fin m, r j * dx j
  let θR : (Fin m → R) → (Fin m → M) := fun r j => F.αM.actAlg F.c_bar (r j)
  let B_M : (Fin m → M) → (Fin m → M) → K := fun u v =>
    (∑ j : Fin m,
      (F.brK (F.αM.actAlg (v j) (dx j)) (F.αM.actAlg (u j) (dx j)) +
       F.brK (u j) (F.αM.actAlg (v j) (dx j)))) +
    (∑ i : Fin m, ∑ j : Fin m,
      if i < j then F.brK (F.αM.actAlg (v i) (dx i)) (F.αM.actAlg (u j) (dx j)) else 0)
  have hB_M_add_left : ∀ u₁ u₂ v, B_M (u₁ + u₂) v = B_M u₁ v + B_M u₂ v := by
    intro u₁ u₂ v
    dsimp only [B_M]
    simp only [Pi.add_apply, RightAct.actAlg_add_left, F.hbrK_add_left, F.hbrK_add_right]
    have h1 : (∑ j : Fin m,
        ((F.brK (F.αM.actAlg (v j) (dx j)) (F.αM.actAlg (u₁ j) (dx j)) +
          F.brK (F.αM.actAlg (v j) (dx j)) (F.αM.actAlg (u₂ j) (dx j))) +
         (F.brK (u₁ j) (F.αM.actAlg (v j) (dx j)) + F.brK (u₂ j) (F.αM.actAlg (v j) (dx j))))) =
        (∑ j : Fin m, (F.brK (F.αM.actAlg (v j) (dx j)) (F.αM.actAlg (u₁ j) (dx j)) +
          F.brK (u₁ j) (F.αM.actAlg (v j) (dx j)))) +
        (∑ j : Fin m, (F.brK (F.αM.actAlg (v j) (dx j)) (F.αM.actAlg (u₂ j) (dx j)) +
          F.brK (u₂ j) (F.αM.actAlg (v j) (dx j)))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i : Fin m, ∑ j : Fin m,
        if i < j then
          F.brK (F.αM.actAlg (v i) (dx i)) (F.αM.actAlg (u₁ j) (dx j)) +
          F.brK (F.αM.actAlg (v i) (dx i)) (F.αM.actAlg (u₂ j) (dx j))
        else 0) =
        (∑ i : Fin m, ∑ j : Fin m,
          if i < j then F.brK (F.αM.actAlg (v i) (dx i)) (F.αM.actAlg (u₁ j) (dx j)) else 0) +
        (∑ i : Fin m, ∑ j : Fin m,
          if i < j then F.brK (F.αM.actAlg (v i) (dx i)) (F.αM.actAlg (u₂ j) (dx j)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [h1, h2]; ring
  have hB_M_add_right : ∀ u v₁ v₂, B_M u (v₁ + v₂) = B_M u v₁ + B_M u v₂ := by
    intro u v₁ v₂
    dsimp only [B_M]
    simp only [Pi.add_apply, RightAct.actAlg_add_left, F.hbrK_add_left, F.hbrK_add_right]
    have h1 : (∑ j : Fin m,
        ((F.brK (F.αM.actAlg (v₁ j) (dx j)) (F.αM.actAlg (u j) (dx j)) +
          F.brK (F.αM.actAlg (v₂ j) (dx j)) (F.αM.actAlg (u j) (dx j))) +
         (F.brK (u j) (F.αM.actAlg (v₁ j) (dx j)) + F.brK (u j) (F.αM.actAlg (v₂ j) (dx j))))) =
        (∑ j : Fin m, (F.brK (F.αM.actAlg (v₁ j) (dx j)) (F.αM.actAlg (u j) (dx j)) +
          F.brK (u j) (F.αM.actAlg (v₁ j) (dx j)))) +
        (∑ j : Fin m, (F.brK (F.αM.actAlg (v₂ j) (dx j)) (F.αM.actAlg (u j) (dx j)) +
          F.brK (u j) (F.αM.actAlg (v₂ j) (dx j)))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i : Fin m, ∑ j : Fin m,
        if i < j then
          F.brK (F.αM.actAlg (v₁ i) (dx i)) (F.αM.actAlg (u j) (dx j)) +
          F.brK (F.αM.actAlg (v₂ i) (dx i)) (F.αM.actAlg (u j) (dx j))
        else 0) =
        (∑ i : Fin m, ∑ j : Fin m,
          if i < j then F.brK (F.αM.actAlg (v₁ i) (dx i)) (F.αM.actAlg (u j) (dx j)) else 0) +
        (∑ i : Fin m, ∑ j : Fin m,
          if i < j then F.brK (F.αM.actAlg (v₂ i) (dx i)) (F.αM.actAlg (u j) (dx j)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [h1, h2]; ring
  have hB_M_smul_left : ∀ (t : K) (u v : Fin m → M), B_M (t • u) v = t * B_M u v := by
    intro t u v
    dsimp only [B_M]
    simp only [Pi.smul_apply, F.hK_alg, F.hbrK_smul_left, F.hbrK_smul_right]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hB_M_smul_right : ∀ (t : K) (u v : Fin m → M), B_M u (t • v) = t * B_M u v := by
    intro t u v
    dsimp only [B_M]
    simp only [Pi.smul_apply, F.hK_alg, F.hbrK_smul_left, F.hbrK_smul_right]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  let B_M_lin : (Fin m → M) →ₗ[K] (Fin m → M) →ₗ[K] K :=
    { toFun := fun u =>
        { toFun := fun v => B_M u v
          map_add' := hB_M_add_right u
          map_smul' := fun t v => hB_M_smul_right t u v }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => hB_M_add_left u₁ u₂ v
      map_smul' := fun t u => LinearMap.ext fun v => hB_M_smul_left t u v }
  -- Lemma 6.5 (i): f (r + s) = f r * f s * eK (B_M (θR r) (θR s))
  have hf_add : ∀ r s : Fin m → R,
      (f (r + s) : G) = (f r : G) * (f s : G) * (F.eK (B_M (θR r) (θR s)) : G) := by
    intro r s
    have hprod_zip : ∀ (n : ℕ) (P Q : Fin n → C.A),
        ((listProd (fun j => P j * Q j) : C.A) : G) =
          ((listProd P : C.A) : G) * ((listProd Q : C.A) : G) *
          (F.eK (∑ i : Fin n, ∑ j : Fin n,
            if i < j then F.brK (toM (Q i)) (toM (P j)) else 0) : G) := by
      intro n
      induction n with
      | zero => intro P Q; simp [listProd, F.heK_zero]
      | succ n ih =>
        intro P Q
        rw [listProd_succ', listProd_succ', listProd_succ']
        simp only [Subgroup.coe_mul]
        rw [ih (fun j => P j.castSucc) (fun j => Q j.castSucc)]
        set P' : C.A := listProd (fun j : Fin n => P j.castSucc)
        set Q' : C.A := listProd (fun j : Fin n => Q j.castSucc)
        set Pl : C.A := P (Fin.last n)
        set Ql : C.A := Q (Fin.last n)
        set Zprev : K := ∑ i : Fin n, ∑ j : Fin n,
          if i < j then F.brK (toM (Q i.castSucc)) (toM (P j.castSucc)) else 0
        have hQP : (Q' : G) * (Pl : G) = (Pl : G) * (Q' : G) * ⁅(Q' : G), (Pl : G)⁆ := by
          have hc := C.hA'G_bot ▸ Subgroup.commutator_mem_commutator
            (Subgroup.commutator_mem_commutator Q'.2 Pl.2) (Subgroup.mem_top ((Pl : G) * (Q' : G)))
          have hcomm := commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc)
          rw [← hcomm, commutatorElement_def]; group
        have hZcomm : ∀ w : G, (F.eK Zprev : G) * w = w * (F.eK Zprev : G) := fun w =>
          commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (C.hA'G_bot ▸ Subgroup.commutator_mem_commutator
              (F.eK Zprev).2 (Subgroup.mem_top w)))
        have hcomm_Q'Pl : (F.eK (∑ i : Fin n, F.brK (toM (Q i.castSucc)) (toM Pl)) : G) =
            ⁅(Q' : G), (Pl : G)⁆ := by
          have htoM_Q' : toM Q' = ∑ i : Fin n, toM (Q i.castSucc) := by
            dsimp [Q']
            clear * - htoM_mul htoM_one
            induction n with
            | zero => simp [listProd, htoM_one]
            | succ k ihk =>
              rw [listProd_succ', htoM_mul, ihk (fun j => Q j.castSucc), Fin.sum_univ_castSucc]
          have hsum_br : ∀ (fs : Finset (Fin n)) (u : Fin n → M) (v : M),
              (∑ i ∈ fs, F.brK (u i) v) = F.brK (∑ i ∈ fs, u i) v := by
            intro fs u v
            induction fs using Finset.induction_on with
            | empty => simp [hbrK_zero_left]
            | @insert i fs hi ihfs =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, F.hbrK_add_left, ihfs]
          rw [hsum_br Finset.univ (fun i => toM (Q i.castSucc)) (toM Pl), ← htoM_Q', F.hbrK_apply]
        have hsum_split :
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              if i < j then F.brK (toM (Q i)) (toM (P j)) else 0) =
            Zprev + ∑ i : Fin n, F.brK (toM (Q i.castSucc)) (toM Pl) := by
          rw [Fin.sum_univ_castSucc]
          have hlast_i : (∑ j : Fin (n + 1),
              if Fin.last n < j then F.brK (toM (Q (Fin.last n))) (toM (P j)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            have hnot : ¬(Fin.last n < j) := not_lt.mpr (Fin.le_last j)
            simp [hnot]
          rw [hlast_i, add_zero]
          have hinner : ∀ i : Fin n,
              (∑ j : Fin (n + 1), if i.castSucc < j then F.brK (toM (Q i.castSucc)) (toM (P j)) else 0) =
              (∑ j : Fin n, if i < j then F.brK (toM (Q i.castSucc)) (toM (P j.castSucc)) else 0) +
              F.brK (toM (Q i.castSucc)) (toM Pl) := fun i => by
            rw [Fin.sum_univ_castSucc]
            have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
            simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
            rfl
          simp_rw [hinner, Finset.sum_add_distrib]
          rfl
        rw [hsum_split, F.heK_add_coe, hcomm_Q'Pl]
        have hc2 : ∀ w : G, ⁅(Q' : G), (Pl : G)⁆ * w = w * ⁅(Q' : G), (Pl : G)⁆ := fun w =>
          commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (C.hA'G_bot ▸ Subgroup.commutator_mem_commutator
              (Subgroup.commutator_mem_commutator Q'.2 Pl.2) (Subgroup.mem_top w)))
        calc (P' : G) * (Q' : G) * (F.eK Zprev : G) * ((Pl : G) * (Ql : G))
            = (P' : G) * ((Q' : G) * (Pl : G)) * (Ql : G) * (F.eK Zprev : G) := by
              rw [mul_assoc ((P' : G) * (Q' : G)), hZcomm ((Pl : G) * (Ql : G))]; group
          _ = (P' : G) * ((Pl : G) * (Q' : G) * ⁅(Q' : G), (Pl : G)⁆) * (Ql : G) * (F.eK Zprev : G) := by
              rw [hQP]
          _ = ((P' : G) * (Pl : G) * (Q' : G)) * (⁅(Q' : G), (Pl : G)⁆ * (Ql : G)) * (F.eK Zprev : G) := by
              group
          _ = ((P' : G) * (Pl : G) * (Q' : G)) * ((Ql : G) * ⁅(Q' : G), (Pl : G)⁆) * (F.eK Zprev : G) := by
              rw [hc2 (Ql : G)]
          _ = ((P' : G) * (Pl : G)) * ((Q' : G) * (Ql : G)) * (⁅(Q' : G), (Pl : G)⁆ * (F.eK Zprev : G)) := by
              group
          _ = ((P' : G) * (Pl : G)) * ((Q' : G) * (Ql : G)) * ((F.eK Zprev : G) * ⁅(Q' : G), (Pl : G)⁆) := by
              rw [hc2 (F.eK Zprev : G)]
    let P : Fin m → C.A := fun j => At.commAt (At.αAt.actAlg c_tilde (r j)) (xbar j)
    let Q : Fin m → C.A := fun j => At.commAt (At.αAt.actAlg c_tilde (s j)) (xbar j)
    let E : Fin m → K := fun j =>
      F.brK (F.αM.actAlg (θR s j) (dx j)) (F.αM.actAlg (θR r j) (dx j)) +
      F.brK (θR r j) (F.αM.actAlg (θR s j) (dx j))
    have hpt : ∀ j : Fin m,
        (At.commAt (At.αAt.actAlg c_tilde ((r + s) j)) (xbar j) : G) =
        ((P j * Q j : C.A) : G) * (F.eK (E j) : G) := by
      intro j
      change (At.commAt (At.αAt.actAlg c_tilde (r j + s j)) (xbar j) : G) = _
      rw [RightAct.actAlg_add_right, At.hcommAt_add]
      congr 1
      dsimp only [E, θR]
      rw [At.hcommAt_toM, At.hcommAt_toM, At.hatToM_alg, At.hatToM_alg, hc_atToM]
    have hpull_E : ∀ (n : ℕ) (X : Fin n → C.A) (Z : Fin n → K),
        listProd (fun j => (X j : G) * (F.eK (Z j) : G)) =
        listProd (fun j => (X j : G)) * (F.eK (∑ j : Fin n, Z j) : G) := by
      intro n
      induction n with
      | zero => intro X Z; simp [listProd, F.heK_zero]
      | succ n ih =>
        intro X Z
        rw [listProd_succ', listProd_succ', ih (fun j => X j.castSucc) (fun j => Z j.castSucc),
          Fin.sum_univ_castSucc, F.heK_add, Subgroup.coe_mul]
        set Zs : K := ∑ j : Fin n, Z j.castSucc
        have hc : (F.eK Zs : G) * (X (Fin.last n) : G) = (X (Fin.last n) : G) * (F.eK Zs : G) :=
          commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (C.hA'G_bot ▸ Subgroup.commutator_mem_commutator
              (F.eK Zs).2 (Subgroup.mem_top _)))
        calc (listProd (fun j : Fin n => (X j.castSucc : G)) * (F.eK Zs : G)) *
              ((X (Fin.last n) : G) * (F.eK (Z (Fin.last n)) : G))
            = listProd (fun j : Fin n => (X j.castSucc : G)) *
              ((F.eK Zs : G) * (X (Fin.last n) : G)) * (F.eK (Z (Fin.last n)) : G) := by group
          _ = listProd (fun j : Fin n => (X j.castSucc : G)) *
              ((X (Fin.last n) : G) * (F.eK Zs : G)) * (F.eK (Z (Fin.last n)) : G) := by rw [hc]
          _ = (listProd (fun j : Fin n => (X j.castSucc : G)) * (X (Fin.last n) : G)) *
              ((F.eK Zs : G) * (F.eK (Z (Fin.last n)) : G)) := by group
    have hf_coe : ∀ r' : Fin m → R,
        (f r' : G) = listProd (fun j => (At.commAt (At.αAt.actAlg c_tilde (r' j)) (xbar j) : G)) :=
      fun r' => coe_listProd_subgroup C.A _
    rw [hf_coe (r + s)]
    simp_rw [hpt]
    rw [hpull_E m (fun j => P j * Q j) E, ← coe_listProd_subgroup C.A (fun j => P j * Q j), hprod_zip m P Q,
      mul_assoc (((listProd P : C.A) : G) * ((listProd Q : C.A) : G)),
      ← F.heK_add_coe]
    congr 2
    have hsum1 : (∑ i : Fin m, ∑ j : Fin m, if i < j then F.brK (toM (Q i)) (toM (P j)) else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if i < j then F.brK (F.αM.actAlg (θR s i) (dx i)) (F.αM.actAlg (θR r j) (dx j)) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · dsimp only [P, Q, θR]
        rw [At.hcommAt_toM, At.hcommAt_toM, At.hatToM_alg, At.hatToM_alg, hc_atToM]
      · rfl
    rw [hsum1, add_comm]
  have hf_toAt : ∀ r : Fin m → R, toAt (f r) = At.αAt.actAlg c_tilde (Ξ r) := by
    intro r
    have hprod_toAt : ∀ (n : ℕ) (u : Fin n → C.A), toAt (listProd u) = ∑ j : Fin n, toAt (u j) := by
      intro n
      induction n with
      | zero => intro u; simp [listProd, htoAt_one]
      | succ n ih =>
        intro u
        rw [listProd_succ', htoAt_mul, ih (fun j => u j.castSucc), Fin.sum_univ_castSucc]
    rw [hprod_toAt m]
    dsimp only [Ξ]
    have hsum_alg : ∀ (s : Finset (Fin m)) (g' : Fin m → R),
        At.αAt.actAlg c_tilde (∑ j ∈ s, g' j) = ∑ j ∈ s, At.αAt.actAlg c_tilde (g' j) := by
      intro s g'
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, RightAct.actAlg_zero_right]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, RightAct.actAlg_add_right, ih]
    rw [hsum_alg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [At.hcommAt_toAt, ← RightAct.actAlg_mul_right]
  let V : Set (Fin m → R) := {r | ∃ s : F.S, Ξ r = s.1 * dd}
  have hV_zero : (0 : Fin m → R) ∈ V := ⟨0, by simp [Ξ]⟩
  have hV_add : ∀ {r₁ r₂}, r₁ ∈ V → r₂ ∈ V → r₁ + r₂ ∈ V := by
    rintro r₁ r₂ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    refine ⟨s₁ + s₂, ?_⟩
    dsimp only [Ξ] at h₁ h₂ ⊢
    change ∑ j : Fin m, (r₁ j + r₂ j) * dx j = (s₁.1 + s₂.1) * dd
    simp_rw [add_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) h₁ h₂
  have hV_smul : ∀ (μ : F.S) {r}, r ∈ V → (fun j => μ.1 * r j) ∈ V := by
    rintro μ r ⟨s, hs⟩
    refine ⟨μ * s, ?_⟩
    dsimp only [Ξ] at hs ⊢
    change ∑ j : Fin m, (μ.1 * r j) * dx j = (μ.1 * s.1) * dd
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hs]
  have hf_mem_A' : ∀ {r : Fin m → R}, r ∈ V → (f r : G) ∈ ⁅C.A, C.A⁆ := by
    rintro r ⟨s, hs⟩
    rw [← htoAt_zero_iff (f r), hf_toAt, hs, RightAct.actAlg_mul_right]
    obtain ⟨u, hu⟩ := htoAt_surj (At.αAt.actAlg c_tilde s.1)
    rw [← hu, ← At.hcommAt_toAt (toAt u) dbar, htoAt_zero_iff, At.hcommAt_apply u F.d_el.1]
    exact Subgroup.commutator_mem_commutator u.2 F.d_el.2
  choose s_of hs_of using fun (v : V) => v.2
  have hs_uniq : ∀ (v : V) (s : F.S), Ξ v.1 = s.1 * dd → F.toK s = F.toK (s_of v) := by
    intro v s hs
    have h0 : (s - s_of v).1 * dd = 0 := by
      change (s.1 - (s_of v).1) * dd = 0
      rw [sub_mul, ← hs, ← hs_of v, sub_self]
    have hk0 : F.toK (s - s_of v) = 0 := At.hlem_6_6 (s - s_of v) h0
    rw [map_sub] at hk0
    exact sub_eq_zero.mp hk0
  let α_V : V → K := fun v => F.toK (s_of v) * F.brK F.c_bar (toM F.d_el)
  let f_V : V → K := fun v => F.eK.symm ⟨(f v.1 : G), hf_mem_A' v.2⟩
  let Φ_V : V → K := fun v => f_V v - α_V v
  have hα_V_add : ∀ v₁ v₂ : V, α_V ⟨v₁.1 + v₂.1, hV_add v₁.2 v₂.2⟩ = α_V v₁ + α_V v₂ := by
    intro v₁ v₂
    dsimp only [α_V]
    have hs : Ξ (v₁.1 + v₂.1) = (s_of v₁ + s_of v₂).1 * dd := by
      have h1 := hs_of v₁
      have h2 := hs_of v₂
      dsimp only [Ξ] at h1 h2 ⊢
      change ∑ j : Fin m, (v₁.1 j + v₂.1 j) * dx j = ((s_of v₁).1 + (s_of v₂).1) * dd
      simp_rw [add_mul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) h1 h2
    have htk := hs_uniq ⟨v₁.1 + v₂.1, hV_add v₁.2 v₂.2⟩ (s_of v₁ + s_of v₂) hs
    rw [← htk, map_add, add_mul]
  have hα_V_smul : ∀ (μ : F.S) (v : V),
      α_V ⟨fun j => μ.1 * v.1 j, hV_smul μ v.2⟩ = F.toK μ * α_V v := by
    intro μ v
    dsimp only [α_V]
    have hs : Ξ (fun j => μ.1 * v.1 j) = (μ * s_of v).1 * dd := by
      have hv := hs_of v
      dsimp only [Ξ] at hv ⊢
      change ∑ j : Fin m, (μ.1 * v.1 j) * dx j = (μ.1 * (s_of v).1) * dd
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hv]
    have htk := hs_uniq ⟨fun j => μ.1 * v.1 j, hV_smul μ v.2⟩ (μ * s_of v) hs
    rw [← htk, map_mul, mul_assoc]
  have hf_V_add : ∀ v₁ v₂ : V,
      f_V ⟨v₁.1 + v₂.1, hV_add v₁.2 v₂.2⟩ = f_V v₁ + f_V v₂ + B_M (θR v₁.1) (θR v₂.1) := by
    intro v₁ v₂
    apply F.eK.injective
    rw [F.eK.apply_symm_apply, F.heK_add, F.heK_add, F.eK.apply_symm_apply, F.eK.apply_symm_apply]
    apply Subtype.ext
    exact hf_add v₁.1 v₂.1
  have hΦ_V_add : ∀ v₁ v₂ : V,
      Φ_V ⟨v₁.1 + v₂.1, hV_add v₁.2 v₂.2⟩ = Φ_V v₁ + Φ_V v₂ + B_M (θR v₁.1) (θR v₂.1) := by
    intro v₁ v₂; dsimp only [Φ_V]; rw [hf_V_add, hα_V_add]; ring
  have hB_M_symm_V : ∀ v₁ v₂ : V, B_M (θR v₁.1) (θR v₂.1) = B_M (θR v₂.1) (θR v₁.1) := by
    intro v₁ v₂
    have h1 := hf_V_add v₁ v₂
    have h2 := hf_V_add v₂ v₁
    have hcomm : (⟨v₁.1 + v₂.1, hV_add v₁.2 v₂.2⟩ : V) = ⟨v₂.1 + v₁.1, hV_add v₂.2 v₁.2⟩ :=
      Subtype.ext (add_comm v₁.1 v₂.1)
    rw [hcomm] at h1
    linear_combination h2 - h1
  -- Lemma 6.7 (`quad`): Φ_V (μ • v) = (toK μ)^2 * Φ_V v
  have hΦ_V_smul : ∀ (μ : F.S) (v : V),
      Φ_V ⟨fun j => μ.1 * v.1 j, hV_smul μ v.2⟩ = F.toK μ ^ 2 * Φ_V v := by
    intro μ v
    choose Lj hLj_alg hLj_prod using fun j : Fin m => At.hcomm_word (v.1 j) (xbar j)
    obtain ⟨Ld, hLd_alg, hLd_prod⟩ := At.hcomm_word (s_of v).1 dbar
    let Ld_inv : List (Gbar × Bool) := Ld.reverse.map fun q => (q.1, !q.2)
    let Ltot : List (Gbar × Bool) := (List.ofFn Lj).flatten ++ Ld_inv
    have hLd_inv_alg : evalAlg Ld_inv = -(evalAlg Ld) := by
      clear * -
      induction Ld with
      | nil => simp [Ld_inv, evalAlg]
      | cons q rest ih =>
        dsimp only [Ld_inv] at ih ⊢
        rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          evalAlg_append, ih, evalAlg_cons, evalAlg_nil, add_zero, evalAlg_cons]
        cases q.2 <;> simp [neg_add] <;> abel
    have hLd_inv_prod : ∀ a : C.A, evalProd C.hBA_bot a Ld_inv = (evalProd C.hBA_bot a Ld)⁻¹ := by
      intro a
      clear * -
      induction Ld with
      | nil => simp [Ld_inv, evalProd]
      | cons q rest ih =>
        dsimp only [Ld_inv] at ih ⊢
        rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          evalProd_append, ih, evalProd_cons, evalProd_nil, mul_one, evalProd_cons, mul_inv_rev]
        congr 1; cases q.2 <;> simp
    have hflat_alg : ∀ (n : ℕ) (Ls : Fin n → List (Gbar × Bool)),
        evalAlg (List.ofFn Ls).flatten = ∑ j : Fin n, evalAlg (Ls j) := by
      intro n
      induction n with
      | zero => intro Ls; simp [evalAlg]
      | succ n ih =>
        intro Ls
        rw [List.ofFn_succ, List.flatten_cons, evalAlg_append, ih, Fin.sum_univ_succ]
    have hflat_prod : ∀ (n : ℕ) (Ls : Fin n → List (Gbar × Bool)) (a : C.A),
        evalProd C.hBA_bot a (List.ofFn Ls).flatten = listProd (fun j => evalProd C.hBA_bot a (Ls j)) := by
      intro n
      induction n with
      | zero => intro Ls a; simp [evalProd, listProd]
      | succ n ih =>
        intro Ls a
        rw [List.ofFn_succ, List.flatten_cons, evalProd_append, ih, listProd_succ]
    have hLtot_0 : evalAlg Ltot = 0 := by
      dsimp only [Ltot]
      rw [evalAlg_append, hflat_alg, hLd_inv_alg, hLd_alg]
      simp_rw [hLj_alg]
      change Ξ v.1 + -((s_of v).1 * dd) = 0
      rw [hs_of v, add_neg_cancel]
    obtain ⟨a, ha⟩ := htoAt_surj (At.αAt.actAlg c_tilde μ.1)
    have haM : toM a = F.toK μ • F.c_bar := by
      rw [← At.hatToM_apply, ha, At.hatToM_alg, hc_atToM]
      simpa [mul_one, RightAct.actAlg_one_right] using F.hS_act μ 1
    obtain ⟨hLc, hLa, heq⟩ := At.hcor_6_4 Ltot hLtot_0 a μ haM
    have heval_c : F.eK.symm ⟨(evalProd C.hBA_bot F.c Ltot : G), hLc⟩ = Φ_V v := by
      apply F.eK.injective
      rw [F.eK.apply_symm_apply]
      dsimp only [Φ_V, f_V, α_V]
      rw [F.heK_sub, F.eK.apply_symm_apply]
      apply Subtype.ext
      dsimp only [Ltot]
      rw [evalProd_append, hflat_prod, hLd_inv_prod, Subgroup.coe_mul, Subgroup.coe_inv]
      change ((listProd (fun j => evalProd C.hBA_bot F.c (Lj j)) : C.A) : G) *
        (evalProd C.hBA_bot F.c Ld : G)⁻¹ =
        (f v.1 : G) * (F.eK (F.toK (s_of v) * F.brK F.c_bar (toM F.d_el)) : G)⁻¹
      congr 1
      · dsimp only [f]; congr 2; funext j; exact hLj_prod j F.c
      · congr 1
        rw [hLd_prod F.c]
        obtain ⟨u, hu⟩ := htoAt_surj (At.αAt.actAlg c_tilde (s_of v).1)
        have huM : toM u = F.toK (s_of v) • F.c_bar := by
          rw [← At.hatToM_apply, hu, At.hatToM_alg, hc_atToM]
          simpa [mul_one, RightAct.actAlg_one_right] using F.hS_act (s_of v) 1
        rw [← hu, At.hcommAt_apply u F.d_el.1, ← F.hbrK_smul_left, ← huM, F.hbrK_apply]
    have heval_a : F.eK.symm ⟨(evalProd C.hBA_bot a Ltot : G), hLa⟩ =
        Φ_V ⟨fun j => μ.1 * v.1 j, hV_smul μ v.2⟩ := by
      apply F.eK.injective
      rw [F.eK.apply_symm_apply]
      dsimp only [Φ_V, f_V]
      rw [F.heK_sub, F.eK.apply_symm_apply, hα_V_smul]
      apply Subtype.ext
      dsimp only [Ltot]
      rw [evalProd_append, hflat_prod, hLd_inv_prod, Subgroup.coe_mul, Subgroup.coe_inv]
      change ((listProd (fun j => evalProd C.hBA_bot a (Lj j)) : C.A) : G) *
        (evalProd C.hBA_bot a Ld : G)⁻¹ =
        (f (fun j => μ.1 * v.1 j) : G) * (F.eK (F.toK μ * α_V v) : G)⁻¹
      congr 1
      · dsimp only [f]; congr 2; funext j
        rw [hLj_prod j a, ha, ← RightAct.actAlg_mul_right]
      · congr 1
        rw [hLd_prod a, ha, ← RightAct.actAlg_mul_right]
        obtain ⟨u, hu⟩ := htoAt_surj (At.αAt.actAlg c_tilde (μ.1 * (s_of v).1))
        have huM : toM u = (F.toK μ * F.toK (s_of v)) • F.c_bar := by
          rw [← At.hatToM_apply, hu, At.hatToM_alg, hc_atToM, ← map_mul]
          simpa [mul_one, RightAct.actAlg_one_right] using F.hS_act (μ * s_of v) 1
        dsimp only [α_V]
        rw [← hu, At.hcommAt_apply u F.d_el.1, ← mul_assoc, ← F.hbrK_smul_left, ← huM, F.hbrK_apply]
    rw [heval_a, heval_c] at heq
    exact heq
  -- Lemma 6.7b (`factoring`): if v ∈ V and θR v.1 = 0, then Φ_V v = 0 and α_V v = 0!
  have hfactor : ∀ v : V, θR v.1 = 0 → Φ_V v = 0 ∧ α_V v = 0 := by
    have hf_in_BG : ∀ v : V, θR v.1 = 0 → (f v.1 : G) ∈ ⁅C.B, (⊤ : Subgroup G)⁆ := by
      intro v hv0
      change ((listProd (fun j => At.commAt (At.αAt.actAlg c_tilde (v.1 j)) (xbar j)) : C.A) : G) ∈ _
      rw [coe_listProd_subgroup C.A]
      have hmem : ∀ j : Fin m,
          (At.commAt (At.αAt.actAlg c_tilde (v.1 j)) (xbar j) : G) ∈ ⁅C.B, (⊤ : Subgroup G)⁆ := by
        intro j
        obtain ⟨u, hu⟩ := htoAt_surj (At.αAt.actAlg c_tilde (v.1 j))
        have huB : (u : G) ∈ C.B := by
          rw [← htoM_zero_iff, ← At.hatToM_apply, hu, At.hatToM_alg, hc_atToM]
          exact congrFun hv0 j
        rw [← hu, At.hcommAt_apply u (x j)]
        exact Subgroup.commutator_mem_commutator huB (Subgroup.mem_top (x j))
      have hprod_mem : ∀ (k : ℕ) (u : Fin k → G), (∀ j, u j ∈ ⁅C.B, (⊤ : Subgroup G)⁆) →
          listProd u ∈ ⁅C.B, (⊤ : Subgroup G)⁆ := by
        intro k; induction k with
        | zero => intro _ _; exact Subgroup.one_mem _
        | succ k ih =>
          intro u hu; rw [listProd_succ']
          exact Subgroup.mul_mem _ (ih (fun j => u j.castSucc) (fun j => hu j.castSucc)) (hu (Fin.last k))
      exact hprod_mem m _ hmem
    by_cases hp2 : (2 : ZMod p) = 0
    · intro v0 hv0
      by_contra hne
      have hne_or : Φ_V v0 ≠ 0 ∨ α_V v0 ≠ 0 := by tauto
      let Q1 : K → K := fun t => t ^ 2 * Φ_V v0
      let L1 : K →ₗ[K] K := (LinearMap.id).smulRight (α_V v0)
      have hf1_ne : ∃ t : K, Q1 t + L1 t ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 : Q1 1 + L1 1 = 0 := hall 1
        dsimp [Q1, L1] at h1
        rw [one_pow, one_mul, one_mul] at h1
        have ht_ex : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
          by_contra hno; push Not at hno
          have hle2 : Nat.card K ≤ 2 := by
            let g0' : K → Bool := fun t => decide (t = 0)
            have hinj : Injective g0' := by
              intro a b hab
              by_cases ha : a = 0 <;> by_cases hb : b = 0
              · rw [ha, hb]
              · simp [g0', ha, hb] at hab
              · simp [g0', ha, hb] at hab
              · rw [hno a ha, hno b hb]
            exact (Nat.card_le_card_of_injective g0' hinj).trans (by simp)
          have := F.hK_gt2; omega
        obtain ⟨t, ht0, ht1⟩ := ht_ex
        have ht := hall t
        dsimp [Q1, L1] at ht
        have hsub : (t ^ 2 - t) * Φ_V v0 = 0 := by linear_combination ht - t * h1
        have htt : t ^ 2 - t ≠ 0 := fun h => by
          have : t * (t - 1) = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h' | h'
          · exact ht0 h'
          · exact ht1 (sub_eq_zero.mp h')
        have hΦ0 : Φ_V v0 = 0 := (mul_eq_zero.mp hsub).resolve_left htt
        have hα0 : α_V v0 = 0 := by rw [hΦ0, zero_add] at h1; exact h1
        rcases hne_or with h | h
        · exact h hΦ0
        · exact h hα0
      obtain ⟨P, _, hP_surj, hP_idx, _⟩ := quad_linear_char2
        (fun t => (F.hcharK t).1 hp2) Q1 0 L1
        (fun c u => by dsimp [Q1]; ring)
        (fun u v => by
          dsimp [Q1]; simp only [LinearMap.zero_apply, add_zero]
          have h2uv : u * v + u * v = 0 := (F.hcharK (u * v)).1 hp2
          calc (u + v) ^ 2 * Φ_V v0
              = (u ^ 2 + (u * v + u * v) + v ^ 2) * Φ_V v0 := by ring
            _ = u ^ 2 * Φ_V v0 + v ^ 2 * Φ_V v0 := by rw [h2uv]; ring)
        (fun _ _ => rfl) hf1_ne
      have hP_in_BG : ∀ y ∈ P, (F.eK y : G) ∈ ⁅C.B, (⊤ : Subgroup G)⁆ := by
        intro y hy
        obtain ⟨t, rfl⟩ := hP_surj y hy
        obtain ⟨μ, hμ⟩ := F.htoK_surj t
        let v_t : V := ⟨fun j => μ.1 * v0.1 j, hV_smul μ v0.2⟩
        have hv_t0 : θR v_t.1 = 0 := by
          funext j; dsimp only [θR, v_t]
          have hj : F.αM.actAlg F.c_bar (v0.1 j) = 0 := congrFun hv0 j
          rw [F.hS_act μ (v0.1 j), hj, smul_zero]; rfl
        have hval : Q1 t + L1 t = f_V v_t := by
          dsimp only [Q1, L1, Φ_V]
          simp only [LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul]
          rw [← hμ, ← hΦ_V_smul μ v0, ← hα_V_smul μ v0]
          dsimp only [Φ_V]; ring
        rw [hval]
        dsimp only [f_V]
        rw [F.eK.apply_symm_apply]
        exact hf_in_BG v_t hv_t0
      let BGsub : Subgroup (⁅C.A, C.A⁆ : Subgroup G) := (⁅C.B, (⊤ : Subgroup G)⁆).subgroupOf ⁅C.A, C.A⁆
      have hA'_fin : Finite (⁅C.A, C.A⁆ : Subgroup G) := Finite.of_equiv K F.eK
      have hcard_le : Nat.card P ≤ Nat.card BGsub := by
        let φ : P → BGsub := fun y => ⟨F.eK y.1, hP_in_BG y.1 y.2⟩
        have hinj : Injective φ := fun a b hab =>
          Subtype.ext (F.eK.injective (congrArg Subtype.val hab))
        exact Nat.card_le_card_of_injective φ hinj
      have hlag2 := Subgroup.card_eq_card_quotient_mul_card_subgroup BGsub
      have hA'eq : Nat.card (⁅C.A, C.A⁆ : Subgroup G) = Nat.card K := (Nat.card_congr F.eK).symm
      rw [hA'eq] at hlag2
      have hq_le : Nat.card ((⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub) ≤ 2 := by
        have hmul : Nat.card ((⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub) * Nat.card P ≤ 2 * Nat.card P := by
          calc Nat.card ((⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub) * Nat.card P
              ≤ Nat.card ((⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub) * Nat.card BGsub :=
                Nat.mul_le_mul_left _ hcard_le
            _ = Nat.card K := hlag2.symm
            _ ≤ 2 * Nat.card P := hP_idx
        exact Nat.le_of_mul_le_mul_right hmul Nat.card_pos
      have hgt : 2 < Nat.card ((⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub) := C.hA'_gt2
      omega
    · intro v0 hv0
      have h2K : (2 : K) ≠ 0 := (F.hcharK 1).2 hp2
      have hΦ0 : Φ_V v0 = 0 := by
        let twoS : F.S := (2 : F.S)
        have htwo_eq : (⟨fun j => twoS.1 * v0.1 j, hV_smul twoS v0.2⟩ : V) =
            ⟨v0.1 + v0.1, hV_add v0.2 v0.2⟩ := by
          apply Subtype.ext; funext j
          change (2 : R) * v0.1 j = v0.1 j + v0.1 j
          rw [two_mul]
        have h1 := hΦ_V_smul twoS v0
        rw [htwo_eq, hΦ_V_add v0 v0, hv0] at h1
        have hB0 : B_M 0 0 = 0 := congrArg (fun l => l 0) B_M_lin.map_zero
        rw [hB0, add_zero] at h1
        have htoK2 : F.toK twoS = 2 := map_ofNat F.toK 2
        rw [htoK2] at h1
        have h2Φ : (2 : K) * Φ_V v0 = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp h2Φ).resolve_left h2K
      refine ⟨hΦ0, ?_⟩
      by_contra hα_ne
      have hall_in : ∀ z : (⁅C.A, C.A⁆ : Subgroup G), (z : G) ∈ ⁅C.B, (⊤ : Subgroup G)⁆ := by
        intro z
        let t : K := F.eK.symm z * (α_V v0)⁻¹
        obtain ⟨μ, hμ⟩ := F.htoK_surj t
        let v_t : V := ⟨fun j => μ.1 * v0.1 j, hV_smul μ v0.2⟩
        have hv_t0 : θR v_t.1 = 0 := by
          funext j; dsimp only [θR, v_t]
          have hj : F.αM.actAlg F.c_bar (v0.1 j) = 0 := congrFun hv0 j
          rw [F.hS_act μ (v0.1 j), hj, smul_zero]; rfl
        have hf_eq : f_V v_t = F.eK.symm z := by
          have h1 : Φ_V v_t = 0 := by rw [hΦ_V_smul μ v0, hΦ0, mul_zero]
          have h2 : α_V v_t = F.eK.symm z := by
            rw [hα_V_smul μ v0, hμ]
            dsimp [t]; rw [mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
          dsimp only [Φ_V] at h1
          exact (sub_eq_zero.mp h1).trans h2
        have hzeq : (z : G) = (f v_t.1 : G) := by
          have := congrArg F.eK hf_eq
          rw [F.eK.apply_symm_apply, F.eK.apply_symm_apply] at this
          exact (congrArg Subtype.val this).symm
        rw [hzeq]; exact hf_in_BG v_t hv_t0
      let BGsub : Subgroup (⁅C.A, C.A⁆ : Subgroup G) := (⁅C.B, (⊤ : Subgroup G)⁆).subgroupOf ⁅C.A, C.A⁆
      have htop : BGsub = ⊤ := eq_top_iff.mpr fun z _ => hall_in z
      haveI : Subsingleton ((⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub) := by
        rw [htop]
        exact ⟨fun a b => by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
          rw [QuotientGroup.eq]; trivial⟩
      have hle1 : Nat.card ((⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub) ≤ 1 := by
        have := Nat.card_le_card_of_injective
          (fun _ : (⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub => ()) (fun a b _ => Subsingleton.elim a b)
        simpa using this
      have hgt : 2 < Nat.card ((⁅C.A, C.A⁆ : Subgroup G) ⧸ BGsub) := C.hA'_gt2
      omega
  let U : Submodule K (Fin m → M) :=
    { carrier := θR '' V
      zero_mem' := ⟨0, hV_zero, by funext j; exact RightAct.actAlg_zero_right F.αM F.c_bar⟩
      add_mem' := by
        rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ + r₂, hV_add hr₁ hr₂, by funext j; exact RightAct.actAlg_add_right F.αM F.c_bar _ _⟩
      smul_mem' := by
        rintro t _ ⟨r, hr, rfl⟩
        obtain ⟨μ, rfl⟩ := F.htoK_surj t
        exact ⟨fun j => μ.1 * r j, hV_smul μ hr, by funext j; exact F.hS_act μ (r j)⟩ }
  obtain ⟨hΞ_all, hU_card_fn⟩ := cover_lemma_6_8 C M toM K F d g0 hg0 m x hx
  have hU_card : Nat.card M ^ m ≤ Nat.card U * Nat.card M ^ d := hU_card_fn U rfl
  choose liftU hliftU_V hliftU_θ using fun u : U => u.2
  have hΦ_indep : ∀ (v₁ v₂ : V), θR v₁.1 = θR v₂.1 → Φ_V v₁ = Φ_V v₂ ∧ α_V v₁ = α_V v₂ := by
    intro v₁ v₂ heq
    let neg_v2 : V := ⟨-v₂.1, by
      have h := hV_smul (-1 : F.S) v₂.2
      convert h using 1; funext j; change -v₂.1 j = (-1 : R) * v₂.1 j; rw [neg_one_mul]⟩
    let diff : V := ⟨v₁.1 + neg_v2.1, hV_add v₁.2 neg_v2.2⟩
    have hdiff0 : θR diff.1 = 0 := by
      funext j
      change F.αM.actAlg F.c_bar (v₁.1 j + -v₂.1 j) = 0
      rw [F.αM.actAlg_add_right]
      have hneg : F.αM.actAlg F.c_bar (-v₂.1 j) = -(F.αM.actAlg F.c_bar (v₂.1 j)) := by
        have h := F.αM.actAlg_add_right F.c_bar (v₂.1 j) (-v₂.1 j)
        rw [add_neg_cancel, F.αM.actAlg_zero_right] at h
        exact eq_neg_of_add_eq_zero_right h.symm
      have hj : F.αM.actAlg F.c_bar (v₁.1 j) = F.αM.actAlg F.c_bar (v₂.1 j) := congrFun heq j
      rw [hneg, hj, add_neg_cancel]
    obtain ⟨hΦd, hαd⟩ := hfactor diff hdiff0
    have hneg_Φ : Φ_V neg_v2 = Φ_V v₂ := by
      have h1 := hΦ_V_smul (-1 : F.S) v₂
      have heq_neg : (⟨fun j => (-1 : F.S).1 * v₂.1 j, hV_smul (-1 : F.S) v₂.2⟩ : V) = neg_v2 := by
        apply Subtype.ext; funext j; change (-1 : R) * v₂.1 j = -v₂.1 j; rw [neg_one_mul]
      rw [heq_neg, map_neg, map_one, neg_one_sq, one_mul] at h1
      exact h1
    have hneg_α : α_V neg_v2 = -(α_V v₂) := by
      have h1 := hα_V_smul (-1 : F.S) v₂
      have heq_neg : (⟨fun j => (-1 : F.S).1 * v₂.1 j, hV_smul (-1 : F.S) v₂.2⟩ : V) = neg_v2 := by
        apply Subtype.ext; funext j; change (-1 : R) * v₂.1 j = -v₂.1 j; rw [neg_one_mul]
      rw [heq_neg, map_neg, map_one, neg_one_mul] at h1
      exact h1
    have hα_eq : α_V v₁ = α_V v₂ := by
      have h := hα_V_add v₁ neg_v2
      change α_V diff = α_V v₁ + α_V neg_v2 at h
      rw [hαd, hneg_α] at h
      exact eq_of_sub_eq_zero (by linear_combination -h)
    have hΦ_eq : Φ_V v₁ = Φ_V v₂ := by
      have hsum : (⟨diff.1 + v₂.1, hV_add diff.2 v₂.2⟩ : V) = v₁ := by
        apply Subtype.ext; funext j; change (v₁.1 j + -v₂.1 j) + v₂.1 j = v₁.1 j; abel
      have h1 := hΦ_V_add diff v₂
      rw [hsum, hΦd, hdiff0, zero_add] at h1
      have hB0 : B_M 0 (θR v₂.1) = 0 := congrArg (fun l => l (θR v₂.1)) B_M_lin.map_zero
      rw [hB0, add_zero] at h1
      exact h1
    exact ⟨hΦ_eq, hα_eq⟩
  let Φ_U : U → K := fun u => Φ_V ⟨liftU u, hliftU_V u⟩
  let α0_U : U → K := fun u => α_V ⟨liftU u, hliftU_V u⟩
  have hΦ_U_apply : ∀ v : V, Φ_U ⟨θR v.1, ⟨v.1, v.2, rfl⟩⟩ = Φ_V v := fun v =>
    (hΦ_indep ⟨liftU _, hliftU_V _⟩ v (hliftU_θ _)).1
  have hα0_U_apply : ∀ v : V, α0_U ⟨θR v.1, ⟨v.1, v.2, rfl⟩⟩ = α_V v := fun v =>
    (hΦ_indep ⟨liftU _, hliftU_V _⟩ v (hliftU_θ _)).2
  let BU : U →ₗ[K] U →ₗ[K] K :=
    { toFun := fun u =>
        { toFun := fun v => B_M u.1 v.1
          map_add' := fun v₁ v₂ => hB_M_add_right u.1 v₁.1 v₂.1
          map_smul' := fun t v => hB_M_smul_right t u.1 v.1 }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => hB_M_add_left u₁.1 u₂.1 v.1
      map_smul' := fun t u => LinearMap.ext fun v => hB_M_smul_left t u.1 v.1 }
  have hBU_symm : ∀ u v : U, BU u v = BU v u := fun u v => by
    change B_M u.1 v.1 = B_M v.1 u.1
    rw [← hliftU_θ u, ← hliftU_θ v]
    exact hB_M_symm_V ⟨liftU u, hliftU_V u⟩ ⟨liftU v, hliftU_V v⟩
  have hΦ_U_smul : ∀ (t : K) (u : U), Φ_U (t • u) = t ^ 2 * Φ_U u := by
    intro t u
    obtain ⟨μ, rfl⟩ := F.htoK_surj t
    let v : V := ⟨liftU u, hliftU_V u⟩
    have hθv : (⟨θR v.1, ⟨v.1, v.2, rfl⟩⟩ : U) = u := Subtype.ext (hliftU_θ u)
    let v' : V := ⟨fun j => μ.1 * v.1 j, hV_smul μ v.2⟩
    have hθv' : (⟨θR v'.1, ⟨v'.1, v'.2, rfl⟩⟩ : U) = F.toK μ • u := by
      apply Subtype.ext; funext j
      change F.αM.actAlg F.c_bar (μ.1 * v.1 j) = F.toK μ • u.1 j
      have hj : F.αM.actAlg F.c_bar (v.1 j) = u.1 j := congrFun (hliftU_θ u) j
      rw [F.hS_act μ (v.1 j), hj]
    rw [← hθv', hΦ_U_apply v', hΦ_V_smul μ v, ← hΦ_U_apply v, hθv]
  have hΦ_U_add : ∀ u₁ u₂ : U, Φ_U (u₁ + u₂) = Φ_U u₁ + Φ_U u₂ + BU u₁ u₂ := by
    intro u₁ u₂
    let v₁ : V := ⟨liftU u₁, hliftU_V u₁⟩
    let v₂ : V := ⟨liftU u₂, hliftU_V u₂⟩
    let v12 : V := ⟨v₁.1 + v₂.1, hV_add v₁.2 v₂.2⟩
    have hθ12 : (⟨θR v12.1, ⟨v12.1, v12.2, rfl⟩⟩ : U) = u₁ + u₂ := by
      apply Subtype.ext; funext j
      change F.αM.actAlg F.c_bar (v₁.1 j + v₂.1 j) = u₁.1 j + u₂.1 j
      have h1 : F.αM.actAlg F.c_bar (v₁.1 j) = u₁.1 j := congrFun (hliftU_θ u₁) j
      have h2 : F.αM.actAlg F.c_bar (v₂.1 j) = u₂.1 j := congrFun (hliftU_θ u₂) j
      rw [F.αM.actAlg_add_right, h1, h2]
    rw [← hθ12, hΦ_U_apply v12, hΦ_V_add v₁ v₂]
    change Φ_U u₁ + Φ_U u₂ + B_M (θR v₁.1) (θR v₂.1) = _
    rw [hliftU_θ u₁, hliftU_θ u₂]; rfl
  let α0_lin : U →ₗ[K] K :=
    { toFun := α0_U
      map_add' := fun u₁ u₂ => by
        let v₁ : V := ⟨liftU u₁, hliftU_V u₁⟩
        let v₂ : V := ⟨liftU u₂, hliftU_V u₂⟩
        let v12 : V := ⟨v₁.1 + v₂.1, hV_add v₁.2 v₂.2⟩
        have hθ12 : (⟨θR v12.1, ⟨v12.1, v12.2, rfl⟩⟩ : U) = u₁ + u₂ := by
          apply Subtype.ext; funext j
          change F.αM.actAlg F.c_bar (v₁.1 j + v₂.1 j) = u₁.1 j + u₂.1 j
          have h1 : F.αM.actAlg F.c_bar (v₁.1 j) = u₁.1 j := congrFun (hliftU_θ u₁) j
          have h2 : F.αM.actAlg F.c_bar (v₂.1 j) = u₂.1 j := congrFun (hliftU_θ u₂) j
          rw [F.αM.actAlg_add_right, h1, h2]
        rw [← hθ12, hα0_U_apply v12, hα_V_add v₁ v₂]
      map_smul' := fun t u => by
        simp only [RingHom.id_apply, smul_eq_mul]
        obtain ⟨μ, rfl⟩ := F.htoK_surj t
        let v : V := ⟨liftU u, hliftU_V u⟩
        let v' : V := ⟨fun j => μ.1 * v.1 j, hV_smul μ v.2⟩
        have hθv' : (⟨θR v'.1, ⟨v'.1, v'.2, rfl⟩⟩ : U) = F.toK μ • u := by
          apply Subtype.ext; funext j
          change F.αM.actAlg F.c_bar (μ.1 * v.1 j) = F.toK μ • u.1 j
          have hj : F.αM.actAlg F.c_bar (v.1 j) = u.1 j := congrFun (hliftU_θ u) j
          rw [F.hS_act μ (v.1 j), hj]
        rw [← hθv', hα0_U_apply v', hα_V_smul μ v] }
  have hα0_surj : Surjective α0_lin := by
    intro y
    let t : K := y * (F.brK F.c_bar (toM F.d_el))⁻¹
    obtain ⟨μ, hμ⟩ := F.htoK_surj t
    obtain ⟨r0, hr0⟩ := hΞ_all dbar⁻¹
    let r : Fin m → R := fun j => μ.1 * r0 j
    have hrΞ : Ξ r = μ.1 * dd := by
      dsimp only [Ξ, r, dd] at hr0 ⊢
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact congrArg (μ.1 * ·) hr0
    have hrV : r ∈ V := ⟨μ, hrΞ⟩
    refine ⟨⟨θR r, ⟨r, hrV, rfl⟩⟩, ?_⟩
    change α0_U ⟨θR r, ⟨r, hrV, rfl⟩⟩ = y
    rw [hα0_U_apply ⟨r, hrV⟩]
    dsimp only [α_V]
    have htk := hs_uniq ⟨r, hrV⟩ μ hrΞ
    rw [← htk, hμ]
    dsimp only [t]
    rw [mul_assoc, inv_mul_cancel₀ F.hd_ne, mul_one]
  let α_all : (Fin m → C.A) → (U →ₗ[K] K) := fun z =>
    α0_lin + (B_M_lin (fun j => toM (z j))).comp U.subtype
  have hα_one_surj : Surjective (α_all 1) := by
    have h0 : (fun j : Fin m => toM ((1 : Fin m → C.A) j)) = 0 := funext fun _ => htoM_one
    have heq : α_all 1 = α0_lin := by
      dsimp only [α_all]; rw [h0, map_zero]; apply LinearMap.ext; intro u; simp
    rw [heq]; exact hα0_surj
  have hprop_ii : ∀ (z : Fin m → C.A) (u : U),
      ∃ a : Fin m → C.A,
        (∀ j : Fin m, toM (a j) = u.1 j) ∧
        (F.eK (Φ_U u + α_all z u) : G) =
          commProd (fun j => (z j : G) * (a j : G)) x *
          (commProd (fun j => (z j : G)) x)⁻¹ := by
    intro z u
    choose t ht using fun j : Fin m => F.hactAlg_surj (toM (z j))
    let r : Fin m → R := liftU u
    have hrV : r ∈ V := hliftU_V u
    have hθr : θR r = u.1 := hliftU_θ u
    choose a ha_at using fun j : Fin m => htoAt_surj (At.αAt.actAlg c_tilde (r j))
    have ha_M : ∀ j : Fin m, toM (a j) = u.1 j := fun j => by
      rw [← At.hatToM_apply, ha_at j, At.hatToM_alg, hc_atToM]
      exact congrFun hθr j
    choose z' hz'_at using fun j : Fin m => htoAt_surj (At.αAt.actAlg c_tilde (t j))
    have hb_mem : ∀ j : Fin m, (z j : G) * (z' j : G)⁻¹ ∈ C.B := fun j => by
      have heqM : toM (z' j) = toM (z j) := by
        rw [← At.hatToM_apply, hz'_at j, At.hatToM_alg, hc_atToM, ht j]
      have h1 : (z' j : G)⁻¹ * (z j : G) ∈ C.B := (htoM_eq_iff (z' j) (z j)).mp heqM
      have h2 := C.hBn.conj_mem _ h1 (z' j : G)
      convert h2 using 1; group
    have hfactor_B : ∀ (w : Fin m → C.A) (b : Fin m → G), (∀ j, b j ∈ C.B) →
        commProd (fun j => b j * (w j : G)) x =
          commProd (fun j => (w j : G)) x * commProd b x := by
      intro w b hb
      have hpt : ∀ j : Fin m, ⁅b j * (w j : G), x j⁆ = ⁅(w j : G), x j⁆ * ⁅b j, x j⁆ := by
        intro j
        have hid : ⁅b j * (w j : G), x j⁆ = (b j * ⁅(w j : G), x j⁆ * (b j)⁻¹) * ⁅b j, x j⁆ := by
          simp only [commutatorElement_def]; group
        have hwA : ⁅(w j : G), x j⁆ ∈ C.A := by
          have hm : ⁅(w j : G), x j⁆ = (w j : G) * (x j * (w j : G)⁻¹ * (x j)⁻¹) := by
            simp only [commutatorElement_def]; group
          rw [hm]; exact C.A.mul_mem (w j).2 (C.hAn.conj_mem _ (C.A.inv_mem (w j).2) _)
        have hcomm := commutatorElement_eq_one_iff_mul_comm.mp
          (Subgroup.mem_bot.mp (C.hBA_bot ▸ Subgroup.commutator_mem_commutator (hb j) hwA))
        rw [hid, hcomm]; group
      have hbxB : ∀ j : Fin m, ⁅b j, x j⁆ ∈ C.B := fun j => by
        have hm : ⁅b j, x j⁆ = b j * (x j * (b j)⁻¹ * (x j)⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [hm]; exact C.B.mul_mem (hb j) (C.hBn.conj_mem _ (C.B.inv_mem (hb j)) _)
      have hwxA : ∀ j : Fin m, ⁅(w j : G), x j⁆ ∈ C.A := fun j => by
        have hm : ⁅(w j : G), x j⁆ = (w j : G) * (x j * (w j : G)⁻¹ * (x j)⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [hm]; exact C.A.mul_mem (w j).2 (C.hAn.conj_mem _ (C.A.inv_mem (w j).2) _)
      have hsplit : ∀ (n : ℕ) (P Q : Fin n → G),
          (∀ j, P j ∈ C.A) → (∀ j, Q j ∈ C.B) →
          listProd (fun j => P j * Q j) = listProd P * listProd Q := by
        intro n
        induction n with
        | zero => intro P Q _ _; simp [listProd]
        | succ n ih =>
          intro P Q hP hQ
          rw [listProd_succ', listProd_succ', listProd_succ',
            ih (fun j => P j.castSucc) (fun j => Q j.castSucc)
              (fun j => hP j.castSucc) (fun j => hQ j.castSucc)]
          have hQB : listProd (fun j : Fin n => Q j.castSucc) ∈ C.B := by
            have hgen : ∀ (r : ℕ) (Q' : Fin r → G), (∀ j, Q' j ∈ C.B) → listProd Q' ∈ C.B := by
              intro r; induction r with
              | zero => intro _ _; exact C.B.one_mem
              | succ k ihk =>
                intro Q' hQ'
                rw [listProd_succ']
                exact C.B.mul_mem (ihk (fun j => Q' j.castSucc) (fun j => hQ' j.castSucc))
                  (hQ' (Fin.last k))
            exact hgen n (fun j => Q j.castSucc) (fun j => hQ j.castSucc)
          have hcomm := commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (C.hBA_bot ▸ Subgroup.commutator_mem_commutator hQB (hP (Fin.last n))))
          calc (listProd (fun j : Fin n => P j.castSucc) * listProd (fun j : Fin n => Q j.castSucc)) *
                (P (Fin.last n) * Q (Fin.last n))
              = listProd (fun j : Fin n => P j.castSucc) *
                (listProd (fun j : Fin n => Q j.castSucc) * P (Fin.last n)) * Q (Fin.last n) := by group
            _ = listProd (fun j : Fin n => P j.castSucc) *
                (P (Fin.last n) * listProd (fun j : Fin n => Q j.castSucc)) * Q (Fin.last n) := by rw [hcomm]
            _ = (listProd (fun j : Fin n => P j.castSucc) * P (Fin.last n)) *
                (listProd (fun j : Fin n => Q j.castSucc) * Q (Fin.last n)) := by group
      dsimp only [commProd]; simp_rw [hpt]; exact hsplit m _ _ hwxA hbxB
    let b : Fin m → G := fun j => (z j : G) * (z' j : G)⁻¹
    have hz_eq : ∀ j : Fin m, (z j : G) = b j * (z' j : G) := fun j => by dsimp [b]; group
    have hza_eq : ∀ j : Fin m, (z j : G) * (a j : G) = b j * ((z' j * a j : C.A) : G) := fun j => by
      change (z j : G) * (a j : G) = ((z j : G) * (z' j : G)⁻¹) * ((z' j : G) * (a j : G)); group
    have hcomm_z : commProd (fun j => (z j : G)) x = (f t : G) * commProd b x := by
      have : (fun j => (z j : G)) = (fun j => b j * (z' j : G)) := funext hz_eq
      rw [this, hfactor_B z' b hb_mem]
      congr 1; dsimp only [f, commProd]; rw [coe_listProd_subgroup C.A]; congr 1; funext j
      rw [← hz'_at j, At.hcommAt_apply (z' j) (x j)]
    have hcomm_za : commProd (fun j => (z j : G) * (a j : G)) x = (f (t + r) : G) * commProd b x := by
      have : (fun j => (z j : G) * (a j : G)) = (fun j => b j * ((z' j * a j : C.A) : G)) := funext hza_eq
      rw [this, hfactor_B (fun j => z' j * a j) b hb_mem]
      congr 1; dsimp only [f, commProd]; rw [coe_listProd_subgroup C.A]; congr 1; funext j
      have htr : toAt (z' j * a j) = At.αAt.actAlg c_tilde ((t + r) j) := by
        rw [htoAt_mul, hz'_at j, ha_at j, ← RightAct.actAlg_add_right]; rfl
      rw [← htr, At.hcommAt_apply (z' j * a j) (x j)]
    refine ⟨a, ha_M, ?_⟩
    rw [hcomm_za, hcomm_z]
    have hcancel : ((f (t + r) : G) * commProd b x) * ((f t : G) * commProd b x)⁻¹ =
        (f (t + r) : G) * (f t : G)⁻¹ := by group
    rw [hcancel, hf_add t r]
    have hfr_cent : ∀ w : G, (f r : G) * w = w * (f r : G) := fun w =>
      commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (C.hA'G_bot ▸ Subgroup.commutator_mem_commutator (hf_mem_A' hrV) (Subgroup.mem_top w)))
    have hB_cent : ∀ w : G, (F.eK (B_M (θR t) (θR r)) : G) * w = w * (F.eK (B_M (θR t) (θR r)) : G) := fun w =>
      commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (C.hA'G_bot ▸ Subgroup.commutator_mem_commutator
          (F.eK (B_M (θR t) (θR r))).2 (Subgroup.mem_top w)))
    have hfr_val : (f r : G) = (F.eK (Φ_U u + α0_lin u) : G) := by
      have : Φ_U u + α0_lin u = f_V ⟨r, hrV⟩ := by
        change Φ_U u + α0_U u = f_V ⟨r, hrV⟩
        dsimp only [Φ_U, α0_U, Φ_V, r]; ring
      rw [this]; dsimp only [f_V]; rw [F.eK.apply_symm_apply]
    have hθt : θR t = fun j => toM (z j) := funext ht
    have hadd_K : Φ_U u + α_all z u = (Φ_U u + α0_lin u) + B_M (θR t) (θR r) := by
      change Φ_U u + (α0_lin u + B_M (fun j => toM (z j)) u.1) = _
      rw [hθt, hθr]; ring
    rw [hadd_K, F.heK_add_coe, ← hfr_val]
    calc (f r : G) * (F.eK (B_M (θR t) (θR r)) : G)
        = (f t : G) * ((f r : G) * (F.eK (B_M (θR t) (θR r)) : G)) * (f t : G)⁻¹ := by
          rw [← mul_assoc (f t : G), ← hfr_cent (f t : G), mul_assoc (f r : G), ← hB_cent (f t : G)]; group
      _ = (f t : G) * (f r : G) * (F.eK (B_M (θR t) (θR r)) : G) * (f t : G)⁻¹ := by group
  exact ⟨U, Φ_U, BU, α_all,
    hU_card, hΦ_U_smul, hΦ_U_add, hBU_symm, hα_one_surj, hprop_ii⟩

/-- From `CoverData`, extract the finite field `K`, the `K`-space structure on `M = A/B`,
the isomorphism `eK : K ≃ ⁅A, A⁆`, and Nikolov-Segal Proposition 6.1 (`quadmap`) for ANY finite
generating tuple `x : Fin m → G` and ANY `d`-element generating set `g0 : Fin d → G`. -/
theorem prop_6_1 (C : CoverData G p)
    (d : ℕ) (g0 : Fin d → G) (hg0 : C.B ⊔ Subgroup.closure (Set.range g0) = ⊤) :
    haveI := C.hAn; haveI := C.hBn; haveI := C.hGbar_fin
    let M := Additive (C.A ⧸ C.B.subgroupOf C.A)
    let toM : C.A → M := fun a => Additive.ofMul (QuotientGroup.mk a)
    ∃ (K : Type u) (_ : Field K) (_ : Finite K)
      (_ : AddCommGroup M) (_ : Module K M)
      (eK : K ≃ (⁅C.A, C.A⁆ : Subgroup G)),
      (2 < Nat.card K) ∧
      (Nat.card K ^ 2 ≤ Nat.card M) ∧
      (∀ t : K, ((2 : ZMod p) = 0 → t + t = 0) ∧ ((2 : ZMod p) ≠ 0 → (2 : K) ≠ 0)) ∧
      (eK 0 = 1 ∧ ∀ t₁ t₂ : K, eK (t₁ + t₂) = eK t₁ * eK t₂) ∧
      (∀ (m : ℕ) (x : Fin m → G), C.B ⊔ Subgroup.closure (Set.range x) = ⊤ →
        ∃ (U : Submodule K (Fin m → M))
          (Φ : U → K) (BU : U →ₗ[K] U →ₗ[K] K)
          (α : (Fin m → C.A) → (U →ₗ[K] K)),
          (Nat.card M ^ m ≤ Nat.card U * Nat.card M ^ d) ∧
          (∀ (c : K) (u : U), Φ (c • u) = c ^ 2 * Φ u) ∧
          (∀ u v : U, Φ (u + v) = Φ u + Φ v + BU u v) ∧
          (∀ u v : U, BU u v = BU v u) ∧
          Surjective (α 1) ∧
          (∀ (z : Fin m → C.A) (u : U),
            ∃ a : Fin m → C.A,
              (∀ j : Fin m, toM (a j) = u.1 j) ∧
              (eK (Φ u + α z u) : G) =
                commProd (fun j => (z j : G) * (a j : G)) x *
                (commProd (fun j => (z j : G)) x)⁻¹)) := by
  classical
  haveI := C.hAn
  haveI := C.hBn
  haveI := C.hGbar_fin
  let BA : Subgroup C.A := C.B.subgroupOf C.A
  haveI : BA.Normal := Subgroup.normal_subgroupOf
  letI hM_comm : CommGroup (C.A ⧸ BA) :=
    { (inferInstance : Group (C.A ⧸ BA)) with
      mul_comm := fun a b => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        change ((a * b : C.A) : G)⁻¹ * ((b * a : C.A) : G) ∈ C.B
        have h1 : ((a * b : C.A) : G)⁻¹ * ((b * a : C.A) : G) = ⁅(b : G)⁻¹, (a : G)⁻¹⁆ := by
          simp only [Subgroup.coe_mul, commutatorElement_def]; group
        rw [h1]
        exact C.hA'B (Subgroup.commutator_mem_commutator (C.A.inv_mem b.2) (C.A.inv_mem a.2)) }
  let M := Additive (C.A ⧸ BA)
  have hMexp' : ∀ m : M, p • m = 0 := fun m => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
    change Additive.ofMul ((Additive.toMul m) ^ p) = Additive.ofMul 1
    rw [← ha, ← QuotientGroup.mk_pow]
    congr 1; exact (QuotientGroup.eq_one_iff (a ^ p)).mpr (C.hM_exp a)
  letI hModZModM : Module (ZMod p) M := zmodModuleOfExp hMexp'
  let toM : C.A → M := fun a => Additive.ofMul (QuotientGroup.mk a)
  have htoM_mul : ∀ a₁ a₂ : C.A, toM (a₁ * a₂) = toM a₁ + toM a₂ := fun _ _ => rfl
  have htoM_eq_iff : ∀ a₁ a₂ : C.A, toM a₁ = toM a₂ ↔ (a₁ : G)⁻¹ * (a₂ : G) ∈ C.B := fun a₁ a₂ => by
    constructor
    · intro h
      have hq : (QuotientGroup.mk a₁ : C.A ⧸ BA) = QuotientGroup.mk a₂ := congrArg Additive.toMul h
      exact (QuotientGroup.eq (s := BA)).mp hq
    · intro hB
      have hq : (QuotientGroup.mk a₁ : C.A ⧸ BA) = QuotientGroup.mk a₂ :=
        (QuotientGroup.eq (s := BA)).mpr hB
      exact congrArg Additive.ofMul hq
  have htoM_surj : Surjective toM := fun m => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
    exact ⟨a, by dsimp [toM]; rw [ha]; rfl⟩
  haveI hM_fin : Finite M := by
    let qB : G →* G ⧸ C.B := QuotientGroup.mk' C.B
    let f : C.A ⧸ BA → G ⧸ C.B := QuotientGroup.lift BA (qB.comp C.A.subtype) fun a ha => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        ← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact ha
    have hf_inj : Injective f := fun x y hxy => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      rw [QuotientGroup.eq]
      have h1 : qB ((a : G)⁻¹ * (b : G)) = 1 := by rw [map_mul, map_inv, inv_mul_eq_one]; exact hxy
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
      exact h1
    exact Finite.of_injective (fun m : M => f (Additive.toMul m))
      (hf_inj.comp Additive.toMul.injective)
  letI hA'_comm : CommGroup (⁅C.A, C.A⁆ : Subgroup G) :=
    { (inferInstance : Group (⁅C.A, C.A⁆ : Subgroup G)) with
      mul_comm := fun a b => by
        apply Subtype.ext
        have hc := C.hA'G_bot ▸ Subgroup.commutator_mem_commutator a.2 (Subgroup.mem_top b.1)
        exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc) }
  let A' := Additive (⁅C.A, C.A⁆ : Subgroup G)
  have hA'exp' : ∀ z : A', p • z = 0 := fun z => C.hA'_exp (Additive.toMul z)
  letI hModZModA' : Module (ZMod p) A' := zmodModuleOfExp hA'exp'
  let eA' : A' ≃ (⁅C.A, C.A⁆ : Subgroup G) := Additive.toMul
  let A'sub : Subgroup C.A := (⁅C.A, C.A⁆).subgroupOf C.A
  haveI : A'sub.Normal := Subgroup.normal_subgroupOf
  letI hAt_comm : CommGroup (C.A ⧸ A'sub) :=
    { (inferInstance : Group (C.A ⧸ A'sub)) with
      mul_comm := fun a b => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        change ((a * b : C.A) : G)⁻¹ * ((b * a : C.A) : G) ∈ ⁅C.A, C.A⁆
        have h1 : ((a * b : C.A) : G)⁻¹ * ((b * a : C.A) : G) = ⁅(b : G)⁻¹, (a : G)⁻¹⁆ := by
          simp only [Subgroup.coe_mul, commutatorElement_def]; group
        rw [h1]
        exact Subgroup.commutator_mem_commutator (C.A.inv_mem b.2) (C.A.inv_mem a.2) }
  let Atilde := Additive (C.A ⧸ A'sub)
  let toAt : C.A → Atilde := fun a => Additive.ofMul (QuotientGroup.mk a)
  have htoAt_mul : ∀ a₁ a₂ : C.A, toAt (a₁ * a₂) = toAt a₁ + toAt a₂ := fun _ _ => rfl
  have htoAt_eq_iff : ∀ a₁ a₂ : C.A, toAt a₁ = toAt a₂ ↔ (a₁ : G)⁻¹ * (a₂ : G) ∈ ⁅C.A, C.A⁆ :=
    fun a₁ a₂ => by
      constructor
      · intro h
        have hq : (QuotientGroup.mk a₁ : C.A ⧸ A'sub) = QuotientGroup.mk a₂ := congrArg Additive.toMul h
        exact (QuotientGroup.eq (s := A'sub)).mp hq
      · intro hA'
        have hq : (QuotientGroup.mk a₁ : C.A ⧸ A'sub) = QuotientGroup.mk a₂ :=
          (QuotientGroup.eq (s := A'sub)).mpr hA'
        exact congrArg Additive.ofMul hq
  have htoAt_surj : Surjective toAt := fun a => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
    exact ⟨u, by dsimp [toAt]; rw [hu]; rfl⟩
  obtain ⟨K, hFieldK, hFinK, hModKM, ⟨F⟩⟩ :=
    cover_build_K C M toM htoM_mul htoM_eq_iff htoM_surj A' eA' rfl (fun _ _ => rfl)
  letI := hFieldK; letI := hFinK; letI := hModKM
  obtain ⟨At⟩ :=
    cover_build_Atilde C M toM htoM_mul htoM_eq_iff K F Atilde toAt htoAt_mul htoAt_eq_iff htoAt_surj
  exact ⟨K, hFieldK, hFinK, inferInstance, hModKM, F.eK,
    F.hK_gt2, F.hK2_le_M, F.hcharK, ⟨F.heK_zero, F.heK_add⟩,
    fun m x hx =>
      cover_prop_6_1_for_x C M toM htoM_mul htoM_eq_iff K F Atilde toAt
        htoAt_mul htoAt_eq_iff htoAt_surj At d g0 hg0 m x hx⟩

end Section6

end QuadMap

end NSSoluble

end Part5b

section Part5c

open Function Subgroup
open scoped commutatorElement

namespace NSSoluble

section SolEqns

universe u

/-! ### Normal commutator membership & abelian commutator product helpers -/

private lemma fin3_exists_third (s t : Fin 3) (hst : s ≠ t) :
    ∃ j0 : Fin 3, j0 ≠ s ∧ j0 ≠ t := by
  revert s t hst; decide

private lemma fin3_eq_of_ne (s t j0 i : Fin 3)
    (hst : s ≠ t) (hjs : j0 ≠ s) (hjt : j0 ≠ t) (hij : i ≠ j0) :
    i = s ∨ i = t := by
  revert s t j0 i hst hjs hjt hij; decide

private lemma bool_pigeonhole3 (b : Fin 3 → Bool) :
    ∃ s t : Fin 3, s ≠ t ∧ b s = b t := by
  by_cases h01 : b 0 = b 1
  · exact ⟨0, 1, by decide, h01⟩
  · by_cases h02 : b 0 = b 2
    · exact ⟨0, 2, by decide, h02⟩
    · refine ⟨1, 2, by decide, ?_⟩
      cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2
      all_goals first | rfl | exact absurd (hb0.trans hb1.symm) h01 | exact absurd (hb0.trans hb2.symm) h02

private lemma prod3_of_distinct {G : Type*} [Group G] (f : Fin 3 → G) (s t j0 : Fin 3)
    (hst : s ≠ t) (hjs : j0 ≠ s) (hjt : j0 ≠ t)
    (hcomm_st : f s * f t = f t * f s) (hcent_j0 : ∀ w : G, f j0 * w = w * f j0) :
    f 0 * f 1 * f 2 = f s * f t * f j0 := by
  fin_cases s <;> fin_cases t <;> fin_cases j0 <;>
    first
    | exact absurd rfl hst
    | exact absurd rfl hjs
    | exact absurd rfl hjt
    | rfl
    | (change f 0 * f 1 * f 2 = f 0 * f 2 * f 1
       rw [mul_assoc, show f 1 * f 2 = f 2 * f 1 from hcent_j0 _, ← mul_assoc])
    | (change f 0 * f 1 * f 2 = f 1 * f 0 * f 2
       rw [← show f 1 * f 0 = f 0 * f 1 from hcomm_st])
    | (change f 0 * f 1 * f 2 = f 1 * f 2 * f 0
       rw [show f 0 * f 1 = f 1 * f 0 from hcent_j0 _, mul_assoc,
           show f 0 * f 2 = f 2 * f 0 from hcent_j0 _, ← mul_assoc])
    | (change f 0 * f 1 * f 2 = f 2 * f 0 * f 1
       rw [mul_assoc, show f 1 * f 2 = f 2 * f 1 from hcent_j0 _, ← mul_assoc,
           ← show f 2 * f 0 = f 0 * f 2 from hcomm_st])
    | (change f 0 * f 1 * f 2 = f 2 * f 1 * f 0
       rw [show f 0 * f 1 = f 1 * f 0 from hcent_j0 _, mul_assoc,
           show f 0 * f 2 = f 2 * f 0 from hcent_j0 _, ← mul_assoc,
           ← show f 2 * f 1 = f 1 * f 2 from hcomm_st])

private lemma listProd_mem_subgroup {G : Type*} [Group G] (H : Subgroup G) {k : ℕ}
    (f : Fin k → G) (hf : ∀ j, f j ∈ H) : listProd f ∈ H := by
  induction k with
  | zero => exact H.one_mem
  | succ r ihr =>
    rw [listProd_succ']
    exact H.mul_mem (ihr (fun j => f j.castSucc) (fun j => hf j.castSucc)) (hf (Fin.last r))

/-- If `N ◁ G` and `a ∈ N`, then `[a, y] ∈ N` for every `y ∈ G`. -/
lemma commutatorElement_mem_normal_left {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {a : G} (ha : a ∈ N) (y : G) : ⁅a, y⁆ ∈ N := by
  have h : ⁅a, y⁆ = a * (y * a⁻¹ * y⁻¹) := by simp only [commutatorElement_def]; group
  rw [h]; exact N.mul_mem ha ((inferInstance : N.Normal).conj_mem _ (N.inv_mem ha) y)

/-- If `Z ◁ G` is abelian (`[Z, Z] = 1`) and `Z ⊔ ⟨g_0, ..., g_{d-1}⟩ = ⊤`,
then every element of `[Z, G]` equals `commProd a g` for some `a : Fin d → Z`. -/
lemma abelian_commutator_eq_commProd {G : Type*} [Group G]
    (Z : Subgroup G) [Z.Normal] (hZab : ⁅Z, Z⁆ = ⊥)
    {d : ℕ} (g : Fin d → G) (hg : Z ⊔ Subgroup.closure (Set.range g) = ⊤) :
    ∀ x ∈ ⁅Z, (⊤ : Subgroup G)⁆, ∃ a : Fin d → Z, commProd (fun i => (a i : G)) g = x := by
  have hZcomm : ∀ u v : G, u ∈ Z → v ∈ Z → u * v = v * u := fun u v hu hv =>
    commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hZab ▸ Subgroup.commutator_mem_commutator hu hv))
  have hcomm_mem : ∀ (z : Z) (w : G), ⁅(z : G), w⁆ ∈ Z := fun z w =>
    commutatorElement_mem_normal_left Z z.2 w
  have hmul_left : ∀ (a b : Z) (w : G), ⁅(a : G) * (b : G), w⁆ = ⁅(a : G), w⁆ * ⁅(b : G), w⁆ := by
    intro a b w
    have hid : ⁅(a : G) * (b : G), w⁆ = ((a : G) * ⁅(b : G), w⁆ * (a : G)⁻¹) * ⁅(a : G), w⁆ := by
      simp only [commutatorElement_def]; group
    rw [hid, hZcomm a.1 _ a.2 (hcomm_mem b w)]
    calc (⁅(b : G), w⁆ * (a : G) * (a : G)⁻¹) * ⁅(a : G), w⁆
        = ⁅(b : G), w⁆ * ⁅(a : G), w⁆ := by group
      _ = ⁅(a : G), w⁆ * ⁅(b : G), w⁆ := hZcomm _ _ (hcomm_mem b w) (hcomm_mem a w)
  have hinv_left : ∀ (a : Z) (w : G), ⁅(a : G)⁻¹, w⁆ = ⁅(a : G), w⁆⁻¹ := by
    intro a w
    have h := hmul_left a⁻¹ a w
    rw [Subgroup.coe_inv, inv_mul_cancel, commutatorElement_one_left] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hlistZ : ∀ (k : ℕ) (f : Fin k → G), (∀ j, f j ∈ Z) → listProd f ∈ Z := by
    intro k; induction k with
    | zero => intro _ _; exact Z.one_mem
    | succ r ihr =>
      intro f hf; rw [listProd_succ']
      exact Z.mul_mem (ihr _ fun j => hf j.castSucc) (hf (Fin.last r))
  let P : Subgroup G :=
    { carrier := {x | ∃ a : Fin d → Z, commProd (fun i => (a i : G)) g = x}
      one_mem' := ⟨fun _ => 1, by
        dsimp [commProd]
        clear * -
        induction d with
        | zero => rfl
        | succ n ih => rw [listProd_succ', ih, commutatorElement_one_left, mul_one]⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨fun i => a i * b i, ?_⟩
        have hcomm_list : ∀ (n : ℕ) (u v : Fin n → Z) (y : Fin n → G),
            commProd (fun i => (u i : G) * (v i : G)) y =
              commProd (fun i => (u i : G)) y * commProd (fun i => (v i : G)) y := by
          intro n; induction n with
          | zero => intro _ _ _; simp [commProd, listProd_zero]
          | succ n ih =>
            intro u v y
            unfold commProd
            rw [listProd_succ', listProd_succ', listProd_succ', hmul_left]
            have hstep := ih (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => y i.castSucc)
            unfold commProd at hstep
            rw [hstep]
            have hVmem : listProd (fun i : Fin n => ⁅(v i.castSucc : G), y i.castSucc⁆) ∈ Z :=
              hlistZ n _ fun i => hcomm_mem _ _
            calc (listProd (fun i : Fin n => ⁅(u i.castSucc : G), y i.castSucc⁆) *
                  listProd (fun i : Fin n => ⁅(v i.castSucc : G), y i.castSucc⁆)) *
                  (⁅(u (Fin.last n) : G), y (Fin.last n)⁆ * ⁅(v (Fin.last n) : G), y (Fin.last n)⁆)
                = listProd (fun i : Fin n => ⁅(u i.castSucc : G), y i.castSucc⁆) *
                  (listProd (fun i : Fin n => ⁅(v i.castSucc : G), y i.castSucc⁆) *
                    ⁅(u (Fin.last n) : G), y (Fin.last n)⁆) *
                  ⁅(v (Fin.last n) : G), y (Fin.last n)⁆ := by group
              _ = listProd (fun i : Fin n => ⁅(u i.castSucc : G), y i.castSucc⁆) *
                  (⁅(u (Fin.last n) : G), y (Fin.last n)⁆ *
                    listProd (fun i : Fin n => ⁅(v i.castSucc : G), y i.castSucc⁆)) *
                  ⁅(v (Fin.last n) : G), y (Fin.last n)⁆ := by
                  rw [hZcomm _ _ hVmem (hcomm_mem _ _)]
              _ = (listProd (fun i : Fin n => ⁅(u i.castSucc : G), y i.castSucc⁆) *
                    ⁅(u (Fin.last n) : G), y (Fin.last n)⁆) *
                  (listProd (fun i : Fin n => ⁅(v i.castSucc : G), y i.castSucc⁆) *
                    ⁅(v (Fin.last n) : G), y (Fin.last n)⁆) := by group
        exact hcomm_list d a b g
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨fun i => (a i)⁻¹, ?_⟩
        have hinv_list : ∀ (n : ℕ) (u : Fin n → Z) (y : Fin n → G),
            commProd (fun i => ((u i)⁻¹ : G)) y = (commProd (fun i => (u i : G)) y)⁻¹ := by
          intro n; induction n with
          | zero => intro _ _; simp [commProd, listProd_zero]
          | succ n ih =>
            intro u y
            unfold commProd
            rw [listProd_succ', listProd_succ', mul_inv_rev, hinv_left]
            have hstep := ih (fun i => u i.castSucc) (fun i => y i.castSucc)
            unfold commProd at hstep
            rw [hstep]
            have hUmem : (listProd (fun i : Fin n => ⁅(u i.castSucc : G), y i.castSucc⁆))⁻¹ ∈ Z :=
              Z.inv_mem (hlistZ n _ fun i => hcomm_mem _ _)
            exact hZcomm _ _ hUmem (Z.inv_mem (hcomm_mem _ _))
        exact hinv_list d a g }
  have hall_cl : ∀ w ∈ Subgroup.closure (Set.range g), ∀ z : Z, ⁅(z : G), w⁆ ∈ P := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro z
      classical
      refine ⟨fun j => if j = i then z else 1, ?_⟩
      unfold commProd
      have hsingle : ∀ (n : ℕ) (k : Fin n) (f : Fin n → G),
          (∀ j, j ≠ k → f j = 1) → listProd f = f k := by
        intro n k f
        induction n with
        | zero => exact Fin.elim0 k
        | succ n ih =>
          refine Fin.cases ?_ (fun k' => ?_) k
          · intro hf
            rw [listProd_succ]
            have hrest : (fun j : Fin n => f j.succ) = fun _ => 1 := by
              ext j; exact hf j.succ (Fin.succ_ne_zero j)
            rw [hrest, listProd_one, mul_one]
          · intro hf
            rw [listProd_succ, hf 0 (Fin.succ_ne_zero k').symm, one_mul]
            exact ih k' (fun j => f j.succ) (fun j hj => hf j.succ (fun h => hj (Fin.succ_inj.mp h)))
      have h1 := hsingle d i (fun j => ⁅(if j = i then z else (1 : Z) : Z).1, g j⁆)
        (fun j hj => by simp [hj])
      simpa using h1
    | one =>
      intro z; rw [commutatorElement_one_right]; exact P.one_mem
    | mul x y _ _ ihx ihy =>
      intro z
      have hid1 : ⁅(z : G), x * y⁆ = ⁅(z : G), x⁆ * (x * ⁅(z : G), y⁆ * x⁻¹) := by
        simp only [commutatorElement_def]; group
      have hzy : ⁅(z : G), y⁆ ∈ Z := hcomm_mem z y
      have hid2 : x * ⁅(z : G), y⁆ * x⁻¹ = ⁅⁅(z : G), y⁆⁻¹, x⁆ * ⁅(z : G), y⁆ := by
        rw [hinv_left ⟨⁅(z : G), y⁆, hzy⟩ x]
        simp only [commutatorElement_def]; group
      rw [hid1, hid2, ← mul_assoc]
      exact P.mul_mem (P.mul_mem (ihx z) (ihx ⟨⁅(z : G), y⁆⁻¹, Z.inv_mem hzy⟩)) (ihy z)
    | inv x _ ihx =>
      intro z
      have hz' : x⁻¹ * (z : G)⁻¹ * x ∈ Z := (inferInstance : Z.Normal).conj_mem' _ (Z.inv_mem z.2) x
      have hid : ⁅(z : G), x⁻¹⁆ = ⁅x⁻¹ * (z : G)⁻¹ * x, x⁆ := by
        have hcomm := hZcomm z.1 (x⁻¹ * (z : G)⁻¹ * x) z.2 hz'
        calc ⁅(z : G), x⁻¹⁆ = (z : G) * (x⁻¹ * (z : G)⁻¹ * x) := by
              simp only [commutatorElement_def]; group
          _ = (x⁻¹ * (z : G)⁻¹ * x) * (z : G) := hcomm
          _ = ⁅x⁻¹ * (z : G)⁻¹ * x, x⁆ := by simp only [commutatorElement_def]; group
      rw [hid]
      exact ihx ⟨x⁻¹ * (z : G)⁻¹ * x, hz'⟩
  have hle : ⁅Z, (⊤ : Subgroup G)⁆ ≤ P := by
    rw [Subgroup.commutator_le]
    intro z hz w _
    obtain ⟨z', hz', y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hg.symm ▸ Subgroup.mem_top w)
    have hid : ⁅z, z' * y⁆ = ⁅z, z'⁆ * (z' * ⁅z, y⁆ * z'⁻¹) := by
      simp only [commutatorElement_def]; group
    have hzz' : ⁅z, z'⁆ = 1 :=
      Subgroup.mem_bot.mp (hZab ▸ Subgroup.commutator_mem_commutator hz hz')
    have hzy : ⁅z, y⁆ ∈ Z := hcomm_mem ⟨z, hz⟩ y
    have hconj : z' * ⁅z, y⁆ * z'⁻¹ = ⁅z, y⁆ := by
      rw [hZcomm z' ⁅z, y⁆ hz' hzy]; group
    rw [hid, hzz', one_mul, hconj]
    exact hall_cl y hy ⟨z, hz⟩
  intro x hx
  exact hle hx

/-! ### Coset-counting and abelian image cardinality helpers -/

/-- If `U_set ⊆ Fin m → (N ⧸ Z.subgroupOf N)` maps under `a ↦ commProd (z · a) x` into `{κ}`
(for every lift `a` of `u ∈ U_set`), and `|M|^m ≤ |U_set| * |M|^(d+1)`,
then `|N|^m ≤ |{a : Fin m → N | commProd a x = κ}| * |M|^(d+1)`. -/
lemma card_fiber_ge_of_cosets {G : Type*} [Group G] [Finite G]
    (N Z : Subgroup G) [N.Normal] [Z.Normal] (hZle : Z ≤ N)
    (d m : ℕ) (x : Fin m → G) (κ : G)
    (z : Fin m → N)
    (U_set : Set (Fin m → N ⧸ Z.subgroupOf N))
    (hU_card : Nat.card (N ⧸ Z.subgroupOf N) ^ m ≤
      U_set.ncard * Nat.card (N ⧸ Z.subgroupOf N) ^ (d + 1))
    (hU_hit : ∀ a : Fin m → N, (fun j => (QuotientGroup.mk (a j) : N ⧸ Z.subgroupOf N)) ∈ U_set →
      commProd (fun j => (z j : G) * (a j : G)) x = κ) :
    Nat.card N ^ m ≤
      ({a : Fin m → N | commProd (fun j => (a j : G)) x = κ} : Set (Fin m → N)).ncard *
        Nat.card (N ⧸ Z.subgroupOf N) ^ (d + 1) := by
  classical
  let ZA : Subgroup N := Z.subgroupOf N
  haveI : ZA.Normal := Subgroup.normal_subgroupOf
  let M := N ⧸ ZA
  let q : (Fin m → N) → (Fin m → M) := fun a j => QuotientGroup.mk (a j)
  let Pre : Set (Fin m → N) := {a | q a ∈ U_set}
  let Fib : Set (Fin m → N) := {a | commProd (fun j => (a j : G)) x = κ}
  -- Shifting by z maps Pre injectively into Fib
  have hPre_le_Fib : Pre.ncard ≤ Fib.ncard := by
    let shift : Pre → Fib := fun a => ⟨fun j => z j * a.1 j, hU_hit a.1 a.2⟩
    have hinj : Injective shift := by
      intro a₁ a₂ h
      apply Subtype.ext; funext j
      have hj : z j * a₁.1 j = z j * a₂.1 j := congrFun (congrArg Subtype.val h) j
      exact mul_left_cancel hj
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective shift hinj
  -- Pre is in bijection with U_set × (Fin m → ZA)
  have hq_surj : Surjective q := fun u => by
    choose a ha using fun j : Fin m => QuotientGroup.mk_surjective (u j)
    exact ⟨a, funext ha⟩
  choose sec hsec using fun u => hq_surj u
  let e : U_set × (Fin m → ZA) ≃ Pre :=
    { toFun := fun p => ⟨fun j => sec p.1.1 j * (p.2 j).1, by
        change (fun j => QuotientGroup.mk (sec p.1.1 j * (p.2 j).1)) ∈ U_set
        have heq : (fun j => (QuotientGroup.mk (sec p.1.1 j * (p.2 j).1) : M)) = p.1.1 := by
          funext j
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (p.2 j).2, mul_one]
          exact congrFun (hsec p.1.1) j
        rw [heq]; exact p.1.2⟩
      invFun := fun a =>
        ⟨⟨q a.1, a.2⟩, fun j => ⟨(sec (q a.1) j)⁻¹ * a.1 j, by
          rw [← QuotientGroup.eq]
          exact congrFun (hsec (q a.1)) j⟩⟩
      left_inv := by
        rintro ⟨⟨u, hu⟩, b⟩
        have hqeq : q (fun j => sec u j * (b j).1) = u := by
          funext j
          change (QuotientGroup.mk (sec u j * (b j).1) : M) = u j
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (b j).2, mul_one]
          exact congrFun (hsec u) j
        apply Prod.ext
        · exact Subtype.ext hqeq
        · funext j; apply Subtype.ext
          dsimp only
          rw [hqeq]; group
      right_inv := by
        rintro ⟨a, ha⟩
        apply Subtype.ext; funext j; group }
  have hPre_card : Pre.ncard = U_set.ncard * Nat.card ZA ^ m := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_prod,
      Nat.card_coe_set_eq, Nat.card_fun, Nat.card_fin]
  have hN_card : Nat.card N = Nat.card M * Nat.card ZA :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup ZA
  calc Nat.card N ^ m
      = (Nat.card M * Nat.card ZA) ^ m := by rw [hN_card]
    _ = Nat.card M ^ m * Nat.card ZA ^ m := mul_pow _ _ _
    _ ≤ (U_set.ncard * Nat.card M ^ (d + 1)) * Nat.card ZA ^ m :=
        Nat.mul_le_mul_right _ hU_card
    _ = (U_set.ncard * Nat.card ZA ^ m) * Nat.card M ^ (d + 1) := by ring
    _ = Pre.ncard * Nat.card M ^ (d + 1) := by rw [hPre_card]
    _ ≤ Fib.ncard * Nat.card M ^ (d + 1) := Nat.mul_le_mul_right _ hPre_le_Fib

/-- If `N` is an abelian normal subgroup of a finite `d`-generated group `G`, `Z ≤ N` is central,
and `[N, G] = N`, then `|N| ≤ |N / Z|^d`. -/
lemma card_abelian_image_le {G : Type*} [Group G] [Finite G]
    (d : ℕ) (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (N Z : Subgroup G) [N.Normal] [Z.Normal]
    (hZle : Z ≤ N) (hNab : ⁅N, N⁆ = ⊥) (hNcomm : ⁅N, (⊤ : Subgroup G)⁆ = N)
    (hZcent : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) :
    Nat.card N ≤ Nat.card (N ⧸ Z.subgroupOf N) ^ d := by
  classical
  let ZA : Subgroup N := Z.subgroupOf N
  haveI : ZA.Normal := Subgroup.normal_subgroupOf
  let M := N ⧸ ZA
  -- commProd on (Fin d → N) is surjective onto N and factors through Fin d → M!
  have hsurj_N : ∀ n : N, ∃ a : Fin d → N, commProd (fun j => (a j : G)) g = (n : G) := by
    intro n
    have hmem : (n : G) ∈ ⁅N, (⊤ : Subgroup G)⁆ := hNcomm.symm ▸ n.2
    have hNsup : N ⊔ Subgroup.closure (Set.range g) = ⊤ := by rw [hg, sup_top_eq]
    exact abelian_commutator_eq_commProd N hNab g hNsup (n : G) hmem
  have hindep : ∀ (a₁ a₂ : Fin d → N),
      (∀ j, (QuotientGroup.mk (a₁ j) : M) = QuotientGroup.mk (a₂ j)) →
      commProd (fun j => (a₁ j : G)) g = commProd (fun j => (a₂ j : G)) g := by
    intro a₁ a₂ hq
    unfold commProd; congr 1; funext j; dsimp only
    have hz : (a₁ j : G)⁻¹ * (a₂ j : G) ∈ Z := (QuotientGroup.eq (s := ZA)).mp (hq j)
    have ha2 : (a₂ j : G) = (a₁ j : G) * ((a₁ j : G)⁻¹ * (a₂ j : G)) := by group
    have hcz : ⁅(a₁ j : G)⁻¹ * (a₂ j : G), g j⁆ = 1 :=
      Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator hz (Subgroup.mem_top (g j)))
    rw [ha2]
    have hid : ⁅(a₁ j : G) * ((a₁ j : G)⁻¹ * (a₂ j : G)), g j⁆ =
        ((a₁ j : G) * ⁅(a₁ j : G)⁻¹ * (a₂ j : G), g j⁆ * (a₁ j : G)⁻¹) * ⁅(a₁ j : G), g j⁆ := by
      simp only [commutatorElement_def]; group
    rw [hid, hcz]; group
  choose liftM hliftM using fun m : M => QuotientGroup.mk_surjective m
  let φ : (Fin d → M) → N := fun u =>
    ⟨commProd (fun j => (liftM (u j) : G)) g, by
      dsimp [commProd]
      have : ∀ (k : ℕ) (f : Fin k → G), (∀ j, f j ∈ N) → listProd f ∈ N := by
        intro k; induction k with
        | zero => intro _ _; exact N.one_mem
        | succ k ih =>
          intro f hf
          rw [listProd_succ']
          exact N.mul_mem (ih _ fun j => hf j.castSucc) (hf (Fin.last k))
      apply this; intro j
      exact commutatorElement_mem_normal_left N (liftM (u j)).2 (g j)⟩
  have hφ_surj : Surjective φ := by
    intro n
    obtain ⟨a, ha⟩ := hsurj_N n
    refine ⟨fun j => QuotientGroup.mk (a j), Subtype.ext ?_⟩
    change commProd (fun j => (liftM (QuotientGroup.mk (a j)) : G)) g = (n : G)
    rw [hindep (fun j => liftM (QuotientGroup.mk (a j))) a (fun j => hliftM _), ha]
  have hcard : Nat.card N ≤ Nat.card (Fin d → M) := Nat.card_le_card_of_surjective φ hφ_surj
  rwa [Nat.card_fun, Nat.card_fin] at hcard

/-! ### Nikolov-Segal (Annals 2007) Proposition 6.2 (`phi-equn`) -/

/-- Nikolov-Segal Proposition 6.2 (`phi-equn`) for a finite epimorphic image `Gstar` of a cover
`C : CoverData Ghat p`. -/
theorem prop_6_2 {Ghat Gstar : Type u} [Group Ghat] [Group Gstar] [Finite Gstar]
    {p : ℕ} [Fact p.Prime] (C : CoverData Ghat p)
    (π : Ghat →* Gstar) (hπ_surj : Surjective π) (hker : π.ker ≤ C.B)
    (N Z : Subgroup Gstar) [N.Normal] [Z.Normal]
    (hN : N = C.A.map π) (hZ : Z = C.B.map π)
    (hZcent : ⁅Z, (⊤ : Subgroup Gstar)⁆ = ⊥)
    (hp2_extra : (2 : ZMod p) = 0 →
      ⁅N, (⊤ : Subgroup Gstar)⁆ = N ∧
      Subgroup.closure {y : Gstar | ∃ a : N, (a : Gstar) ^ 2 = y} = ⁅N, N⁆ ∧
      ∀ z ∈ ⁅N, N⁆, z ^ 2 = 1)
    (d m : ℕ) (g : Fin d → Gstar) (hg : Subgroup.closure (Set.range g) = ⊤)
    (x : Fin 3 → Fin m → Gstar)
    (hx : ∀ i : Fin 3, Z ⊔ Subgroup.closure (Set.range (x i)) = ⊤)
    (κ : (⁅N, N⁆ : Subgroup Gstar)) :
    ∃ κs : Fin 3 → N,
      (κs 0 : Gstar) * (κs 1 : Gstar) * (κs 2 : Gstar) = (κ : Gstar) ∧
      ∀ i : Fin 3,
        Nat.card N ^ m ≤
          ({a : Fin m → N | commProd (fun j => (a j : Gstar)) (x i) = (κs i : Gstar)} : Set _).ncard *
            Nat.card (N ⧸ Z.subgroupOf N) ^ (d + 1) := by
  classical
  haveI := C.hAn; haveI := C.hBn; haveI := C.hGbar_fin
  have hZle : Z ≤ N := by rw [hZ, hN]; exact Subgroup.map_mono C.hBA_le
  -- Lift g to Ghat and x i to Ghat
  choose ghat hghat using fun j : Fin d => hπ_surj (g j)
  have hghat_gen : C.B ⊔ Subgroup.closure (Set.range ghat) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hπw : π w ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top (π w)
    have hmap : (Subgroup.closure (Set.range ghat)).map π = Subgroup.closure (Set.range g) := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      congr 1; ext z; simp [hghat]
    rw [← hmap] at hπw
    obtain ⟨w', hw', hww'⟩ := hπw
    have hdiff : w'⁻¹ * w ∈ C.B := hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, hww', inv_mul_cancel])
    have hw_eq : w = w' * (w'⁻¹ * w) := by group
    rw [hw_eq]
    exact (C.B ⊔ Subgroup.closure (Set.range ghat)).mul_mem
      (Subgroup.mem_sup_right hw') (Subgroup.mem_sup_left hdiff)
  choose xhat hxhat_eq using fun (i : Fin 3) (j : Fin m) => hπ_surj (x i j)
  have hxhat_gen : ∀ i : Fin 3, C.B ⊔ Subgroup.closure (Set.range (xhat i)) = ⊤ := by
    intro i
    rw [eq_top_iff]
    intro w _
    have hπw : π w ∈ Z ⊔ Subgroup.closure (Set.range (x i)) := hx i ▸ Subgroup.mem_top (π w)
    have hmap : (C.B ⊔ Subgroup.closure (Set.range (xhat i))).map π =
        Z ⊔ Subgroup.closure (Set.range (x i)) := by
      rw [Subgroup.map_sup, ← hZ, MonoidHom.map_closure, ← Set.range_comp]
      congr 1; congr 1; ext z; simp [hxhat_eq]
    rw [← hmap] at hπw
    obtain ⟨w', hw', hww'⟩ := hπw
    have hdiff : w'⁻¹ * w ∈ C.B := hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, hww', inv_mul_cancel])
    have hw_eq : w = w' * (w'⁻¹ * w) := by group
    rw [hw_eq]
    exact (C.B ⊔ Subgroup.closure (Set.range (xhat i))).mul_mem hw' (Subgroup.mem_sup_left hdiff)
  -- Apply prop_6_1 ONCE to get the shared K, Module K Mhat, eK, and (U_i, Φ_i, BU_i, α_i) for i = 0, 1, 2!
  obtain ⟨K, hFieldK, hFinK, hAddM, hModKM, eK, hK_gt2, hK2_le_M, hcharK, heK_hom, hprop_all⟩ :=
    prop_6_1 C d ghat hghat_gen
  letI := hFieldK
  letI := hFinK
  letI := hAddM
  letI := hModKM
  let Mhat := Additive (C.A ⧸ C.B.subgroupOf C.A)
  let toMhat : C.A → Mhat := fun a => Additive.ofMul (QuotientGroup.mk a)
  let Mstar := N ⧸ Z.subgroupOf N
  -- Isomorphism eM : Mhat ≃ Mstar induced by π!
  have hπA : ∀ a : C.A, π a.1 ∈ N := fun a => hN ▸ ⟨a.1, a.2, rfl⟩
  let πA : C.A →* N :=
    { toFun := fun a => ⟨π a.1, hπA a⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a₁ a₂ => Subtype.ext (map_mul π a₁.1 a₂.1) }
  have hπA_surj : Surjective πA := by
    intro n
    have hn : (n : Gstar) ∈ C.A.map π := hN ▸ n.2
    obtain ⟨a, ha, hπa⟩ := hn
    exact ⟨⟨a, ha⟩, Subtype.ext hπa⟩
  have hπA_ker_B : ∀ a : C.A, (πA a : N) ∈ Z.subgroupOf N ↔ a ∈ C.B.subgroupOf C.A := by
    intro a
    change π a.1 ∈ Z ↔ a.1 ∈ C.B
    constructor
    · intro h
      have h' : π a.1 ∈ C.B.map π := hZ ▸ h
      obtain ⟨b, hb, hπb⟩ := h'
      have hd : b⁻¹ * a.1 ∈ C.B := hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, hπb, inv_mul_cancel])
      have ha_eq : a.1 = b * (b⁻¹ * a.1) := by group
      rw [ha_eq]; exact C.B.mul_mem hb hd
    · intro h
      exact hZ ▸ ⟨a.1, h, rfl⟩
  let eM_mul : (C.A ⧸ C.B.subgroupOf C.A) →* Mstar :=
    QuotientGroup.lift (C.B.subgroupOf C.A) ((QuotientGroup.mk' (Z.subgroupOf N)).comp πA)
      fun a ha => by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact (hπA_ker_B a).mpr ha
  have heM_bij : Bijective eM_mul := by
    constructor
    · intro x y hxy
      obtain ⟨a₁, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨a₂, rfl⟩ := QuotientGroup.mk_surjective y
      rw [QuotientGroup.eq]
      rw [← hπA_ker_B (a₁⁻¹ * a₂)]
      have h1 : QuotientGroup.mk (πA a₁) = (QuotientGroup.mk (πA a₂) : Mstar) := hxy
      rw [QuotientGroup.eq] at h1
      simpa [map_mul, map_inv] using h1
    · intro y
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨a, rfl⟩ := hπA_surj n
      exact ⟨QuotientGroup.mk a, rfl⟩
  let eM : Mhat ≃ Mstar := Additive.toMul.trans (Equiv.ofBijective eM_mul heM_bij)
  haveI : Finite Mhat := Finite.of_equiv Mstar eM.symm
  have hcard_M : Nat.card Mhat = Nat.card Mstar := Nat.card_congr eM
  have heM_toMhat : ∀ a : C.A, eM (toMhat a) = QuotientGroup.mk (πA a) := fun _ => rfl
  -- Transfer the 3 blocks from hprop_all
  have hblock : ∀ i : Fin 3,
      ∃ (U : Submodule K (Fin m → Mhat)) (Φ : U → K) (BU : U →ₗ[K] U →ₗ[K] K)
        (α : (Fin m → C.A) → (U →ₗ[K] K)),
        (Nat.card Mhat ^ m ≤ Nat.card U * Nat.card Mhat ^ d) ∧
        (∀ (c : K) (u : U), Φ (c • u) = c ^ 2 * Φ u) ∧
        (∀ u v : U, Φ (u + v) = Φ u + Φ v + BU u v) ∧
        (∀ u v : U, BU u v = BU v u) ∧
        Surjective (α 1) ∧
        (∀ (z : Fin m → C.A) (u : U),
          ∃ a : Fin m → C.A,
            (∀ j : Fin m, toMhat (a j) = u.1 j) ∧
            (eK (Φ u + α z u) : Ghat) =
              commProd (fun j => (z j : Ghat) * (a j : Ghat)) (xhat i) *
              (commProd (fun j => (z j : Ghat)) (xhat i))⁻¹) :=
    fun i => hprop_all m (xhat i) (hxhat_gen i)
  choose U Φ BU α hU_card hΦ_smul hΦ_add hBU_symm hα1_surj hprop_ii using hblock
  -- Helper: π (eK t) ∈ ⁅N, N⁆ ≤ N, and map t ↦ π (eK t) is a surjective hom K →+ ⁅N, N⁆!
  have hπ_eK_mem : ∀ t : K, π (eK t : Ghat) ∈ ⁅N, N⁆ := fun t => by
    have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
    exact hmap ▸ ⟨(eK t : Ghat), (eK t).2, rfl⟩
  have hπ_eK_surj : ∀ y : (⁅N, N⁆ : Subgroup Gstar), ∃ t : K, π (eK t : Ghat) = (y : Gstar) := by
    intro y
    have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
    have hy : (y : Gstar) ∈ (⁅C.A, C.A⁆).map π := hmap.symm ▸ y.2
    obtain ⟨w, hw, hπw⟩ := hy
    exact ⟨eK.symm ⟨w, hw⟩, by rw [Equiv.apply_symm_apply]; exact hπw⟩
  have hπ_eK_add : ∀ t₁ t₂ : K, π (eK (t₁ + t₂) : Ghat) = π (eK t₁ : Ghat) * π (eK t₂ : Ghat) := by
    intro t₁ t₂
    rw [heK_hom.2 t₁ t₂, Subgroup.coe_mul, map_mul]
  have hπ_eK_zero : π (eK 0 : Ghat) = 1 := by rw [heK_hom.1]; exact map_one π
  -- Key bridge: for any i, z : Fin m → C.A, and t : K, every u ∈ U i with Φ i u + α i z u = t
  -- maps EVERY lift a : Fin m → N of eM ∘ u to commProd (πA(z) · a) (x i) = π(eK t) * commProd (πA(z)) (x i)!
  have hhit_bridge : ∀ (i : Fin 3) (z : Fin m → C.A) (t : K) (a : Fin m → N) (u : U i),
      Φ i u + α i z u = t →
      (∀ j : Fin m, (QuotientGroup.mk (a j) : Mstar) = eM (u.1 j)) →
      commProd (fun j => (πA (z j) : Gstar) * (a j : Gstar)) (x i) =
        π (eK t : Ghat) * commProd (fun j => (πA (z j) : Gstar)) (x i) := by
    intro i z t a u hval ha_q
    obtain ⟨ahat, hahat_M, hahat_eq⟩ := hprop_ii i z u
    -- Apply π to hahat_eq
    have hπeq := congrArg π hahat_eq
    rw [hval, map_mul, map_inv, map_commProd π, map_commProd π] at hπeq
    have hx_eq : (fun j => π (xhat i j)) = x i := funext (hxhat_eq i)
    rw [hx_eq] at hπeq
    have hprod_za : commProd (fun j => π ((z j : Ghat) * (ahat j : Ghat))) (x i) =
        commProd (fun j => (πA (z j) : Gstar) * (a j : Gstar)) (x i) := by
      unfold commProd; congr 1; funext j; dsimp only
      rw [map_mul]
      -- πA (ahat j) and a j have the same image in Mstar = N / Z, so differ by Z (central in Gstar)!
      have hqeq : (QuotientGroup.mk (πA (ahat j)) : Mstar) = QuotientGroup.mk (a j) := by
        rw [← heM_toMhat, hahat_M j, ha_q j]
      have hz : (πA (ahat j) : Gstar)⁻¹ * (a j : Gstar) ∈ Z :=
        (QuotientGroup.eq (s := Z.subgroupOf N)).mp hqeq
      have haj : (πA (z j) : Gstar) * (a j : Gstar) =
          ((πA (z j) : Gstar) * (πA (ahat j) : Gstar)) * ((πA (ahat j) : Gstar)⁻¹ * (a j : Gstar)) := by group
      rw [haj]
      have hcz : ⁅(πA (ahat j) : Gstar)⁻¹ * (a j : Gstar), x i j⁆ = 1 :=
        Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator hz (Subgroup.mem_top (x i j)))
      have hid : ⁅((πA (z j) : Gstar) * (πA (ahat j) : Gstar)) *
            ((πA (ahat j) : Gstar)⁻¹ * (a j : Gstar)), x i j⁆ =
          (((πA (z j) : Gstar) * (πA (ahat j) : Gstar)) *
            ⁅(πA (ahat j) : Gstar)⁻¹ * (a j : Gstar), x i j⁆ *
            ((πA (z j) : Gstar) * (πA (ahat j) : Gstar))⁻¹) *
          ⁅(πA (z j) : Gstar) * (πA (ahat j) : Gstar), x i j⁆ := by
        simp only [commutatorElement_def]; group
      rw [hid, hcz]
      dsimp only [πA, MonoidHom.coe_mk, OneHom.coe_mk]
      group
    rw [hprod_za] at hπeq
    change π (eK t : Ghat) = commProd (fun j => (πA (z j) : Gstar) * (a j : Gstar)) (x i) *
      (commProd (fun j => (πA (z j) : Gstar)) (x i))⁻¹ at hπeq
    calc commProd (fun j => (πA (z j) : Gstar) * (a j : Gstar)) (x i)
        = (commProd (fun j => (πA (z j) : Gstar) * (a j : Gstar)) (x i) *
            (commProd (fun j => (πA (z j) : Gstar)) (x i))⁻¹) *
          commProd (fun j => (πA (z j) : Gstar)) (x i) := by group
      _ = π (eK t : Ghat) * commProd (fun j => (πA (z j) : Gstar)) (x i) := by rw [← hπeq]
  -- Helper: fiber size bound from |U i| ≤ |K|^2 * |{u ∈ U i | Φ i u + α i z u = t}|!
  have hfiber_from_K : ∀ (i : Fin 3) (z : Fin m → C.A) (t : K),
      Nat.card (U i) ≤ Nat.card K ^ 2 * ({u : U i | Φ i u + α i z u = t} : Set (U i)).ncard →
      Nat.card N ^ m ≤
        ({a : Fin m → N | commProd (fun j => (a j : Gstar)) (x i) =
            π (eK t : Ghat) * commProd (fun j => (πA (z j) : Gstar)) (x i)} : Set _).ncard *
          Nat.card Mstar ^ (d + 1) := by
    intro i z t hfib
    let S_K : Set (U i) := {u | Φ i u + α i z u = t}
    let U_set : Set (Fin m → Mstar) := (fun u : U i => fun j => eM (u.1 j)) '' S_K
    have hU_set_card : U_set.ncard = S_K.ncard := by
      apply Set.ncard_image_of_injective
      intro u₁ u₂ h
      apply Subtype.ext; funext j
      exact eM.injective (congrFun h j)
    have hM_bound : Nat.card Mstar ^ m ≤ U_set.ncard * Nat.card Mstar ^ (d + 1) := by
      rw [hU_set_card, ← hcard_M]
      calc Nat.card Mhat ^ m ≤ Nat.card (U i) * Nat.card Mhat ^ d := hU_card i
        _ ≤ (Nat.card K ^ 2 * S_K.ncard) * Nat.card Mhat ^ d := Nat.mul_le_mul_right _ hfib
        _ ≤ (Nat.card Mhat * S_K.ncard) * Nat.card Mhat ^ d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK2_le_M)
        _ = S_K.ncard * Nat.card Mhat ^ (d + 1) := by rw [pow_succ]; ring
    apply card_fiber_ge_of_cosets N Z hZle d m (x i)
      (π (eK t : Ghat) * commProd (fun j => (πA (z j) : Gstar)) (x i))
      (fun j => πA (z j)) U_set hM_bound
    intro a ha
    obtain ⟨u, huS, hu_eq⟩ := ha
    exact hhit_bridge i z t a u huS (fun j => (congrFun hu_eq j).symm)
  -- Helper: each f_i = Φ i + α i 1 is NONZERO (since α i 1 is surjective and |K| > 2)!
  have hf_ne : ∀ i : Fin 3, ∃ u : U i, Φ i u + α i 1 u ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have ht_ex : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
      by_contra hno; push Not at hno
      have hle2 : Nat.card K ≤ 2 := by
        let g0 : K → Bool := fun t => decide (t = 0)
        have hinj : Injective g0 := by
          intro a b hab
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · simp [g0, ha, hb] at hab
          · simp [g0, ha, hb] at hab
          · rw [hno a ha, hno b hb]
        exact (Nat.card_le_card_of_injective g0 hinj).trans (by simp)
      omega
    obtain ⟨t, ht0, ht1⟩ := ht_ex
    obtain ⟨u, hu⟩ := hα1_surj i 1
    have h1 := hall u
    have h2 := hall (t • u)
    rw [hΦ_smul i t u, map_smul, smul_eq_mul] at h2
    have hsub : (t ^ 2 - t) * Φ i u = 0 := by linear_combination h2 - t * h1
    have htt : t ^ 2 - t ≠ 0 := fun h => by
      have : t * (t - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact ht0 h'
      · exact ht1 (sub_eq_zero.mp h')
    have hΦ0 : Φ i u = 0 := (mul_eq_zero.mp hsub).resolve_left htt
    rw [hΦ0, zero_add, hu] at h1
    exact one_ne_zero h1
  -- Separate odd characteristic vs characteristic 2!
  by_cases hp2 : (2 : ZMod p) = 0
  · -- Case 2: p = 2 (using quad_linear_char2 from Part 3!)
    have h2K : ∀ t : K, t + t = 0 := fun t => (hcharK t).1 hp2
    have hP_ex : ∀ i : Fin 3,
        ∃ P : AddSubgroup K,
          (∀ u : U i, Φ i u + α i 1 u ∈ P) ∧
          (∀ y ∈ P, ∃ u : U i, Φ i u + α i 1 u = y) ∧
          Nat.card K ≤ 2 * Nat.card P ∧
          ∀ y ∈ P, Nat.card (U i) ≤ Nat.card K ^ 2 * ({u : U i | Φ i u + α i 1 u = y} : Set (U i)).ncard :=
      fun i => quad_linear_char2 h2K (Φ i) (BU i) (α i 1)
        (hΦ_smul i) (hΦ_add i) (hBU_symm i) (hf_ne i)
    choose P hP_mem hP_surj hP_idx hP_fib using hP_ex
    -- Helper: if P_i ≠ P_j, then P_i ⊔ P_j = ⊤!
    have hsup_top : ∀ i j : Fin 3, P i ≠ P j → P i ⊔ P j = ⊤ := by
      intro i j hne
      have hsub_ne : ¬(P i ≤ P j) ∨ ¬(P j ≤ P i) := by
        by_contra h; push Not at h; exact hne (le_antisymm h.1 h.2)
      -- Any AddSubgroup Q > P i has Nat.card Q > Nat.card (P i), so [K : Q] < [K : P i] ≤ 2, hence Q = ⊤!
      have hstrict_top : ∀ (i0 : Fin 3) (Q : AddSubgroup K), P i0 < Q → Q = ⊤ := by
        intro i0 Q hlt
        have hlt_card : Nat.card (P i0) < Nat.card Q := by
          have hsub : (P i0 : Set K) ⊂ (Q : Set K) := hlt
          have h1 := Set.ncard_lt_ncard hsub (Set.toFinite _)
          rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h1
        have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Q
        have hq_lt2 : Nat.card (K ⧸ Q) * Nat.card Q < 2 * Nat.card Q := by
          rw [← hlag]
          exact lt_of_le_of_lt (hP_idx i0) (Nat.mul_lt_mul_of_pos_left hlt_card (by decide))
        have hq_le1 : Nat.card (K ⧸ Q) ≤ 1 := by
          have : Nat.card (K ⧸ Q) < 2 := Nat.lt_of_mul_lt_mul_right hq_lt2
          omega
        haveI : Subsingleton (K ⧸ Q) := ⟨fun a b => by
          by_contra hne
          have h2 : 2 ≤ Nat.card (K ⧸ Q) := by
            have := Nat.card_le_card_of_injective (fun t : Bool => if t then a else b)
              (fun x y hxy => by
                cases x <;> cases y
                · rfl
                · exact absurd hxy.symm hne
                · exact absurd hxy hne
                · rfl)
            have hcard2 : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
            rwa [hcard2] at this
          omega⟩
        rw [eq_top_iff]; intro x _
        exact (QuotientAddGroup.eq_zero_iff x).mp (Subsingleton.elim _ _)
      rcases hsub_ne with h1 | h2
      · exact hstrict_top j (P i ⊔ P j) (lt_of_le_of_ne le_sup_right fun h => h1 (h ▸ le_sup_left))
      · exact hstrict_top i (P i ⊔ P j) (lt_of_le_of_ne le_sup_left fun h => h2 (h ▸ le_sup_right))
    by_cases hall_eq : P 0 = P 1 ∧ P 1 = P 2
    · -- Subcase 2.2: P 0 = P 1 = P 2 = P!
      obtain ⟨hP01, hP12⟩ := hall_eq
      obtain ⟨hNcomm, hNsq, hN'exp2⟩ := hp2_extra hp2
      -- Map P into ⁅N, N⁆ ≤ N via π ∘ eK
      let Pstar : Subgroup Gstar :=
        { carrier := {y | ∃ t ∈ P 0, π (eK t : Ghat) = y}
          one_mem' := ⟨0, (P 0).zero_mem, hπ_eK_zero⟩
          mul_mem' := by
            rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
            exact ⟨t₁ + t₂, (P 0).add_mem ht₁ ht₂, hπ_eK_add t₁ t₂⟩
          inv_mem' := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨-t, (P 0).neg_mem ht, ?_⟩
            have h := hπ_eK_add t (-t)
            rw [add_neg_cancel, hπ_eK_zero] at h
            exact eq_inv_of_mul_eq_one_right h.symm }
      have hPstar_le : Pstar ≤ ⁅N, N⁆ := by rintro _ ⟨t, _, rfl⟩; exact hπ_eK_mem t
      have hPstar_idx : Nat.card (⁅N, N⁆ : Subgroup Gstar) ≤ 2 * Nat.card Pstar := by
        let Psub : Subgroup (⁅N, N⁆ : Subgroup Gstar) := Pstar.subgroupOf ⁅N, N⁆
        haveI : Psub.Normal := by
          refine ⟨fun n hn g => ?_⟩
          have hcomm : g * n * g⁻¹ = n := by
            apply Subtype.ext
            have h1 := commutatorElement_eq_one_iff_mul_comm.mp
              (Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator
                (by
                  have : ⁅N, N⁆ ≤ Z := by
                    have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
                    rw [← hmap, hZ]; exact Subgroup.map_mono C.hA'B
                  exact this n.2) (Subgroup.mem_top g.1)))
            calc (g : Gstar) * (n : Gstar) * (g : Gstar)⁻¹ = ((n : Gstar) * (g : Gstar)) * (g : Gstar)⁻¹ := by
                  rw [h1]
              _ = n := by group
          rw [hcomm]; exact hn
        let φq : (K ⧸ P 0) → ((⁅N, N⁆ : Subgroup Gstar) ⧸ Psub) := fun q =>
          Quotient.liftOn' q (fun t => QuotientGroup.mk ⟨π (eK t : Ghat), hπ_eK_mem t⟩)
            (fun t₁ t₂ hrel => by
              have hdiff : -t₁ + t₂ ∈ P 0 := QuotientAddGroup.leftRel_apply.mp hrel
              apply QuotientGroup.eq.mpr
              change (π (eK t₁ : Ghat))⁻¹ * π (eK t₂ : Ghat) ∈ Pstar
              refine ⟨-t₁ + t₂, hdiff, ?_⟩
              rw [hπ_eK_add]
              have hinv : π (eK (-t₁) : Ghat) = (π (eK t₁ : Ghat))⁻¹ := by
                have h := hπ_eK_add t₁ (-t₁)
                rw [add_neg_cancel, hπ_eK_zero] at h
                exact eq_inv_of_mul_eq_one_right h.symm
              rw [hinv])
        have hφq_surj : Surjective φq := by
          intro y
          obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
          obtain ⟨t, ht⟩ := hπ_eK_surj z
          refine ⟨QuotientAddGroup.mk t, ?_⟩
          change QuotientGroup.mk ⟨π (eK t : Ghat), hπ_eK_mem t⟩ = QuotientGroup.mk z
          congr 1; exact Subtype.ext ht
        have hqK_le : Nat.card (K ⧸ P 0) ≤ 2 := by
          have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (P 0)
          have hmul : Nat.card (K ⧸ P 0) * Nat.card (P 0) ≤ 2 * Nat.card (P 0) :=
            hlag.symm ▸ hP_idx 0
          exact Nat.le_of_mul_le_mul_right hmul Nat.card_pos
        have hqN_le : Nat.card ((⁅N, N⁆ : Subgroup Gstar) ⧸ Psub) ≤ 2 :=
          (Nat.card_le_card_of_surjective φq hφq_surj).trans hqK_le
        have hlagN := Subgroup.card_eq_card_quotient_mul_card_subgroup Psub
        have hcard_Psub : Nat.card Psub = Nat.card Pstar := by
          let eP : Psub ≃ Pstar :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hPstar_le y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Nat.card_congr eP
        rw [hlagN, hcard_Psub]
        exact Nat.mul_le_mul_right _ hqN_le
      -- Find a : N such that a^2 * κ⁻¹ ∈ Pstar (since N^2 = N' and |N' : Pstar| ≤ 2!)
      have ha_ex : ∃ a : N, (a : Gstar) ^ 2 * (κ : Gstar)⁻¹ ∈ Pstar := by
        by_cases hκP : (κ : Gstar) ∈ Pstar
        · refine ⟨1, ?_⟩
          simpa using Pstar.inv_mem hκP
        · -- Since Pstar < ⁅N, N⁆ = closure {a^2 | a : N}, some a : N has a^2 ∉ Pstar!
          have hsq_ex : ∃ a : N, (a : Gstar) ^ 2 ∉ Pstar := by
            by_contra hall; push Not at hall
            have hle : ⁅N, N⁆ ≤ Pstar := by
              rw [← hNsq, Subgroup.closure_le]
              rintro _ ⟨a, rfl⟩; exact hall a
            exact hκP (hle κ.2)
          obtain ⟨a, ha_not⟩ := hsq_ex
          refine ⟨a, ?_⟩
          -- |⁅N, N⁆ / Psub| ≤ 2, and both a^2 and κ are outside Pstar, so they lie in the SAME coset!
          have ha2_mem : (a : Gstar) ^ 2 ∈ ⁅N, N⁆ := by
            rw [← hNsq]; exact Subgroup.subset_closure ⟨a, rfl⟩
          -- Show (a^2) * κ⁻¹ ∈ Pstar by counting Pstar ∪ (κ * Pstar) ⊆ ⁅N, N⁆!
          by_contra hnot
          -- The 3 elements 1, κ, a^2 would represent 3 distinct cosets of Pstar in ⁅N, N⁆, contradicting index ≤ 2!
          let Psub : Subgroup (⁅N, N⁆ : Subgroup Gstar) := Pstar.subgroupOf ⁅N, N⁆
          haveI : Psub.Normal := by
            refine ⟨fun n hn g => ?_⟩
            have hN'Z : ⁅N, N⁆ ≤ Z := by
              have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
              rw [← hmap, hZ]; exact Subgroup.map_mono C.hA'B
            have h1 := commutatorElement_eq_one_iff_mul_comm.mp
              (Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator (hN'Z n.2) (Subgroup.mem_top g.1)))
            have heq : g * n * g⁻¹ = n := Subtype.ext (by
              calc (g : Gstar) * (n : Gstar) * (g : Gstar)⁻¹ = ((n : Gstar) * (g : Gstar)) * (g : Gstar)⁻¹ := by rw [h1]
                _ = n := by group)
            rw [heq]; exact hn
          let f3 : Fin 3 → (⁅N, N⁆ : Subgroup Gstar) ⧸ Psub := fun r => match r with
            | 0 => QuotientGroup.mk 1
            | 1 => QuotientGroup.mk κ
            | 2 => QuotientGroup.mk ⟨(a : Gstar) ^ 2, ha2_mem⟩
          have hq_iff : ∀ u v : (⁅N, N⁆ : Subgroup Gstar),
              (QuotientGroup.mk u : (⁅N, N⁆ : Subgroup Gstar) ⧸ Psub) = QuotientGroup.mk v ↔
                (u : Gstar)⁻¹ * (v : Gstar) ∈ Pstar := fun u v => QuotientGroup.eq (s := Psub)
          have hf3_inj : Injective f3 := by
            intro r₁ r₂ hr
            have hN'Z : ⁅N, N⁆ ≤ Z := by
              have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
              rw [← hmap, hZ]; exact Subgroup.map_mono C.hA'B
            have hcomm := commutatorElement_eq_one_iff_mul_comm.mp
              (Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator (hN'Z ha2_mem) (Subgroup.mem_top (κ : Gstar)⁻¹)))
            fin_cases r₁ <;> fin_cases r₂
            · rfl
            · exfalso; have h1 := (hq_iff 1 κ).mp hr; rw [Subgroup.coe_one, inv_one, one_mul] at h1; exact hκP h1
            · exfalso; have h1 := (hq_iff 1 ⟨(a : Gstar) ^ 2, ha2_mem⟩).mp hr; rw [Subgroup.coe_one, inv_one, one_mul] at h1; exact ha_not h1
            · exfalso; have h1 := (hq_iff κ 1).mp hr; rw [Subgroup.coe_one, mul_one] at h1; exact hκP (by simpa using Pstar.inv_mem h1)
            · rfl
            · exfalso; have h1 := (hq_iff κ ⟨(a : Gstar) ^ 2, ha2_mem⟩).mp hr; exact hnot (hcomm ▸ h1)
            · exfalso; have h1 := (hq_iff ⟨(a : Gstar) ^ 2, ha2_mem⟩ 1).mp hr; rw [Subgroup.coe_one, mul_one] at h1; exact ha_not (by simpa using Pstar.inv_mem h1)
            · exfalso
              have h1 := Pstar.inv_mem ((hq_iff ⟨(a : Gstar) ^ 2, ha2_mem⟩ κ).mp hr)
              have heq : (((a : Gstar) ^ 2)⁻¹ * (κ : Gstar))⁻¹ = (κ : Gstar)⁻¹ * (a : Gstar) ^ 2 := by group
              rw [heq] at h1
              exact hnot (hcomm ▸ h1)
            · rfl
          have h3le : 3 ≤ Nat.card ((⁅N, N⁆ : Subgroup Gstar) ⧸ Psub) := by
            have := Nat.card_le_card_of_injective f3 hf3_inj
            rwa [Nat.card_fin] at this
          have hlagN := Subgroup.card_eq_card_quotient_mul_card_subgroup Psub
          have hcard_Psub : Nat.card Psub = Nat.card Pstar := by
            let eP : Psub ≃ Pstar :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun y => ⟨⟨y.1, hPstar_le y.2⟩, y.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr eP
          rw [hlagN, hcard_Psub] at hPstar_idx
          have hq_le2 : Nat.card ((⁅N, N⁆ : Subgroup Gstar) ⧸ Psub) ≤ 2 :=
            Nat.le_of_mul_le_mul_right hPstar_idx Nat.card_pos
          omega
      obtain ⟨a, ha_sq⟩ := ha_ex
      -- For each i : Fin 3, find v i : Fin m → N with commProd (v i) (x i) ≡ a (mod ⁅N, N⁆)!
      have hv_ex : ∀ i : Fin 3, ∃ v : Fin m → N, (a : Gstar)⁻¹ * commProd (fun j => (v j : Gstar)) (x i) ∈ ⁅N, N⁆ := by
        intro i
        let qN' : Gstar →* Gstar ⧸ ⁅N, N⁆ := QuotientGroup.mk' ⁅N, N⁆
        let Nbar : Subgroup (Gstar ⧸ ⁅N, N⁆) := N.map qN'
        haveI : Nbar.Normal := Subgroup.Normal.map inferInstance qN' (QuotientGroup.mk'_surjective _)
        have hNbar_ab : ⁅Nbar, Nbar⁆ = ⊥ := by
          rw [eq_bot_iff, Subgroup.commutator_le]
          rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
          rw [← map_commutatorElement, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
          exact Subgroup.commutator_mem_commutator hn₁ hn₂
        have hNbar_comm : ⁅Nbar, (⊤ : Subgroup (Gstar ⧸ ⁅N, N⁆))⁆ = Nbar := by
          have htop : (⊤ : Subgroup Gstar).map qN' = ⊤ := Subgroup.map_top_of_surjective qN' (QuotientGroup.mk'_surjective _)
          rw [← htop, ← Subgroup.map_commutator, hNcomm]
        have hNbar_sup : Nbar ⊔ Subgroup.closure (Set.range (fun j => qN' (x i j))) = ⊤ := by
          have h1 : (N ⊔ Subgroup.closure (Set.range (x i))).map qN' =
              Nbar ⊔ Subgroup.closure (Set.range (fun j => qN' (x i j))) := by
            rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp]; rfl
          rw [← h1]
          have htopN : N ⊔ Subgroup.closure (Set.range (x i)) = ⊤ :=
            top_unique (hx i ▸ sup_le_sup_right hZle _)
          rw [htopN]
          exact Subgroup.map_top_of_surjective qN' (QuotientGroup.mk'_surjective _)
        have ha_mem : qN' a.1 ∈ ⁅Nbar, (⊤ : Subgroup (Gstar ⧸ ⁅N, N⁆))⁆ :=
          hNbar_comm.symm ▸ (⟨a.1, a.2, rfl⟩ : qN' a.1 ∈ Nbar)
        obtain ⟨u, hu⟩ := abelian_commutator_eq_commProd Nbar hNbar_ab (fun j => qN' (x i j))
          hNbar_sup (qN' a.1) ha_mem
        choose v hv_mem hv_eq using fun j : Fin m => (u j).2
        refine ⟨fun j => ⟨v j, hv_mem j⟩, ?_⟩
        rw [← QuotientGroup.ker_mk' ⁅N, N⁆, MonoidHom.mem_ker, map_mul, map_inv, map_commProd qN']
        have hveq : (fun j => qN' (v j)) = (fun j => (u j : Gstar ⧸ ⁅N, N⁆)) := funext hv_eq
        rw [hveq, hu, inv_mul_cancel]
      choose v hv using hv_ex
      -- Pigeonhole on i : Fin 3: two distinct indices s ≠ t have (a⁻¹ * φ(v s)) * (a⁻¹ * φ(v t))⁻¹ ∈ Pstar!
      have hpair_ex : ∃ s t : Fin 3, s ≠ t ∧
          ((a : Gstar)⁻¹ * commProd (fun j => (v s j : Gstar)) (x s)) *
          ((a : Gstar)⁻¹ * commProd (fun j => (v t j : Gstar)) (x t))⁻¹ ∈ Pstar := by
        let Psub : Subgroup (⁅N, N⁆ : Subgroup Gstar) := Pstar.subgroupOf ⁅N, N⁆
        haveI : Psub.Normal := by
          refine ⟨fun n hn g => ?_⟩
          have hN'Z : ⁅N, N⁆ ≤ Z := by
            have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
            rw [← hmap, hZ]; exact Subgroup.map_mono C.hA'B
          have h1 := commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator (hN'Z n.2) (Subgroup.mem_top g.1)))
          have heq : g * n * g⁻¹ = n := Subtype.ext (by
            calc (g : Gstar) * (n : Gstar) * (g : Gstar)⁻¹ = ((n : Gstar) * (g : Gstar)) * (g : Gstar)⁻¹ := by rw [h1]
              _ = n := by group)
          rw [heq]; exact hn
        let f : Fin 3 → (⁅N, N⁆ : Subgroup Gstar) ⧸ Psub := fun i =>
          QuotientGroup.mk ⟨(a : Gstar)⁻¹ * commProd (fun j => (v i j : Gstar)) (x i), hv i⟩
        have hnot_inj : ¬ Injective f := by
          intro hinj
          have h3 : 3 ≤ Nat.card ((⁅N, N⁆ : Subgroup Gstar) ⧸ Psub) := by
            have := Nat.card_le_card_of_injective f hinj
            rwa [Nat.card_fin] at this
          have hlagN := Subgroup.card_eq_card_quotient_mul_card_subgroup Psub
          have hcard_Psub : Nat.card Psub = Nat.card Pstar := by
            let eP : Psub ≃ Pstar :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun y => ⟨⟨y.1, hPstar_le y.2⟩, y.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr eP
          rw [hlagN, hcard_Psub] at hPstar_idx
          have hq_le2 : Nat.card ((⁅N, N⁆ : Subgroup Gstar) ⧸ Psub) ≤ 2 :=
            Nat.le_of_mul_le_mul_right hPstar_idx Nat.card_pos
          omega
        unfold Injective at hnot_inj
        push Not at hnot_inj
        obtain ⟨s, t, hfst, hne⟩ := hnot_inj
        refine ⟨s, t, hne, ?_⟩
        have hrel : ((a : Gstar)⁻¹ * commProd (fun j => (v s j : Gstar)) (x s))⁻¹ *
            ((a : Gstar)⁻¹ * commProd (fun j => (v t j : Gstar)) (x t)) ∈ Pstar :=
          (QuotientGroup.eq (s := Psub)).mp hfst
        have hinv := Pstar.inv_mem hrel
        have hN'Z : ⁅N, N⁆ ≤ Z := by
          have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
          rw [← hmap, hZ]; exact Subgroup.map_mono C.hA'B
        have hcomm := commutatorElement_eq_one_iff_mul_comm.mp
          (Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator (hN'Z (hv s))
            (Subgroup.mem_top (((a : Gstar)⁻¹ * commProd (fun j => (v t j : Gstar)) (x t))⁻¹))))
        have heq : (((a : Gstar)⁻¹ * commProd (fun j => (v s j : Gstar)) (x s))⁻¹ *
            ((a : Gstar)⁻¹ * commProd (fun j => (v t j : Gstar)) (x t)))⁻¹ =
            ((a : Gstar)⁻¹ * commProd (fun j => (v s j : Gstar)) (x s)) *
            ((a : Gstar)⁻¹ * commProd (fun j => (v t j : Gstar)) (x t))⁻¹ := by
          rw [mul_inv_rev, inv_inv, ← hcomm]
        rw [heq] at hinv
        exact hinv
      obtain ⟨s, t, hst_ne, hst_P⟩ := hpair_ex
      -- Helper: any element of N' is central in Gstar!
      have hN'Z : ⁅N, N⁆ ≤ Z := by
        have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
        rw [← hmap, hZ]; exact Subgroup.map_mono C.hA'B
      have hN'_cent : ∀ z ∈ ⁅N, N⁆, ∀ w : Gstar, z * w = w * z := fun z hz w =>
        commutatorElement_eq_one_iff_mul_comm.mp
          (Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator (hN'Z hz) (Subgroup.mem_top w)))
      -- Let j0 be the third index {s, t, j0} = {0, 1, 2}
      obtain ⟨j0, hj0s, hj0t⟩ := fin3_exists_third s t hst_ne
      let φv : Fin 3 → N := fun i =>
        ⟨commProd (fun k => (v i k : Gstar)) (x i), by
          dsimp [commProd]
          have : ∀ (n : ℕ) (f : Fin n → Gstar), (∀ k, f k ∈ N) → listProd f ∈ N := by
            intro n; induction n with
            | zero => intro _ _; exact N.one_mem
            | succ n ih =>
              intro f hf; rw [listProd_succ']
              exact N.mul_mem (ih _ fun k => hf k.castSucc) (hf (Fin.last n))
          apply this; intro k
          exact commutatorElement_mem_normal_left N (v i k).2 (x i k)⟩
      -- Compute (φv s * φv t)⁻¹ * κ ∈ Pstar!
      have hrem_P : ((φv s : Gstar) * (φv t : Gstar))⁻¹ * (κ : Gstar) ∈ Pstar := by
        set zs : Gstar := (a : Gstar)⁻¹ * (φv s : Gstar)
        set zt : Gstar := (a : Gstar)⁻¹ * (φv t : Gstar)
        have hzs : zs ∈ ⁅N, N⁆ := hv s
        have hzt : zt ∈ ⁅N, N⁆ := hv t
        have hzt_inv : zt⁻¹ = zt := by
          have h2 := hN'exp2 zt hzt
          rw [sq] at h2; exact eq_inv_of_mul_eq_one_right h2 |> Eq.symm
        have hprod_st : (φv s : Gstar) * (φv t : Gstar) = (a : Gstar) ^ 2 * (zs * zt⁻¹) := by
          have hs_eq : (φv s : Gstar) = (a : Gstar) * zs := by dsimp [zs]; group
          have ht_eq : (φv t : Gstar) = (a : Gstar) * zt := by dsimp [zt]; group
          rw [hs_eq, ht_eq, hzt_inv, sq]
          calc ((a : Gstar) * zs) * ((a : Gstar) * zt)
              = (a : Gstar) * (zs * (a : Gstar)) * zt := by group
            _ = (a : Gstar) * ((a : Gstar) * zs) * zt := by rw [hN'_cent zs hzs a.1]
            _ = ((a : Gstar) * (a : Gstar)) * (zs * zt) := by group
        rw [hprod_st]
        have heq : ((a : Gstar) ^ 2 * (zs * zt⁻¹))⁻¹ * (κ : Gstar) =
            (zs * zt⁻¹)⁻¹ * ((a : Gstar) ^ 2 * (κ : Gstar)⁻¹)⁻¹ := by
          have hκc := hN'_cent κ.1 κ.2 ((a : Gstar) ^ 2)⁻¹
          calc ((a : Gstar) ^ 2 * (zs * zt⁻¹))⁻¹ * (κ : Gstar)
              = (zs * zt⁻¹)⁻¹ * (((a : Gstar) ^ 2)⁻¹ * (κ : Gstar)) := by group
            _ = (zs * zt⁻¹)⁻¹ * ((κ : Gstar) * ((a : Gstar) ^ 2)⁻¹) := by rw [hκc]
            _ = (zs * zt⁻¹)⁻¹ * ((a : Gstar) ^ 2 * (κ : Gstar)⁻¹)⁻¹ := by group
        rw [heq]
        exact Pstar.mul_mem (Pstar.inv_mem hst_P) (Pstar.inv_mem ha_sq)
      let κj0 : N := ⟨((φv s : Gstar) * (φv t : Gstar))⁻¹ * (κ : Gstar),
        hZle (hN'Z (hPstar_le hrem_P))⟩
      let κs : Fin 3 → N := fun i => if i = j0 then κj0 else φv i
      refine ⟨κs, ?_, ?_⟩
      · -- Product κs 0 * κs 1 * κs 2 = κ (since φv s, φv t commute with each other and κj0 is central!)
        have hst_comm : (φv s : Gstar) * (φv t : Gstar) = (φv t : Gstar) * (φv s : Gstar) := by
          set zs : Gstar := (a : Gstar)⁻¹ * (φv s : Gstar)
          set zt : Gstar := (a : Gstar)⁻¹ * (φv t : Gstar)
          have hs_eq : (φv s : Gstar) = (a : Gstar) * zs := by dsimp [zs]; group
          have ht_eq : (φv t : Gstar) = (a : Gstar) * zt := by dsimp [zt]; group
          rw [hs_eq, ht_eq]
          calc ((a : Gstar) * zs) * ((a : Gstar) * zt)
              = (a : Gstar) * (zs * (a : Gstar)) * zt := by group
            _ = (a : Gstar) * ((a : Gstar) * zs) * zt := by rw [hN'_cent zs (hv s) a.1]
            _ = ((a : Gstar) * (a : Gstar)) * (zs * zt) := by group
            _ = ((a : Gstar) * (a : Gstar)) * (zt * zs) := by rw [hN'_cent zs (hv s) zt]
            _ = (a : Gstar) * ((a : Gstar) * zt) * zs := by group
            _ = (a : Gstar) * (zt * (a : Gstar)) * zs := by rw [← hN'_cent zt (hv t) a.1]
            _ = ((a : Gstar) * zt) * ((a : Gstar) * zs) := by group
        have hj0_cent : ∀ w : Gstar, (κj0 : Gstar) * w = w * (κj0 : Gstar) :=
          hN'_cent κj0.1 (hPstar_le hrem_P)
        have hdone : (φv s : Gstar) * (φv t : Gstar) * (κj0 : Gstar) = (κ : Gstar) := by
          change (φv s : Gstar) * (φv t : Gstar) * (((φv s : Gstar) * (φv t : Gstar))⁻¹ * (κ : Gstar)) = _
          group
        have hks_s : (κs s : Gstar) = (φv s : Gstar) := by simp [κs, hj0s.symm]
        have hks_t : (κs t : Gstar) = (φv t : Gstar) := by simp [κs, hj0t.symm]
        have hks_j0 : (κs j0 : Gstar) = (κj0 : Gstar) := by simp [κs]
        rw [prod3_of_distinct (fun i => (κs i : Gstar)) s t j0 hst_ne hj0s hj0t
          (by rw [hks_s, hks_t]; exact hst_comm) (by rw [hks_j0]; exact hj0_cent),
          hks_s, hks_t, hks_j0, hdone]
      · -- Fiber bounds for all i : Fin 3!
        intro i
        by_cases hi : i = j0
        · subst hi
          simp only [κs, ↓reduceIte]
          obtain ⟨t0, ht0P0, ht0_eq⟩ := hrem_P
          have ht0Pi : t0 ∈ P i := by
            fin_cases i
            · exact ht0P0
            · exact hP01 ▸ ht0P0
            · exact hP12 ▸ hP01 ▸ ht0P0
          have hfib := hP_fib i t0 ht0Pi
          have hres := hfiber_from_K i 1 t0 hfib
          have h1 : commProd (fun j => (πA ((1 : Fin m → C.A) j) : Gstar)) (x i) = 1 := by
            dsimp [commProd]
            simp only [Pi.one_apply, map_one, Subgroup.coe_one]
            have : ∀ (n : ℕ) (y : Fin n → Gstar), listProd (fun j => ⁅(1 : Gstar), y j⁆) = 1 := by
              intro n; induction n with
              | zero => intro _; rfl
              | succ n ih => intro y; rw [listProd_succ', ih, commutatorElement_one_left, mul_one]
            exact this m (x i)
          rw [h1, mul_one, ht0_eq] at hres
          exact hres
        · simp only [κs, hi, ↓reduceIte]
          -- Lift v i : Fin m → N to z : Fin m → C.A!
          choose z hz using fun j : Fin m => hπA_surj (v i j)
          -- Bound fiber of f_i^z = Φ i + α i z over 0 : K!
          have hfib0 : Nat.card (U i) ≤ Nat.card K ^ 2 * ({u : U i | Φ i u + α i z u = 0} : Set (U i)).ncard := by
            by_cases hfz : ∃ u : U i, Φ i u + α i z u ≠ 0
            · obtain ⟨Pz, _, _, _, hPz_fib⟩ := quad_linear_char2 h2K (Φ i) (BU i) (α i z)
                (hΦ_smul i) (hΦ_add i) (hBU_symm i) hfz
              exact hPz_fib 0 Pz.zero_mem
            · push Not at hfz
              have huniv : ({u : U i | Φ i u + α i z u = 0} : Set (U i)) = Set.univ := by
                ext u; simp [hfz u]
              rw [huniv, Set.ncard_univ]
              exact Nat.le_mul_of_pos_left _ (pow_pos Nat.card_pos 2)
          have hres := hfiber_from_K i z 0 hfib0
          rw [hπ_eK_zero, one_mul] at hres
          have hzeq : (fun j => (πA (z j) : Gstar)) = (fun j => (v i j : Gstar)) := by
            funext j; rw [hz j]
          rw [hzeq] at hres
          exact hres
    · -- Subcase 2.1: P t ≠ P l for some pair -> P 0 + P 1 + P 2 = K!
      have hne_pair : P 0 ≠ P 1 ∨ P 1 ≠ P 2 := by tauto
      obtain ⟨tκ, htκ⟩ := hπ_eK_surj κ
      have hsum3 : ∃ t0 t1 t2 : K, t0 ∈ P 0 ∧ t1 ∈ P 1 ∧ t2 ∈ P 2 ∧ t0 + t1 + t2 = tκ := by
        rcases hne_pair with h01 | h12
        · have htop : P 0 ⊔ P 1 = ⊤ := hsup_top 0 1 h01
          have hmem : tκ ∈ P 0 ⊔ P 1 := htop ▸ AddSubgroup.mem_top tκ
          obtain ⟨t0, ht0, t1, ht1, hsum⟩ := AddSubgroup.mem_sup.mp hmem
          exact ⟨t0, t1, 0, ht0, ht1, (P 2).zero_mem, by rw [hsum, add_zero]⟩
        · have htop : P 1 ⊔ P 2 = ⊤ := hsup_top 1 2 h12
          have hmem : tκ ∈ P 1 ⊔ P 2 := htop ▸ AddSubgroup.mem_top tκ
          obtain ⟨t1, ht1, t2, ht2, hsum⟩ := AddSubgroup.mem_sup.mp hmem
          exact ⟨0, t1, t2, (P 0).zero_mem, ht1, ht2, by rw [zero_add, hsum]⟩
      obtain ⟨t0, t1, t2, ht0, ht1, ht2, hsum⟩ := hsum3
      let ts : Fin 3 → K := ![t0, t1, t2]
      refine ⟨fun i => ⟨π (eK (ts i) : Ghat), hZle (by
        have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
        have hN'Z : ⁅N, N⁆ ≤ Z := by rw [← hmap, hZ]; exact Subgroup.map_mono C.hA'B
        exact hN'Z (hπ_eK_mem (ts i)))⟩, ?_, ?_⟩
      · change π (eK t0 : Ghat) * π (eK t1 : Ghat) * π (eK t2 : Ghat) = κ.1
        rw [← hπ_eK_add, ← hπ_eK_add, hsum, htκ]
      · intro i
        have hti : ts i ∈ P i := by fin_cases i <;> assumption
        have hres := hfiber_from_K i 1 (ts i) (hP_fib i (ts i) hti)
        have h1 : commProd (fun j => (πA ((1 : Fin m → C.A) j) : Gstar)) (x i) = 1 := by
          dsimp [commProd]
          simp only [Pi.one_apply, map_one, Subgroup.coe_one]
          have : ∀ (n : ℕ) (y : Fin n → Gstar), listProd (fun j => ⁅(1 : Gstar), y j⁆) = 1 := by
            intro n; induction n with
            | zero => intro _; rfl
            | succ n ih => intro y; rw [listProd_succ', ih, commutatorElement_one_left, mul_one]
          exact this m (x i)
        rw [h1, mul_one] at hres
        exact hres
  · -- Case 1: odd characteristic (p ≠ 2): pigeonhole on f_2, then quad_linear_odd_two on f_0 + f_1!
    have h2K : (2 : K) ≠ 0 := (hcharK 1).2 hp2
    -- Step 1: Pigeonhole on f_2 : U 2 → K gives t2 : K with |U 2| ≤ |K| * |f_2⁻¹(t2)| ≤ |K|^2 * |f_2⁻¹(t2)|!
    have ht2_ex : ∃ t2 : K,
        Nat.card (U 2) ≤ Nat.card K ^ 2 * ({u : U 2 | Φ 2 u + α 2 1 u = t2} : Set (U 2)).ncard := by
      letI : Fintype K := Fintype.ofFinite K
      letI : Fintype (U 2) := Fintype.ofFinite (U 2)
      let f2 : U 2 → K := fun u => Φ 2 u + α 2 1 u
      have hsum : ∑ t : K, ({u : U 2 | f2 u = t} : Set (U 2)).ncard = Nat.card (U 2) := by
        rw [Nat.card_eq_fintype_card]
        have hfib_eq : ∀ t : K, ({u : U 2 | f2 u = t} : Set (U 2)).ncard =
            (Finset.univ.filter fun u : U 2 => f2 u = t).card := fun t => by
          rw [Set.ncard_eq_toFinset_card']
          congr 1; ext u; simp
        simp_rw [hfib_eq]
        exact (Finset.card_eq_sum_card_fiberwise fun u _ => Finset.mem_univ (f2 u)).symm
      obtain ⟨t2, _, ht2_max⟩ := Finset.exists_max_image (Finset.univ : Finset K)
        (fun t => ({u : U 2 | f2 u = t} : Set (U 2)).ncard) Finset.univ_nonempty
      refine ⟨t2, ?_⟩
      have hle1 : Nat.card (U 2) ≤ Nat.card K * ({u : U 2 | f2 u = t2} : Set (U 2)).ncard := by
        rw [← hsum]
        calc ∑ t : K, ({u : U 2 | f2 u = t} : Set (U 2)).ncard
            ≤ ∑ _t : K, ({u : U 2 | f2 u = t2} : Set (U 2)).ncard :=
              Finset.sum_le_sum fun t _ => ht2_max t (Finset.mem_univ t)
          _ = Nat.card K * ({u : U 2 | f2 u = t2} : Set (U 2)).ncard := by
              simp [Nat.card_eq_fintype_card]
      calc Nat.card (U 2) ≤ Nat.card K * ({u : U 2 | f2 u = t2} : Set (U 2)).ncard := hle1
        _ ≤ (Nat.card K * Nat.card K) * ({u : U 2 | f2 u = t2} : Set (U 2)).ncard :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.card_pos)
        _ = Nat.card K ^ 2 * ({u : U 2 | f2 u = t2} : Set (U 2)).ncard := by rw [sq]
    obtain ⟨t2, ht2_fib⟩ := ht2_ex
    obtain ⟨tκ, htκ⟩ := hπ_eK_surj κ
    -- Step 2: Apply quad_linear_odd_two to (Φ 0, α 0 1) and (Φ 1, α 1 1) with target tκ - t2!
    obtain ⟨t0, t1, hsum01, ht0_fib, ht1_fib⟩ :=
      quad_linear_odd_two h2K
        (Φ 0) (BU 0) (α 0 1) (hΦ_smul 0) (hΦ_add 0) (hBU_symm 0) (hf_ne 0)
        (Φ 1) (BU 1) (α 1 1) (hΦ_smul 1) (hΦ_add 1) (hBU_symm 1) (hf_ne 1)
        (tκ - t2)
    let ts : Fin 3 → K := ![t0, t1, t2]
    refine ⟨fun i => ⟨π (eK (ts i) : Ghat), hZle (by
      have hmap : (⁅C.A, C.A⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, ← hN]
      have hN'Z : ⁅N, N⁆ ≤ Z := by rw [← hmap, hZ]; exact Subgroup.map_mono C.hA'B
      exact hN'Z (hπ_eK_mem (ts i)))⟩, ?_, ?_⟩
    · change π (eK t0 : Ghat) * π (eK t1 : Ghat) * π (eK t2 : Ghat) = κ.1
      rw [← hπ_eK_add, ← hπ_eK_add, hsum01, sub_add_cancel, htκ]
    · intro i
      have hfib_i : Nat.card (U i) ≤ Nat.card K ^ 2 * ({u : U i | Φ i u + α i 1 u = ts i} : Set (U i)).ncard := by
        fin_cases i
        · exact ht0_fib
        · exact ht1_fib
        · exact ht2_fib
      have hres := hfiber_from_K i 1 (ts i) hfib_i
      have h1 : commProd (fun j => (πA ((1 : Fin m → C.A) j) : Gstar)) (x i) = 1 := by
        dsimp [commProd]
        simp only [Pi.one_apply, map_one, Subgroup.coe_one]
        have : ∀ (n : ℕ) (y : Fin n → Gstar), listProd (fun j => ⁅(1 : Gstar), y j⁆) = 1 := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro y; rw [listProd_succ', ih, commutatorElement_one_left, mul_one]
        exact this m (x i)
      rw [h1, mul_one] at hres
      exact hres

/-! ### Nikolov-Segal (Annals 2007) Proposition 7.1 (`sol-eqns`, Cases 1, 2, 3) -/

private lemma finite_commutator_of_finite_quotient {Ghat : Type u} [Group Ghat]
    {p : ℕ} (hp_prime : p.Prime)
    (Ahat Bhat : Subgroup Ghat) [Ahat.Normal] [Bhat.Normal]
    (hBleA : Bhat ≤ Ahat) (hA'leB : ⁅Ahat, Ahat⁆ ≤ Bhat) (hBA_bot : ⁅Bhat, Ahat⁆ = ⊥)
    (hGbar_fin : Finite (Ghat ⧸ Bhat))
    (hA'exp : ∀ z : (⁅Ahat, Ahat⁆ : Subgroup Ghat), z ^ p = 1) :
    Finite (⁅Ahat, Ahat⁆ : Subgroup Ghat) := by
  classical
  let Mhat := Ahat ⧸ Bhat.subgroupOf Ahat
  have hMhat_fin : Finite Mhat := by
    let emb : Mhat → Ghat ⧸ Bhat :=
      QuotientGroup.lift (Bhat.subgroupOf Ahat) ((QuotientGroup.mk' Bhat).comp Ahat.subtype)
        fun a ha => by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
          exact ha
    have hemb_inj : Injective emb := fun x y hxy => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      rw [QuotientGroup.eq]
      exact (QuotientGroup.eq (s := Bhat)).mp hxy
    exact Finite.of_injective emb hemb_inj
  haveI := hMhat_fin
  haveI : Fintype (Mhat × Mhat) := Fintype.ofFinite _
  choose sec hsec using fun m : Mhat => QuotientGroup.mk_surjective m
  letI : CommGroup (⁅Ahat, Ahat⁆ : Subgroup Ghat) :=
    { (inferInstance : Group (⁅Ahat, Ahat⁆ : Subgroup Ghat)) with
      mul_comm := fun u v => Subtype.ext (by
        apply commutatorElement_eq_one_iff_mul_comm.mp
        exact Subgroup.mem_bot.mp (hBA_bot ▸ Subgroup.commutator_mem_commutator
          (hA'leB u.2) (hBleA (hA'leB v.2)))) }
  let gen : Mhat × Mhat → (⁅Ahat, Ahat⁆ : Subgroup Ghat) := fun r =>
    ⟨⁅(sec r.1 : Ghat), (sec r.2 : Ghat)⁆,
      Subgroup.commutator_mem_commutator (sec r.1).2 (sec r.2).2⟩
  have hgen_pow_p : ∀ r : Mhat × Mhat, gen r ^ p = 1 := fun r => hA'exp (gen r)
  let Φ : (Mhat × Mhat → Fin p) → (⁅Ahat, Ahat⁆ : Subgroup Ghat) :=
    fun f => ∏ r : Mhat × Mhat, gen r ^ (f r).1
  let H : Subgroup Ghat :=
    { carrier := {x | ∃ hx : x ∈ ⁅Ahat, Ahat⁆, ⟨x, hx⟩ ∈ Set.range Φ}
      one_mem' := ⟨Subgroup.one_mem _, fun _ => ⟨0, hp_prime.pos⟩, by
        simp only [Φ, pow_zero, Finset.prod_const_one]; rfl⟩
      mul_mem' := by
        rintro x y ⟨hx, f, hf⟩ ⟨hy, g, hg⟩
        refine ⟨Subgroup.mul_mem _ hx hy,
          fun r => ⟨((f r).1 + (g r).1) % p, Nat.mod_lt _ hp_prime.pos⟩, ?_⟩
        apply Subtype.ext
        have hprod : Φ (fun r => ⟨((f r).1 + (g r).1) % p, Nat.mod_lt _ hp_prime.pos⟩) =
            Φ f * Φ g := by
          dsimp only [Φ]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← pow_add]
          conv_rhs => rw [← Nat.div_add_mod ((f r).1 + (g r).1) p]
          rw [pow_add, pow_mul, hgen_pow_p, one_pow, one_mul]
        rw [hprod, hf, hg]; rfl
      inv_mem' := by
        rintro x ⟨hx, f, hf⟩
        refine ⟨Subgroup.inv_mem _ hx,
          fun r => ⟨(p - (f r).1) % p, Nat.mod_lt _ hp_prime.pos⟩, ?_⟩
        apply Subtype.ext
        have hprod : Φ (fun r => ⟨(p - (f r).1) % p, Nat.mod_lt _ hp_prime.pos⟩) * Φ f = 1 := by
          dsimp only [Φ]
          rw [← Finset.prod_mul_distrib]
          have h1 : ∀ r : Mhat × Mhat, gen r ^ ((p - (f r).1) % p) * gen r ^ (f r).1 = 1 := fun r => by
            rw [← pow_add]
            by_cases h0 : (f r).1 = 0
            · simp only [h0, Nat.sub_zero, Nat.mod_self, add_zero, pow_zero]
            · have hlt : p - (f r).1 < p := Nat.sub_lt hp_prime.pos (Nat.pos_of_ne_zero h0)
              rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (le_of_lt (f r).2), hgen_pow_p]
          simp only [h1, Finset.prod_const_one]
        have hinv : Φ (fun r => ⟨(p - (f r).1) % p, Nat.mod_lt _ hp_prime.pos⟩) = (Φ f)⁻¹ :=
          eq_inv_of_mul_eq_one_left hprod
        rw [hinv, hf]; rfl }
  have hA'_le_H : ⁅Ahat, Ahat⁆ ≤ H := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have hBA_comm : ∀ z ∈ Bhat, ∀ w ∈ Ahat, z * w = w * z := fun z hz w hw =>
      commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (hBA_bot ▸ Subgroup.commutator_mem_commutator hz hw))
    let r0 : Mhat × Mhat := (QuotientGroup.mk ⟨a, ha⟩, QuotientGroup.mk ⟨b, hb⟩)
    have ha_eq : a = (sec r0.1 : Ghat) * ((sec r0.1 : Ghat)⁻¹ * a) := by group
    have hb_eq : b = (sec r0.2 : Ghat) * ((sec r0.2 : Ghat)⁻¹ * b) := by group
    have hza : (sec r0.1 : Ghat)⁻¹ * a ∈ Bhat :=
      (QuotientGroup.eq (s := Bhat.subgroupOf Ahat)).mp (hsec r0.1)
    have hzb : (sec r0.2 : Ghat)⁻¹ * b ∈ Bhat :=
      (QuotientGroup.eq (s := Bhat.subgroupOf Ahat)).mp (hsec r0.2)
    have hcomm_eq : ⁅a, b⁆ = ⁅(sec r0.1 : Ghat), (sec r0.2 : Ghat)⁆ := by
      set x0 : Ghat := (sec r0.1).1; set y0 : Ghat := (sec r0.2).1
      set za : Ghat := x0⁻¹ * a; set zb : Ghat := y0⁻¹ * b
      have h1 : za * y0 = y0 * za := hBA_comm za hza y0 (sec r0.2).2
      have h2 : za * zb = zb * za := hBA_comm za hza zb (hBleA hzb)
      have h3 : zb * x0⁻¹ = x0⁻¹ * zb := hBA_comm zb hzb x0⁻¹ (Ahat.inv_mem (sec r0.1).2)
      rw [ha_eq, hb_eq]
      simp only [commutatorElement_def]
      calc (x0 * za) * (y0 * zb) * (x0 * za)⁻¹ * (y0 * zb)⁻¹
          = x0 * (za * y0) * zb * (za⁻¹ * x0⁻¹) * (zb⁻¹ * y0⁻¹) := by group
        _ = x0 * (y0 * za) * zb * (za⁻¹ * x0⁻¹) * (zb⁻¹ * y0⁻¹) := by rw [h1]
        _ = x0 * y0 * (za * zb) * za⁻¹ * x0⁻¹ * zb⁻¹ * y0⁻¹ := by group
        _ = x0 * y0 * (zb * za) * za⁻¹ * x0⁻¹ * zb⁻¹ * y0⁻¹ := by rw [h2]
        _ = x0 * y0 * (zb * x0⁻¹) * zb⁻¹ * y0⁻¹ := by group
        _ = x0 * y0 * (x0⁻¹ * zb) * zb⁻¹ * y0⁻¹ := by rw [h3]
        _ = x0 * y0 * x0⁻¹ * y0⁻¹ := by group
    refine ⟨Subgroup.commutator_mem_commutator ha hb,
      fun r => if r = r0 then ⟨1, hp_prime.one_lt⟩ else ⟨0, hp_prime.pos⟩, ?_⟩
    apply Subtype.ext
    dsimp only [Φ]
    rw [Finset.prod_eq_single r0]
    · simp only [↓reduceIte, pow_one]; exact hcomm_eq.symm
    · intro r _ hr; simp only [hr, ↓reduceIte, pow_zero]
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hΦ_surj : Surjective Φ := fun z => (hA'_le_H z.2).2
  exact Finite.of_surjective Φ hΦ_surj

private lemma prop_7_1_case3 {G : Type u} [Group G] [Finite G]
    (d m : ℕ) (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (N Z : Subgroup G) [N.Normal] [Z.Normal]
    (hZle : Z < N)
    (hNcomm : ⁅N, (⊤ : Subgroup G)⁆ = N)
    (hZmax : ∀ K : Subgroup G, K.Normal → K < N → K ≤ Z)
    (hZcent : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    (hN'leZ : ⁅N, N⁆ ≤ Z)
    (K : Subgroup G) (hKN' : K = ⁅N, N⁆)
    (x : Fin 3 → Fin m → G)
    (hx : ∀ i : Fin 3, K ⊔ Subgroup.closure (Set.range (x i)) = ⊤)
    (κ : K)
    {p : ℕ} (hp_prime : p.Prime) [Fact p.Prime]
    (hMexp : ∀ a : N, a ^ p ∈ Z.subgroupOf N)
    (hN'_exp_p : ∀ x ∈ ⁅N, N⁆, x ^ p = 1)
    (hp_eq2_props : p = 2 →
      (∀ x ∈ N, x ^ 2 ∈ ⁅N, N⁆) ∧ ⁅N, N⁆ ≤ Subgroup.closure {y : G | ∃ x ∈ N, y = x ^ 2})
    (hN'_gt2 : 2 < Nat.card (⁅N, N⁆ : Subgroup G)) :
    ∃ κs : Fin 3 → N,
      (κs 0 : G) * (κs 1 : G) * (κs 2 : G) = (κ : G) ∧
      ∀ i : Fin 3,
        Nat.card N ^ m ≤
          ({a : Fin m → N | commProd (fun j => (a j : G)) (x i) = (κs i : G)} : Set _).ncard *
            Nat.card (N ⧸ Z.subgroupOf N) ^ (d + 1) := by
  classical
  obtain ⟨Ghat, hGrpHat, π, Ahat, Bhat, hAn, hBn, hπ_surj, hker_le_B,
    hAmap, hBmap, hBleA, hA'leB, hBA_bot, hA'G_bot, hA'exp, huniv⟩ :=
    exists_universal_cover N Z hZle.le hN'leZ hZcent hMexp
  letI := hGrpHat
  letI := hAn
  letI := hBn
  have hGbar_fin : Finite (Ghat ⧸ Bhat) := by
    let q : Ghat ⧸ Bhat → G ⧸ Z :=
      QuotientGroup.lift Bhat ((QuotientGroup.mk' Z).comp π) fun b hb => by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact hBmap ▸ ⟨b, hb, rfl⟩
    have hq_inj : Injective q := by
      intro x y hxy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      rw [QuotientGroup.eq]
      have h1 : π (x⁻¹ * y) ∈ Z := by
        have := QuotientGroup.eq.mp hxy
        simpa [map_mul, map_inv] using this
      have h2 : π (x⁻¹ * y) ∈ Bhat.map π := hBmap.symm ▸ h1
      obtain ⟨b, hb, hπb⟩ := h2
      have hd : b⁻¹ * (x⁻¹ * y) ∈ Bhat := hker_le_B (by rw [MonoidHom.mem_ker, map_mul, map_inv, hπb, inv_mul_cancel])
      have heq : x⁻¹ * y = b * (b⁻¹ * (x⁻¹ * y)) := by group
      rw [heq]; exact Bhat.mul_mem hb hd
    exact Finite.of_injective q hq_inj
  have hM_exp_hat : ∀ a : Ahat, a ^ p ∈ Bhat.subgroupOf Ahat := by
    intro a
    change a.1 ^ p ∈ Bhat
    have hπa : π a.1 ∈ N := hAmap ▸ ⟨a.1, a.2, rfl⟩
    have hpZ : π (a.1 ^ p) ∈ Z := by rw [map_pow]; exact hMexp ⟨π a.1, hπa⟩
    obtain ⟨b, hb, hπb⟩ := (hBmap.symm ▸ hpZ : π (a.1 ^ p) ∈ Bhat.map π)
    have hd : b⁻¹ * a.1 ^ p ∈ Bhat := hker_le_B (by rw [MonoidHom.mem_ker, map_mul, map_inv, hπb, inv_mul_cancel])
    have heq : a.1 ^ p = b * (b⁻¹ * a.1 ^ p) := by group
    rw [heq]; exact Bhat.mul_mem hb hd
  have hM_nontriv_hat : Bhat < Ahat := lt_of_le_of_ne hBleA fun heq =>
    hZle.ne (by rw [← hBmap, heq, hAmap])
  have hM_simple_hat : ∀ L : Subgroup Ghat, L.Normal → Bhat ≤ L → L ≤ Ahat → L = Bhat ∨ L = Ahat := by
    intro L hLn hBL hLA
    have hLmap_n : (L.map π).Normal := ⟨by
      rintro _ ⟨w, hw, rfl⟩ y
      obtain ⟨x0, rfl⟩ := hπ_surj y
      exact ⟨x0 * w * x0⁻¹, hLn.conj_mem w hw x0, by simp [map_mul, map_inv]⟩⟩
    have hLleN : L.map π ≤ N := hAmap ▸ Subgroup.map_mono hLA
    by_cases heq : L.map π = N
    · right
      apply le_antisymm hLA
      intro a ha
      have hmem : π a ∈ L.map π := heq.symm ▸ hAmap ▸ ⟨a, ha, rfl⟩
      obtain ⟨l, hl, hπl⟩ := hmem
      have hd : l⁻¹ * a ∈ L := hBL (hker_le_B (by rw [MonoidHom.mem_ker, map_mul, map_inv, hπl, inv_mul_cancel]))
      have ha_eq : a = l * (l⁻¹ * a) := by group
      rw [ha_eq]; exact L.mul_mem hl hd
    · left
      have hLleZ : L.map π ≤ Z := hZmax (L.map π) hLmap_n (lt_of_le_of_ne hLleN heq)
      apply le_antisymm _ hBL
      intro l hl
      have hmem : π l ∈ Bhat.map π := hBmap.symm ▸ hLleZ ⟨l, hl, rfl⟩
      obtain ⟨b, hb, hπb⟩ := hmem
      have hd : b⁻¹ * l ∈ Bhat := hker_le_B (by rw [MonoidHom.mem_ker, map_mul, map_inv, hπb, inv_mul_cancel])
      have hl_eq : l = b * (b⁻¹ * l) := by group
      rw [hl_eq]; exact Bhat.mul_mem hb hd
  have hM_nontriv_act_hat : ∃ a : Ahat, ∃ y : Ghat, y⁻¹ * (a : Ghat) * y * (a : Ghat)⁻¹ ∉ Bhat := by
    by_contra hall; push Not at hall
    have hcommZ : ⁅N, (⊤ : Subgroup G)⁆ ≤ Z := by
      rw [Subgroup.commutator_le]
      intro n hn y _
      obtain ⟨a, ha, rfl⟩ := (hAmap.symm ▸ hn : n ∈ Ahat.map π)
      obtain ⟨w, rfl⟩ := hπ_surj y
      have hmem := hall ⟨a, ha⟩ w⁻¹
      have h1 : π (w⁻¹⁻¹ * a * w⁻¹ * a⁻¹) ∈ Z := hBmap ▸ ⟨_, hmem, rfl⟩
      have h2 := Z.inv_mem h1
      have heq : (π (w⁻¹⁻¹ * a * w⁻¹ * a⁻¹))⁻¹ = ⁅π a, π w⁆ := by
        simp only [inv_inv, map_mul, map_inv, commutatorElement_def]; group
      rw [heq] at h2; exact h2
    rw [hNcomm] at hcommZ
    exact not_le_of_gt hZle hcommZ
  haveI : Finite (⁅Ahat, Ahat⁆ : Subgroup Ghat) :=
    finite_commutator_of_finite_quotient hp_prime Ahat Bhat hBleA hA'leB hBA_bot hGbar_fin hA'exp
  haveI : Finite ((⁅Ahat, Ahat⁆ : Subgroup Ghat) ⧸
      ((⁅Bhat, (⊤ : Subgroup Ghat)⁆).subgroupOf ⁅Ahat, Ahat⁆)) :=
    Finite.of_surjective _ QuotientGroup.mk_surjective
  have hA'_gt2_hat : 2 < Nat.card ((⁅Ahat, Ahat⁆ : Subgroup Ghat) ⧸
      ((⁅Bhat, (⊤ : Subgroup Ghat)⁆).subgroupOf ⁅Ahat, Ahat⁆)) := by
    let q : ((⁅Ahat, Ahat⁆ : Subgroup Ghat) ⧸ ((⁅Bhat, (⊤ : Subgroup Ghat)⁆).subgroupOf ⁅Ahat, Ahat⁆)) →
        (⁅N, N⁆ : Subgroup G) :=
      QuotientGroup.lift _
        { toFun := fun z => ⟨π z.1, by
            have hmap : (⁅Ahat, Ahat⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, hAmap]
            exact hmap ▸ ⟨z.1, z.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
        fun z hz => by
          rw [MonoidHom.mem_ker]; apply Subtype.ext
          have hmap : (⁅Bhat, (⊤ : Subgroup Ghat)⁆).map π = ⁅Z, (⊤ : Subgroup G)⁆ := by
            rw [Subgroup.map_commutator, hBmap, Subgroup.map_top_of_surjective π hπ_surj]
          have hmem : π z.1 ∈ ⁅Z, (⊤ : Subgroup G)⁆ := hmap ▸ ⟨z.1, hz, rfl⟩
          exact Subgroup.mem_bot.mp (hZcent ▸ hmem)
    have hq_surj : Surjective q := by
      intro y
      have hmap : (⁅Ahat, Ahat⁆).map π = ⁅N, N⁆ := by rw [Subgroup.map_commutator, hAmap]
      obtain ⟨w, hw, hπw⟩ := (hmap.symm ▸ y.2 : y.1 ∈ (⁅Ahat, Ahat⁆).map π)
      exact ⟨QuotientGroup.mk ⟨w, hw⟩, Subtype.ext hπw⟩
    exact lt_of_lt_of_le hN'_gt2 (Nat.card_le_card_of_surjective q hq_surj)
  let C : CoverData Ghat p :=
    { A := Ahat, B := Bhat, hAn := hAn, hBn := hBn, hBA_le := hBleA, hA'B := hA'leB,
      hBA_bot := hBA_bot, hA'G_bot := hA'G_bot, hGbar_fin := hGbar_fin,
      hM_exp := hM_exp_hat, hA'_exp := hA'exp, hM_nontriv := hM_nontriv_hat,
      hM_simple := hM_simple_hat, hM_nontriv_act := hM_nontriv_act_hat,
      hA'_gt2 := hA'_gt2_hat, huniv := huniv }
  have hxZ : ∀ i : Fin 3, Z ⊔ Subgroup.closure (Set.range (x i)) = ⊤ := fun i =>
    top_unique (hx i ▸ sup_le_sup_right (hKN' ▸ hN'leZ) _)
  have hp2_ex : (2 : ZMod p) = 0 →
      ⁅N, (⊤ : Subgroup G)⁆ = N ∧
      Subgroup.closure {y : G | ∃ a : N, (a : G) ^ 2 = y} = ⁅N, N⁆ ∧
      ∀ z ∈ ⁅N, N⁆, z ^ 2 = 1 := by
    intro hp2
    have hp_eq2 : p = 2 := by
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hp2)
      exact (Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp_prime.ne_one
    subst hp_eq2
    refine ⟨hNcomm, ?_, fun z hz => hN'_exp_p z hz⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      exact (hp_eq2_props rfl).1 a.1 a.2
    · have hset : {y : G | ∃ x ∈ N, y = x ^ 2} = {y : G | ∃ a : N, (a : G) ^ 2 = y} := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩
      rw [← hset]
      exact (hp_eq2_props rfl).2
  exact prop_6_2 C π hπ_surj hker_le_B N Z hAmap.symm hBmap.symm hZcent hp2_ex
    d m g hg x hxZ ⟨κ.1, hKN' ▸ κ.2⟩

/-- Nikolov-Segal Proposition 7.1 (`sol-eqns`):
Let `G` be a finite `d`-generated group, `N` a soluble quasi-minimal normal subgroup of `G`
with unique maximal proper `G`-normal subgroup `Z < N` satisfying `[Z, G] = 1`.
Let `K = N` if `N` is abelian, and `K = [N, N]` otherwise.
For any 3 tuples `x i : Fin m → G` generating `G` modulo `K` and any `κ ∈ K`,
there exist `κs : Fin 3 → N` with `κs 0 * κs 1 * κs 2 = κ` and
`|N|^m ≤ |φ_i⁻¹(κs i)| * |N/Z|^(d+1)` for `i = 0, 1, 2`. -/
theorem prop_7_1 {G : Type u} [Group G] [Finite G]
    (d m : ℕ) (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (N Z : Subgroup G) [N.Normal] [Z.Normal]
    (hZle : Z < N)
    (hNcomm : ⁅N, (⊤ : Subgroup G)⁆ = N)
    (hZmax : ∀ K : Subgroup G, K.Normal → K < N → K ≤ Z)
    (hZcent : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    (hchief : ∀ K : Subgroup G, K.Normal → Z ≤ K → K ≤ N → K = Z ∨ K = N)
    (hN'leZ : ⁅N, N⁆ ≤ Z)
    (K : Subgroup G) (hK : (⁅N, N⁆ = ⊥ → K = N) ∧ (⁅N, N⁆ ≠ ⊥ → K = ⁅N, N⁆))
    (x : Fin 3 → Fin m → G)
    (hx : ∀ i : Fin 3, K ⊔ Subgroup.closure (Set.range (x i)) = ⊤)
    (κ : K) :
    ∃ κs : Fin 3 → N,
      (κs 0 : G) * (κs 1 : G) * (κs 2 : G) = (κ : G) ∧
      ∀ i : Fin 3,
        Nat.card N ^ m ≤
          ({a : Fin m → N | commProd (fun j => (a j : G)) (x i) = (κs i : G)} : Set _).ncard *
            Nat.card (N ⧸ Z.subgroupOf N) ^ (d + 1) := by
  classical
  let ZA : Subgroup N := Z.subgroupOf N
  haveI : ZA.Normal := Subgroup.normal_subgroupOf
  let M := N ⧸ ZA
  -- Obtain prime p and exponent properties from Part 1 (quasiminimal_exponent)!
  obtain ⟨p, hp_prime, hMexp_raw, hN'_exp_p, _, hp_eq2_props⟩ :=
    quasiminimal_exponent N Z hZle hNcomm hZcent hchief hN'leZ
  have hMexp : ∀ a : N, a ^ p ∈ ZA := fun a => hMexp_raw a.1 a.2
  haveI : Fact p.Prime := ⟨hp_prime⟩
  by_cases hNab : ⁅N, N⁆ = ⊥
  · -- Case 1: N = K is abelian!
    have hKN : K = N := hK.1 hNab
    have hNleMd : Nat.card N ≤ Nat.card M ^ d :=
      card_abelian_image_le d g hg N Z hZle.le hNab hNcomm hZcent
    -- Take κs = ![κ, 1, 1]
    let κN : N := ⟨κ.1, hKN ▸ κ.2⟩
    let κs : Fin 3 → N := ![κN, 1, 1]
    refine ⟨κs, by change (κ : G) * 1 * 1 = (κ : G); group, fun i => ?_⟩
    -- Since N is abelian, φ_i : (Fin m → N) →* N is a surjective homomorphism!
    let φ : (Fin m → N) →* N :=
      { toFun := fun a => ⟨commProd (fun j => (a j : G)) (x i), by
          dsimp [commProd]
          have : ∀ (k : ℕ) (f : Fin k → G), (∀ j, f j ∈ N) → listProd f ∈ N := by
            intro k; induction k with
            | zero => intro _ _; exact N.one_mem
            | succ k ih =>
              intro f hf; rw [listProd_succ']
              exact N.mul_mem (ih _ fun j => hf j.castSucc) (hf (Fin.last k))
          apply this; intro j
          exact commutatorElement_mem_normal_left N (a j).2 (x i j)⟩
        map_one' := Subtype.ext (by
          dsimp [commProd]
          have : ∀ (k : ℕ) (y : Fin k → G), listProd (fun j => ⁅(1 : G), y j⁆) = 1 := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ih => intro y; rw [listProd_succ', ih, commutatorElement_one_left, mul_one]
          exact this m (x i))
        map_mul' := fun a b => Subtype.ext (by
          have hN_comm : ∀ u v : G, u ∈ N → v ∈ N → u * v = v * u := fun u v hu hv =>
            commutatorElement_eq_one_iff_mul_comm.mp
              (Subgroup.mem_bot.mp (hNab ▸ Subgroup.commutator_mem_commutator hu hv))
          have hpt : ∀ j : Fin m, ⁅(a j : G) * (b j : G), x i j⁆ = ⁅(a j : G), x i j⁆ * ⁅(b j : G), x i j⁆ := by
            intro j
            have hbN : ⁅(b j : G), x i j⁆ ∈ N := commutatorElement_mem_normal_left N (b j).2 (x i j)
            have haN : ⁅(a j : G), x i j⁆ ∈ N := commutatorElement_mem_normal_left N (a j).2 (x i j)
            have hid : ⁅(a j : G) * (b j : G), x i j⁆ =
                ((a j : G) * ⁅(b j : G), x i j⁆ * (a j : G)⁻¹) * ⁅(a j : G), x i j⁆ := by
              simp only [commutatorElement_def]; group
            rw [hid, hN_comm (a j).1 _ (a j).2 hbN]
            calc ((⁅(b j : G), x i j⁆ * (a j : G)) * (a j : G)⁻¹) * ⁅(a j : G), x i j⁆
                = ⁅(b j : G), x i j⁆ * ⁅(a j : G), x i j⁆ := by group
              _ = ⁅(a j : G), x i j⁆ * ⁅(b j : G), x i j⁆ := hN_comm _ _ hbN haN
          change commProd (fun j => (a j : G) * (b j : G)) (x i) =
            commProd (fun j => (a j : G)) (x i) * commProd (fun j => (b j : G)) (x i)
          dsimp only [commProd]
          simp_rw [hpt]
          have hcomm_list : ∀ (k : ℕ) (P Q : Fin k → G), (∀ j, P j ∈ N) → (∀ j, Q j ∈ N) →
              listProd (fun j => P j * Q j) = listProd P * listProd Q := by
            intro k; induction k with
            | zero => intro _ _ _ _; simp [listProd]
            | succ k ih =>
              intro P Q hP hQ
              rw [listProd_succ', listProd_succ', listProd_succ',
                ih _ _ (fun j => hP j.castSucc) (fun j => hQ j.castSucc)]
              have hQN : listProd (fun j : Fin k => Q j.castSucc) ∈ N :=
                listProd_mem_subgroup N _ (fun j => hQ j.castSucc)
              calc (listProd (fun j : Fin k => P j.castSucc) * listProd (fun j : Fin k => Q j.castSucc)) *
                    (P (Fin.last k) * Q (Fin.last k))
                  = listProd (fun j : Fin k => P j.castSucc) *
                    (listProd (fun j : Fin k => Q j.castSucc) * P (Fin.last k)) * Q (Fin.last k) := by group
                _ = listProd (fun j : Fin k => P j.castSucc) *
                    (P (Fin.last k) * listProd (fun j : Fin k => Q j.castSucc)) * Q (Fin.last k) := by
                    rw [hN_comm _ _ hQN (hP (Fin.last k))]
                _ = (listProd (fun j : Fin k => P j.castSucc) * P (Fin.last k)) *
                    (listProd (fun j : Fin k => Q j.castSucc) * Q (Fin.last k)) := by group
          apply hcomm_list
          · intro j; exact commutatorElement_mem_normal_left N (a j).2 (x i j)
          · intro j; exact commutatorElement_mem_normal_left N (b j).2 (x i j) ) }
    have hφ_surj : Surjective φ := by
      intro y
      have hsup : N ⊔ Subgroup.closure (Set.range (x i)) = ⊤ := hKN ▸ hx i
      obtain ⟨a, ha⟩ := abelian_commutator_eq_commProd N hNab (x i) hsup y.1 (hNcomm.symm ▸ y.2)
      exact ⟨a, Subtype.ext ha⟩
    obtain ⟨a0, ha0⟩ := hφ_surj (κs i)
    have hfib_card : ({a : Fin m → N | commProd (fun j => (a j : G)) (x i) = (κs i : G)} : Set _).ncard =
        Nat.card φ.ker := by
      let e : φ.ker ≃ ({a : Fin m → N | commProd (fun j => (a j : G)) (x i) = (κs i : G)} : Set _) :=
        { toFun := fun b => ⟨a0 * b.1, by
            change (φ (a0 * b.1) : G) = (κs i : G)
            rw [map_mul, ha0, MonoidHom.mem_ker.mp b.2, mul_one]⟩
          invFun := fun a => ⟨a0⁻¹ * a.1, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, ha0]
            have ha' : φ a.1 = κs i := Subtype.ext a.2
            rw [ha', inv_mul_cancel]⟩
          left_inv := fun b => Subtype.ext (by group)
          right_inv := fun a => Subtype.ext (by group) }
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr e]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hq : Nat.card ((Fin m → N) ⧸ φ.ker) = Nat.card N :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rw [Nat.card_fun, Nat.card_fin, hq] at hlag
    rw [hfib_card, hlag, mul_comm]
    calc Nat.card φ.ker * Nat.card N
        ≤ Nat.card φ.ker * Nat.card M ^ d := Nat.mul_le_mul_left _ hNleMd
      _ ≤ Nat.card φ.ker * (Nat.card M ^ d * Nat.card M) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ Nat.card_pos)
      _ = Nat.card φ.ker * Nat.card M ^ (d + 1) := by rw [pow_succ]
  · -- Non-abelian N: K = ⁅N, N⁆ ≠ ⊥, so 2 ≤ |⁅N, N⁆|!
    have hKN' : K = ⁅N, N⁆ := hK.2 hNab
    have hN'_ge2 : 2 ≤ Nat.card (⁅N, N⁆ : Subgroup G) := by
      have hne : ∃ z : (⁅N, N⁆ : Subgroup G), z ≠ 1 := by
        by_contra hall; push Not at hall
        apply hNab; rw [eq_bot_iff]; intro x hx; exact congrArg Subtype.val (hall ⟨x, hx⟩)
      obtain ⟨z, hz⟩ := hne
      haveI : Nontrivial (⁅N, N⁆ : Subgroup G) := ⟨⟨z, 1, hz⟩⟩
      exact Finite.one_lt_card (α := (⁅N, N⁆ : Subgroup G))
    -- Also show M = N ⧸ Z is NOT cyclic (hence |M| ≥ p^2 ≥ 4)!
    letI hM_comm : CommGroup M :=
      { (inferInstance : Group M) with
        mul_comm := fun a b => by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
          change ((a * b : N) : G)⁻¹ * ((b * a : N) : G) ∈ Z
          have h1 : ((a * b : N) : G)⁻¹ * ((b * a : N) : G) = ⁅(b : G)⁻¹, (a : G)⁻¹⁆ := by
            simp only [Subgroup.coe_mul, commutatorElement_def]; group
          rw [h1]; exact hN'leZ (Subgroup.commutator_mem_commutator (N.inv_mem b.2) (N.inv_mem a.2)) }
    have hM_ge4 : 4 ≤ Nat.card M := by
      have hM_not_le_p : ¬ Nat.card M ≤ p := by
        intro hle
        have hneM : ∃ a : N, (a : G) ∉ Z := by
          by_contra hall; push Not at hall
          exact hZle.ne (le_antisymm hZle.le fun x hx => hall ⟨x, hx⟩)
        obtain ⟨a_nt, ha_nt⟩ := hneM
        haveI : Nontrivial M := ⟨⟨QuotientGroup.mk a_nt, 1, fun h => ha_nt ((QuotientGroup.eq_one_iff a_nt).mp h)⟩⟩
        have hM_pos : 1 < Nat.card M := Finite.one_lt_card (α := M)
        obtain ⟨a0, ha0⟩ : ∃ a0 : M, a0 ≠ 1 := exists_ne 1
        have hord : orderOf a0 = p := by
          have hdvd : orderOf a0 ∣ p := orderOf_dvd_of_pow_eq_one (by
            obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective a0
            rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
            exact hMexp n)
          rcases hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hp
          · exfalso; exact ha0 (orderOf_eq_one_iff.mp h1)
          · exact hp
        have hzpow_card : Nat.card (Subgroup.zpowers a0) = p := by
          rw [Nat.card_zpowers, hord]
        have htop_M : Subgroup.zpowers a0 = ⊤ := by
          have hle_c : Nat.card M ≤ Nat.card (Subgroup.zpowers a0) := by omega
          have heq_c : Nat.card (Subgroup.zpowers a0) = Nat.card M :=
            le_antisymm (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) hle_c
          have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers a0)
          rw [heq_c] at hlag
          have hq1 : Nat.card (M ⧸ Subgroup.zpowers a0) = 1 :=
            Nat.eq_of_mul_eq_mul_right Nat.card_pos (hlag.symm.trans (one_mul _).symm)
          haveI : Subsingleton (M ⧸ Subgroup.zpowers a0) := ⟨fun x y => by
            by_contra hne
            have h2 : 2 ≤ Nat.card (M ⧸ Subgroup.zpowers a0) := by
              have := Nat.card_le_card_of_injective (fun t : Bool => if t then x else y)
                (fun u v huv => by
                  cases u <;> cases v
                  · rfl
                  · exact absurd huv.symm hne
                  · exact absurd huv hne
                  · rfl)
              have hcard2 : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
              rwa [hcard2] at this
            omega⟩
          rw [eq_top_iff]; intro x _
          exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)
        obtain ⟨n0, hn0⟩ := QuotientGroup.mk_surjective a0
        apply hNab
        rw [eq_bot_iff, Subgroup.commutator_le]
        intro u hu v hv
        have hmem_u : (QuotientGroup.mk ⟨u, hu⟩ : M) ∈ Subgroup.zpowers a0 := htop_M ▸ Subgroup.mem_top _
        have hmem_v : (QuotientGroup.mk ⟨v, hv⟩ : M) ∈ Subgroup.zpowers a0 := htop_M ▸ Subgroup.mem_top _
        obtain ⟨ku, hku⟩ := Subgroup.mem_zpowers_iff.mp hmem_u
        obtain ⟨kv, hkv⟩ := Subgroup.mem_zpowers_iff.mp hmem_v
        rw [← hn0, ← QuotientGroup.mk_zpow] at hku hkv
        have hzu : ((n0 ^ ku : N) : G)⁻¹ * u ∈ Z := (QuotientGroup.eq (s := ZA)).mp hku
        have hzv : ((n0 ^ kv : N) : G)⁻¹ * v ∈ Z := (QuotientGroup.eq (s := ZA)).mp hkv
        have hu_eq : u = (n0.1 ^ ku) * (((n0 ^ ku : N) : G)⁻¹ * u) := by simp
        have hv_eq : v = (n0.1 ^ kv) * (((n0 ^ kv : N) : G)⁻¹ * v) := by simp
        have hZ_comm : ∀ z ∈ Z, ∀ w : G, z * w = w * z := fun z hz w =>
          commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator hz (Subgroup.mem_top w)))
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, hu_eq, hv_eq]
        set zu := ((n0 ^ ku : N) : G)⁻¹ * u
        set zv := ((n0 ^ kv : N) : G)⁻¹ * v
        calc (n0.1 ^ ku * zu) * (n0.1 ^ kv * zv)
            = n0.1 ^ ku * (zu * n0.1 ^ kv) * zv := by group
          _ = n0.1 ^ ku * (n0.1 ^ kv * zu) * zv := by rw [hZ_comm zu hzu _]
          _ = (n0.1 ^ ku * n0.1 ^ kv) * (zu * zv) := by group
          _ = (n0.1 ^ kv * n0.1 ^ ku) * (zv * zu) := by
              rw [← zpow_add, add_comm ku kv, zpow_add, hZ_comm zu hzu zv]
          _ = n0.1 ^ kv * (n0.1 ^ ku * zv) * zu := by group
          _ = n0.1 ^ kv * (zv * n0.1 ^ ku) * zu := by rw [hZ_comm zv hzv _]
          _ = (n0.1 ^ kv * zv) * (n0.1 ^ ku * zu) := by group
      let Madd := Additive M
      letI : Module (ZMod p) Madd := zmodModuleOfExp fun m => by
        obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
        change Additive.ofMul ((Additive.toMul m) ^ p) = Additive.ofMul 1
        rw [← ha, ← QuotientGroup.mk_pow]
        congr 1; exact (QuotientGroup.eq_one_iff (a ^ p)).mpr (hMexp a)
      let bM := Module.Basis.ofVectorSpace (ZMod p) Madd
      have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) Madd) := Finite.of_injective bM bM.injective
      letI : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) Madd) := Fintype.ofFinite _
      have hcard_M : Nat.card M = p ^ Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) Madd) := by
        have h1 : Nat.card M = Nat.card Madd := rfl
        rw [h1, Nat.card_congr bM.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, ZMod.card]
      have hdim_ge2 : 2 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) Madd) := by
        by_contra hlt
        have hle1 : Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) Madd) ≤ 1 := by omega
        have hMle : Nat.card M ≤ p := by
          rw [hcard_M]
          calc p ^ Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) Madd)
              ≤ p ^ 1 := Nat.pow_le_pow_right hp_prime.pos hle1
            _ = p := pow_one p
        exact hM_not_le_p hMle
      have hp2 : 2 ≤ p := hp_prime.two_le
      rw [hcard_M]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
        _ ≤ p ^ Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) Madd) :=
            Nat.pow_le_pow_right hp_prime.pos hdim_ge2
    -- Split Case 2 (|⁅N, N⁆| = 2) vs Case 3 (|⁅N, N⁆| > 2)!
    by_cases hN'_eq2 : Nat.card (⁅N, N⁆ : Subgroup G) = 2
    · -- Case 2: |⁅N, N⁆| = 2!
      have hp_eq2 : p = 2 := by
        obtain ⟨z, hz1⟩ : ∃ z : (⁅N, N⁆ : Subgroup G), z ≠ 1 := by
          haveI : Nontrivial (⁅N, N⁆ : Subgroup G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
          exact exists_ne 1
        have hord2 : orderOf z = 2 := by
          letI : Fintype (⁅N, N⁆ : Subgroup G) := Fintype.ofFinite _
          have hdvd : orderOf z ∣ 2 := by
            have := orderOf_dvd_card (x := z)
            rwa [← Nat.card_eq_fintype_card, hN'_eq2] at this
          rcases (Nat.prime_two).eq_one_or_self_of_dvd _ hdvd with h1 | h2
          · exfalso; exact hz1 (orderOf_eq_one_iff.mp h1)
          · exact h2
        have h2dvd : 2 ∣ p := hord2 ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (hN'_exp_p z.1 z.2))
        exact (hp_prime.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by decide) |>.symm
      subst hp_eq2
      have hNsq_eq : Subgroup.closure {y : G | ∃ a : N, (a : G) ^ 2 = y} = ⁅N, N⁆ := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          rintro _ ⟨a, rfl⟩
          exact (hp_eq2_props rfl).1 a.1 a.2
        · have hset : {y : G | ∃ x ∈ N, y = x ^ 2} = {y : G | ∃ a : N, (a : G) ^ 2 = y} := by
            ext y; constructor
            · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
            · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩
          rw [← hset]
          exact (hp_eq2_props rfl).2
      -- Pick c : N with c^2 ≠ 1, so ⁅N, N⁆ = {1, c^2} and c^4 = 1!
      have hc_ex : ∃ c : N, (c : G) ^ 2 ≠ 1 := by
        by_contra hall; push Not at hall
        have hSbot : Subgroup.closure {y : G | ∃ a : N, (a : G) ^ 2 = y} = ⊥ := by
          rw [eq_bot_iff, Subgroup.closure_le]
          rintro _ ⟨a, rfl⟩; exact hall a
        exact hNab (hNsq_eq.symm.trans hSbot)
      obtain ⟨c, hc2_ne⟩ := hc_ex
      have hc2_mem : (c : G) ^ 2 ∈ ⁅N, N⁆ := hNsq_eq ▸ Subgroup.subset_closure ⟨c, rfl⟩
      have hN'_cases : ∀ z ∈ ⁅N, N⁆, z = 1 ∨ z = (c : G) ^ 2 := by
        intro z hz
        by_contra hneither; push Not at hneither
        let f3 : Fin 3 → (⁅N, N⁆ : Subgroup G) := ![1, ⟨(c : G) ^ 2, hc2_mem⟩, ⟨z, hz⟩]
        have hf3_inj : Injective f3 := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exfalso; exact hc2_ne (congrArg Subtype.val hij).symm
          · exfalso; exact hneither.1 (congrArg Subtype.val hij).symm
          · exfalso; exact hc2_ne (congrArg Subtype.val hij)
          · rfl
          · exfalso; exact hneither.2 (congrArg Subtype.val hij).symm
          · exfalso; exact hneither.1 (congrArg Subtype.val hij)
          · exfalso; exact hneither.2 (congrArg Subtype.val hij)
          · rfl
        have h3 := Nat.card_le_card_of_injective f3 hf3_inj
        rw [Nat.card_fin] at h3
        omega
      have hc4 : (c : G) ^ 4 = 1 := by
        have := hN'_exp_p ((c : G) ^ 2) hc2_mem
        simpa [← pow_mul] using this
      -- Quotient Nbar = N / ⁅N, N⁆ in Gbar = G / ⁅N, N⁆
      let qN' : G →* G ⧸ ⁅N, N⁆ := QuotientGroup.mk' ⁅N, N⁆
      let Nbar : Subgroup (G ⧸ ⁅N, N⁆) := N.map qN'
      let Zbar : Subgroup (G ⧸ ⁅N, N⁆) := Z.map qN'
      haveI : Nbar.Normal := Subgroup.Normal.map inferInstance qN' (QuotientGroup.mk'_surjective _)
      haveI : Zbar.Normal := Subgroup.Normal.map inferInstance qN' (QuotientGroup.mk'_surjective _)
      have hNbar_card : Nat.card Nbar ≤ Nat.card M ^ d := by
        have hZbar_le : Zbar ≤ Nbar := Subgroup.map_mono hZle.le
        have hNbar_ab : ⁅Nbar, Nbar⁆ = ⊥ := by
          rw [eq_bot_iff, Subgroup.commutator_le]
          rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
          rw [← map_commutatorElement, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
          exact Subgroup.commutator_mem_commutator hn₁ hn₂
        have hNbar_comm : ⁅Nbar, (⊤ : Subgroup (G ⧸ ⁅N, N⁆))⁆ = Nbar := by
          have htop : (⊤ : Subgroup G).map qN' = ⊤ :=
            Subgroup.map_top_of_surjective qN' (QuotientGroup.mk'_surjective _)
          rw [← htop, ← Subgroup.map_commutator, hNcomm]
        have hZbar_cent : ⁅Zbar, (⊤ : Subgroup (G ⧸ ⁅N, N⁆))⁆ = ⊥ := by
          have htop : (⊤ : Subgroup G).map qN' = ⊤ :=
            Subgroup.map_top_of_surjective qN' (QuotientGroup.mk'_surjective _)
          rw [← htop, ← Subgroup.map_commutator, hZcent, Subgroup.map_bot]
        have hg_bar : Subgroup.closure (Set.range (fun j => qN' (g j))) = ⊤ := by
          change Subgroup.closure (Set.range (qN' ∘ g)) = ⊤
          rw [Set.range_comp, ← MonoidHom.map_closure, hg]
          exact Subgroup.map_top_of_surjective qN' (QuotientGroup.mk'_surjective _)
        have hle := card_abelian_image_le d (fun j => qN' (g j)) hg_bar Nbar Zbar hZbar_le
          hNbar_ab hNbar_comm hZbar_cent
        -- Show Nbar ⧸ Zbar.subgroupOf Nbar ≃ M!
        have hquot_eq : Nat.card (Nbar ⧸ Zbar.subgroupOf Nbar) = Nat.card M := by
          let qMN : N →* Nbar :=
            { toFun := fun n => ⟨qN' n.1, ⟨n.1, n.2, rfl⟩⟩
              map_one' := Subtype.ext (map_one qN')
              map_mul' := fun a b => Subtype.ext (map_mul qN' a.1 b.1) }
          let f : M →* Nbar ⧸ Zbar.subgroupOf Nbar :=
            QuotientGroup.lift ZA ((QuotientGroup.mk' (Zbar.subgroupOf Nbar)).comp qMN)
              fun a ha => by
                rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
                exact ⟨a.1, ha, rfl⟩
          have hf_bij : Bijective f := by
            constructor
            · intro a b hab
              obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
              obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
              rw [QuotientGroup.eq]
              have h1 : qN' ((a : G)⁻¹ * (b : G)) ∈ Zbar := by
                have hrel : (qMN a)⁻¹ * qMN b ∈ Zbar.subgroupOf Nbar :=
                  (QuotientGroup.eq (s := Zbar.subgroupOf Nbar)).mp hab
                rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hrel
                simpa [qMN, map_mul, map_inv] using hrel
              obtain ⟨z, hz, hzq⟩ := h1
              have hd : z⁻¹ * ((a : G)⁻¹ * (b : G)) ∈ ⁅N, N⁆ := by
                rw [← QuotientGroup.ker_mk' ⁅N, N⁆, MonoidHom.mem_ker, map_mul, map_inv, hzq, inv_mul_cancel]
              change (a : G)⁻¹ * (b : G) ∈ Z
              have heq : (a : G)⁻¹ * (b : G) = z * (z⁻¹ * ((a : G)⁻¹ * (b : G))) := by group
              rw [heq]; exact Z.mul_mem hz (hN'leZ hd)
            · intro y
              obtain ⟨⟨_, ⟨n, hn, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective y
              exact ⟨QuotientGroup.mk ⟨n, hn⟩, rfl⟩
          exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
        rwa [hquot_eq] at hle
      -- For each i : Fin 3, define φbar i : (Fin m → M) → N and φtilde i : (Fin m → M) →* Nbar!
      have hcomm_indep_Z : ∀ (i : Fin 3) (a₁ a₂ : Fin m → N),
          (∀ j, (QuotientGroup.mk (a₁ j) : M) = QuotientGroup.mk (a₂ j)) →
          commProd (fun j => (a₁ j : G)) (x i) = commProd (fun j => (a₂ j : G)) (x i) := by
        intro i a₁ a₂ hq
        unfold commProd; congr 1; funext j; dsimp only
        have hz : (a₁ j : G)⁻¹ * (a₂ j : G) ∈ Z := (QuotientGroup.eq (s := ZA)).mp (hq j)
        have ha2 : (a₂ j : G) = (a₁ j : G) * ((a₁ j : G)⁻¹ * (a₂ j : G)) := by group
        have hcz : ⁅(a₁ j : G)⁻¹ * (a₂ j : G), x i j⁆ = 1 :=
          Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator hz (Subgroup.mem_top (x i j)))
        rw [ha2]
        have hid : ⁅(a₁ j : G) * ((a₁ j : G)⁻¹ * (a₂ j : G)), x i j⁆ =
            ((a₁ j : G) * ⁅(a₁ j : G)⁻¹ * (a₂ j : G), x i j⁆ * (a₁ j : G)⁻¹) * ⁅(a₁ j : G), x i j⁆ := by
          simp only [commutatorElement_def]; group
        rw [hid, hcz]; group
      choose liftM hliftM using fun m : M => QuotientGroup.mk_surjective m
      let φbar : Fin 3 → (Fin m → M) → N := fun i u =>
        ⟨commProd (fun j => (liftM (u j) : G)) (x i), by
          dsimp [commProd]
          have : ∀ (k : ℕ) (f : Fin k → G), (∀ j, f j ∈ N) → listProd f ∈ N := by
            intro k; induction k with
            | zero => intro _ _; exact N.one_mem
            | succ k ih =>
              intro f hf; rw [listProd_succ']
              exact N.mul_mem (ih _ fun j => hf j.castSucc) (hf (Fin.last k))
          apply this; intro j
          exact commutatorElement_mem_normal_left N (liftM (u j)).2 (x i j)⟩
      have hφbar_eq : ∀ (i : Fin 3) (a : Fin m → N),
          (φbar i (fun j => QuotientGroup.mk (a j)) : G) = commProd (fun j => (a j : G)) (x i) :=
        fun i a => hcomm_indep_Z i _ a (fun j => hliftM _)
      -- φtilde i : (Fin m → M) →* Nbar is a surjective group hom, so |V_i| = |ker φtilde i| ≥ |M|^m / |M|^d!
      let φtilde : Fin 3 → (Fin m → M) →* Nbar := fun i =>
        { toFun := fun u => ⟨qN' (φbar i u).1, ⟨(φbar i u).1, (φbar i u).2, rfl⟩⟩
          map_one' := Subtype.ext (by
            have h1 : (φbar i 1 : G) = commProd (fun _ => (1 : G)) (x i) := hφbar_eq i 1
            have h2 : commProd (fun _ => (1 : G)) (x i) = 1 := by
              dsimp [commProd]
              have : ∀ (k : ℕ) (y : Fin k → G), listProd (fun j => ⁅(1 : G), y j⁆) = 1 := by
                intro k; induction k with
                | zero => intro _; rfl
                | succ k ih => intro y; rw [listProd_succ', ih, commutatorElement_one_left, mul_one]
              exact this m (x i)
            change qN' (φbar i 1).1 = 1
            rw [h1, h2, map_one])
          map_mul' := fun u₁ u₂ => Subtype.ext (by
            change qN' (φbar i (u₁ * u₂)).1 = qN' (φbar i u₁).1 * qN' (φbar i u₂).1
            have h1 : (φbar i (u₁ * u₂) : G) = commProd (fun j => (liftM (u₁ j) : G) * (liftM (u₂ j) : G)) (x i) := by
              have hq : u₁ * u₂ = fun j => QuotientGroup.mk (liftM (u₁ j) * liftM (u₂ j)) := by
                funext j; rw [QuotientGroup.mk_mul, hliftM, hliftM]; rfl
              rw [hq]; exact hφbar_eq i (fun j => liftM (u₁ j) * liftM (u₂ j))
            rw [h1]
            change qN' (commProd _ _) = qN' (commProd _ _) * qN' (commProd _ _)
            rw [map_commProd qN', map_commProd qN', map_commProd qN']
            -- In G / ⁅N, N⁆, Nbar is abelian so commProd is multiplicative!
            have hNbar_comm_el : ∀ a b : G ⧸ ⁅N, N⁆, a ∈ Nbar → b ∈ Nbar → a * b = b * a := by
              rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
              apply commutatorElement_eq_one_iff_mul_comm.mp
              rw [← map_commutatorElement, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
              exact Subgroup.commutator_mem_commutator ha hb
            have hpt : ∀ j : Fin m, ⁅qN' (liftM (u₁ j) : G) * qN' (liftM (u₂ j) : G), qN' (x i j)⁆ =
                ⁅qN' (liftM (u₁ j) : G), qN' (x i j)⁆ * ⁅qN' (liftM (u₂ j) : G), qN' (x i j)⁆ := by
              intro j
              have h1N : qN' (liftM (u₁ j) : G) ∈ Nbar := ⟨_, (liftM (u₁ j)).2, rfl⟩
              have h2N : ⁅qN' (liftM (u₂ j) : G), qN' (x i j)⁆ ∈ Nbar := by
                rw [← map_commutatorElement]
                exact ⟨_, commutatorElement_mem_normal_left N (liftM (u₂ j)).2 (x i j), rfl⟩
              have h1'N : ⁅qN' (liftM (u₁ j) : G), qN' (x i j)⁆ ∈ Nbar := by
                rw [← map_commutatorElement]
                exact ⟨_, commutatorElement_mem_normal_left N (liftM (u₁ j)).2 (x i j), rfl⟩
              have hid : ⁅qN' (liftM (u₁ j) : G) * qN' (liftM (u₂ j) : G), qN' (x i j)⁆ =
                  (qN' (liftM (u₁ j) : G) * ⁅qN' (liftM (u₂ j) : G), qN' (x i j)⁆ * (qN' (liftM (u₁ j) : G))⁻¹) *
                  ⁅qN' (liftM (u₁ j) : G), qN' (x i j)⁆ := by
                simp only [commutatorElement_def]; group
              rw [hid, hNbar_comm_el _ _ h1N h2N]
              calc (⁅qN' (liftM (u₂ j) : G), qN' (x i j)⁆ * qN' (liftM (u₁ j) : G) * (qN' (liftM (u₁ j) : G))⁻¹) *
                    ⁅qN' (liftM (u₁ j) : G), qN' (x i j)⁆
                  = ⁅qN' (liftM (u₂ j) : G), qN' (x i j)⁆ * ⁅qN' (liftM (u₁ j) : G), qN' (x i j)⁆ := by group
                _ = ⁅qN' (liftM (u₁ j) : G), qN' (x i j)⁆ * ⁅qN' (liftM (u₂ j) : G), qN' (x i j)⁆ :=
                    hNbar_comm_el _ _ h2N h1'N
            dsimp [commProd]; simp_rw [map_mul, hpt]
            have hcomm_list : ∀ (k : ℕ) (P Q : Fin k → G ⧸ ⁅N, N⁆),
                (∀ j, P j ∈ Nbar) → (∀ j, Q j ∈ Nbar) →
                listProd (fun j => P j * Q j) = listProd P * listProd Q := by
              intro k; induction k with
              | zero => intro _ _ _ _; simp [listProd]
              | succ k ih =>
                intro P Q hP hQ
                rw [listProd_succ', listProd_succ', listProd_succ',
                  ih _ _ (fun j => hP j.castSucc) (fun j => hQ j.castSucc)]
                have hQN : listProd (fun j : Fin k => Q j.castSucc) ∈ Nbar :=
                  listProd_mem_subgroup Nbar _ (fun j => hQ j.castSucc)
                calc (listProd (fun j : Fin k => P j.castSucc) * listProd (fun j : Fin k => Q j.castSucc)) *
                      (P (Fin.last k) * Q (Fin.last k))
                    = listProd (fun j : Fin k => P j.castSucc) *
                      (listProd (fun j : Fin k => Q j.castSucc) * P (Fin.last k)) * Q (Fin.last k) := by group
                  _ = listProd (fun j : Fin k => P j.castSucc) *
                      (P (Fin.last k) * listProd (fun j : Fin k => Q j.castSucc)) * Q (Fin.last k) := by
                      rw [hNbar_comm_el _ _ hQN (hP (Fin.last k))]
                  _ = (listProd (fun j : Fin k => P j.castSucc) * P (Fin.last k)) *
                      (listProd (fun j : Fin k => Q j.castSucc) * Q (Fin.last k)) := by group
            apply hcomm_list
            · intro j; rw [← map_commutatorElement]
              exact ⟨_, commutatorElement_mem_normal_left N (liftM (u₁ j)).2 (x i j), rfl⟩
            · intro j; rw [← map_commutatorElement]
              exact ⟨_, commutatorElement_mem_normal_left N (liftM (u₂ j)).2 (x i j), rfl⟩ ) }
      have hφtilde_surj : ∀ i : Fin 3, Surjective (φtilde i) := by
        intro i y
        obtain ⟨n, hn, hy⟩ := y.2
        have hNbar_ab : ⁅Nbar, Nbar⁆ = ⊥ := by
          rw [eq_bot_iff, Subgroup.commutator_le]
          rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
          rw [← map_commutatorElement, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
          exact Subgroup.commutator_mem_commutator hn₁ hn₂
        have hNbar_comm : ⁅Nbar, (⊤ : Subgroup (G ⧸ ⁅N, N⁆))⁆ = Nbar := by
          have htop : (⊤ : Subgroup G).map qN' = ⊤ :=
            Subgroup.map_top_of_surjective qN' (QuotientGroup.mk'_surjective _)
          rw [← htop, ← Subgroup.map_commutator, hNcomm]
        have hNbar_sup : Nbar ⊔ Subgroup.closure (Set.range (fun j => qN' (x i j))) = ⊤ := by
          have h1 : (N ⊔ Subgroup.closure (Set.range (x i))).map qN' =
              Nbar ⊔ Subgroup.closure (Set.range (fun j => qN' (x i j))) := by
            rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp]; rfl
          rw [← h1]
          have hKleN : K ≤ N := hKN' ▸ hN'leZ.trans hZle.le
          have htopN : N ⊔ Subgroup.closure (Set.range (x i)) = ⊤ :=
            top_unique (hx i ▸ sup_le_sup_right hKleN _)
          rw [htopN]
          exact Subgroup.map_top_of_surjective qN' (QuotientGroup.mk'_surjective _)
        obtain ⟨u, hu⟩ := abelian_commutator_eq_commProd Nbar hNbar_ab (fun j => qN' (x i j))
          hNbar_sup (qN' n) (hNbar_comm.symm ▸ (⟨n, hn, rfl⟩ : qN' n ∈ Nbar))
        choose a ha_mem ha_eq using fun j : Fin m => (u j).2
        refine ⟨fun j => QuotientGroup.mk ⟨a j, ha_mem j⟩, Subtype.ext ?_⟩
        change qN' (φbar i (fun j => QuotientGroup.mk ⟨a j, ha_mem j⟩)).1 = y.1
        rw [hφbar_eq i (fun j => ⟨a j, ha_mem j⟩), map_commProd qN']
        have : (fun j => qN' (a j)) = fun j => (u j : G ⧸ ⁅N, N⁆) := funext ha_eq
        rw [this, hu, hy]
      have hker_bound : ∀ i : Fin 3, Nat.card M ^ m ≤ Nat.card (φtilde i).ker * Nat.card M ^ d := by
        intro i
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (φtilde i).ker
        have hq : Nat.card ((Fin m → M) ⧸ (φtilde i).ker) = Nat.card Nbar :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (φtilde i) (hφtilde_surj i)).toEquiv
        rw [Nat.card_fun, Nat.card_fin, hq, mul_comm] at hlag
        rw [hlag]
        exact Nat.mul_le_mul_left _ hNbar_card
      -- Fiber of φbar i over 1 has size ≥ |V_i| / 4 ≥ |V_i| / |M| (via quad_linear_char2 over ZMod 2!)
      have hfib1_bound : ∀ i : Fin 3,
          Nat.card (φtilde i).ker ≤ Nat.card M * ({u : Fin m → M | φbar i u = 1} : Set _).ncard := by
        intro i
        -- Equip V = Additive (φtilde i).ker with ZMod 2-module structure
        let V := Additive (φtilde i).ker
        have hV_exp2 : ∀ u : V, (2 : ℕ) • u = 0 := fun u => by
          apply Additive.toMul.injective; apply Subtype.ext; funext j
          change (Additive.toMul u).1 j ^ 2 = 1
          obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective ((Additive.toMul u).1 j)
          rw [← ha, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
          exact hMexp a
        letI : Module (ZMod 2) V := zmodModuleOfExp hV_exp2
        -- Identify ⁅N, N⁆ = {1, c^2} with ZMod 2 via toZ2 : ⁅N, N⁆ → ZMod 2!
        let toZ2 : G → ZMod 2 := fun g => if g = 1 then 0 else 1
        have htoZ2_mul : ∀ x y : G, x ∈ ⁅N, N⁆ → y ∈ ⁅N, N⁆ → toZ2 (x * y) = toZ2 x + toZ2 y := by
          intro x y hx hy
          rcases hN'_cases x hx with rfl | rfl <;> rcases hN'_cases y hy with rfl | rfl
          · simp [toZ2]
          · simp [toZ2, hc2_ne]
          · simp [toZ2, hc2_ne]
          · have hsq : (c : G) ^ 2 * (c : G) ^ 2 = 1 := by simpa [← pow_add] using hc4
            simp [toZ2, hc2_ne, hsq]; rfl
        -- Quadratic map Q : V → ZMod 2, Q(u) = toZ2 (φbar i u)
        let Q : V → ZMod 2 := fun u => toZ2 (φbar i (Additive.toMul u).1).1
        -- Bilinear form B(u, v) = Q(u + v) + Q(u) + Q(v) (computed explicitly via commutator bracket!)
        have hA'G : ⁅⁅N, N⁆, (⊤ : Subgroup G)⁆ = ⊥ :=
          eq_bot_iff.mpr (hZcent ▸ Subgroup.commutator_mono hN'leZ le_rfl)
        have hN'_comm_el : ∀ z ∈ ⁅N, N⁆, ∀ w : G, z * w = w * z := fun z hz w =>
          commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (hA'G ▸ Subgroup.commutator_mem_commutator hz (Subgroup.mem_top w)))
        -- For ANY u, v : Fin m → M, φbar i (u * v) = φbar i u * φbar i v * err(u, v) where err ∈ ⁅N, N⁆ is bilinear!
        let br2 : M → M → ZMod 2 := fun a b => toZ2 ⁅(liftM a : G), (liftM b : G)⁆
        have hbr2_indep : ∀ a₁ a₂ b₁ b₂ : N,
            (QuotientGroup.mk a₁ : M) = QuotientGroup.mk b₁ →
            (QuotientGroup.mk a₂ : M) = QuotientGroup.mk b₂ →
            ⁅(a₁ : G), (a₂ : G)⁆ = ⁅(b₁ : G), (b₂ : G)⁆ := by
          intro a₁ a₂ b₁ b₂ h1 h2
          have hz1 : (a₁ : G)⁻¹ * (b₁ : G) ∈ Z := (QuotientGroup.eq (s := ZA)).mp h1
          have hz2 : (a₂ : G)⁻¹ * (b₂ : G) ∈ Z := (QuotientGroup.eq (s := ZA)).mp h2
          have hb1 : (b₁ : G) = (a₁ : G) * ((a₁ : G)⁻¹ * (b₁ : G)) := by group
          have hb2 : (b₂ : G) = (a₂ : G) * ((a₂ : G)⁻¹ * (b₂ : G)) := by group
          rw [hb1, comm_mul_left_of_central hA'G a₁.2 (hZle.le hz1) b₂.2]
          have hk1 : ⁅(a₁ : G)⁻¹ * (b₁ : G), (b₂ : G)⁆ = 1 :=
            Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator hz1 (Subgroup.mem_top _))
          rw [hk1, mul_one, hb2, comm_mul_right_of_central hA'G a₁.2 a₂.2 (hZle.le hz2)]
          have hk2 : ⁅(a₁ : G), (a₂ : G)⁻¹ * (b₂ : G)⁆ = 1 := by
            rw [← inv_eq_one, commutatorElement_inv]
            exact Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator hz2 (Subgroup.mem_top _))
          rw [hk2, mul_one]
        have hbr2_eq : ∀ a b : N, br2 (QuotientGroup.mk a) (QuotientGroup.mk b) = toZ2 ⁅(a : G), (b : G)⁆ :=
          fun a b => by dsimp [br2]; rw [hbr2_indep _ _ a b (hliftM _) (hliftM _)]
        have hbr2_mul_left : ∀ a₁ a₂ b : M, br2 (a₁ * a₂) b = br2 a₁ b + br2 a₂ b := by
          intro a₁ a₂ b
          obtain ⟨u₁, rfl⟩ := QuotientGroup.mk_surjective a₁
          obtain ⟨u₂, rfl⟩ := QuotientGroup.mk_surjective a₂
          obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
          rw [← QuotientGroup.mk_mul, hbr2_eq, hbr2_eq, hbr2_eq, Subgroup.coe_mul,
            comm_mul_left_of_central hA'G u₁.2 u₂.2 v.2]
          exact htoZ2_mul _ _ (Subgroup.commutator_mem_commutator u₁.2 v.2)
            (Subgroup.commutator_mem_commutator u₂.2 v.2)
        have hbr2_mul_right : ∀ a b₁ b₂ : M, br2 a (b₁ * b₂) = br2 a b₁ + br2 a b₂ := by
          intro a b₁ b₂
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨v₁, rfl⟩ := QuotientGroup.mk_surjective b₁
          obtain ⟨v₂, rfl⟩ := QuotientGroup.mk_surjective b₂
          rw [← QuotientGroup.mk_mul, hbr2_eq, hbr2_eq, hbr2_eq, Subgroup.coe_mul,
            comm_mul_right_of_central hA'G u.2 v₁.2 v₂.2]
          exact htoZ2_mul _ _ (Subgroup.commutator_mem_commutator u.2 v₁.2)
            (Subgroup.commutator_mem_commutator u.2 v₂.2)
        -- Action of x i j on M: dxM j m = QuotientGroup.mk ⁅liftM m, x i j⁆
        let dxM : Fin m → M →* M := fun j =>
          { toFun := fun a => QuotientGroup.mk ⟨⁅(liftM a : G), x i j⁆,
              commutatorElement_mem_normal_left N (liftM a).2 (x i j)⟩
            map_one' := by
              rw [QuotientGroup.eq_one_iff]
              have h1 : (liftM 1 : G) ∈ Z := (QuotientGroup.eq_one_iff (liftM 1)).mp (hliftM 1)
              have hc := Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator h1 (Subgroup.mem_top (x i j)))
              change ⁅(liftM 1 : G), x i j⁆ ∈ Z; rw [hc]; exact Z.one_mem
            map_mul' := fun a₁ a₂ => by
              rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
              have h12 : (liftM (a₁ * a₂) : G)⁻¹ * ((liftM a₁ : G) * (liftM a₂ : G)) ∈ Z := by
                have hq : (QuotientGroup.mk (liftM (a₁ * a₂)) : M) = QuotientGroup.mk (liftM a₁ * liftM a₂) := by
                  rw [hliftM, QuotientGroup.mk_mul, hliftM, hliftM]
                exact (QuotientGroup.eq (s := ZA)).mp hq
              have hmul_eq : ⁅(liftM (a₁ * a₂) : G), x i j⁆ = ⁅(liftM a₁ : G) * (liftM a₂ : G), x i j⁆ := by
                have heq : (liftM a₁ : G) * (liftM a₂ : G) = (liftM (a₁ * a₂) : G) *
                    ((liftM (a₁ * a₂) : G)⁻¹ * ((liftM a₁ : G) * (liftM a₂ : G))) := by group
                rw [heq]
                have hcz := Subgroup.mem_bot.mp (hZcent ▸ Subgroup.commutator_mem_commutator h12 (Subgroup.mem_top (x i j)))
                have hid : ⁅(liftM (a₁ * a₂) : G) * ((liftM (a₁ * a₂) : G)⁻¹ * ((liftM a₁ : G) * (liftM a₂ : G))), x i j⁆ =
                    ((liftM (a₁ * a₂) : G) * ⁅(liftM (a₁ * a₂) : G)⁻¹ * ((liftM a₁ : G) * (liftM a₂ : G)), x i j⁆ *
                      (liftM (a₁ * a₂) : G)⁻¹) * ⁅(liftM (a₁ * a₂) : G), x i j⁆ := by
                  simp only [commutatorElement_def]; group
                rw [hid, hcz]; group
              change (⁅(liftM (a₁ * a₂) : G), x i j⁆)⁻¹ * (⁅(liftM a₁ : G), x i j⁆ * ⁅(liftM a₂ : G), x i j⁆) ∈ Z
              rw [hmul_eq]
              have hid2 : ⁅(liftM a₁ : G) * (liftM a₂ : G), x i j⁆ =
                  ⁅(liftM a₁ : G), x i j⁆ * ⁅(liftM a₂ : G), x i j⁆ *
                  (⁅⁅(liftM a₂ : G), x i j⁆, ⁅(liftM a₁ : G), x i j⁆⁆ *
                    ⁅(liftM a₁ : G), ⁅(liftM a₂ : G), x i j⁆⁆) := by
                have h2A : ⁅(liftM a₂ : G), x i j⁆ ∈ N :=
                  commutatorElement_mem_normal_left N (liftM a₂).2 (x i j)
                have h1A : ⁅(liftM a₁ : G), x i j⁆ ∈ N :=
                  commutatorElement_mem_normal_left N (liftM a₁).2 (x i j)
                have hc1 : (liftM a₁ : G) * ⁅(liftM a₂ : G), x i j⁆ * (liftM a₁ : G)⁻¹ =
                    ⁅(liftM a₁ : G), ⁅(liftM a₂ : G), x i j⁆⁆ * ⁅(liftM a₂ : G), x i j⁆ := by
                  simp only [commutatorElement_def]; group
                have hc2 : ⁅(liftM a₂ : G), x i j⁆ * ⁅(liftM a₁ : G), x i j⁆ =
                    ⁅⁅(liftM a₂ : G), x i j⁆, ⁅(liftM a₁ : G), x i j⁆⁆ *
                    ⁅(liftM a₁ : G), x i j⁆ * ⁅(liftM a₂ : G), x i j⁆ := by
                  simp only [commutatorElement_def]; group
                calc ⁅(liftM a₁ : G) * (liftM a₂ : G), x i j⁆
                    = ((liftM a₁ : G) * ⁅(liftM a₂ : G), x i j⁆ * (liftM a₁ : G)⁻¹) * ⁅(liftM a₁ : G), x i j⁆ := by
                      simp only [commutatorElement_def]; group
                  _ = ⁅(liftM a₁ : G), ⁅(liftM a₂ : G), x i j⁆⁆ *
                      (⁅(liftM a₂ : G), x i j⁆ * ⁅(liftM a₁ : G), x i j⁆) := by rw [hc1, mul_assoc]
                  _ = ⁅(liftM a₁ : G), ⁅(liftM a₂ : G), x i j⁆⁆ *
                      (⁅⁅(liftM a₂ : G), x i j⁆, ⁅(liftM a₁ : G), x i j⁆⁆ *
                        ⁅(liftM a₁ : G), x i j⁆ * ⁅(liftM a₂ : G), x i j⁆) := by rw [hc2]
                  _ = ⁅(liftM a₁ : G), x i j⁆ * ⁅(liftM a₂ : G), x i j⁆ *
                      (⁅⁅(liftM a₂ : G), x i j⁆, ⁅(liftM a₁ : G), x i j⁆⁆ *
                        ⁅(liftM a₁ : G), ⁅(liftM a₂ : G), x i j⁆⁆) := by
                      rw [hN'_comm_el _ (Subgroup.commutator_mem_commutator (liftM a₁).2 h2A),
                        mul_assoc ⁅⁅(liftM a₂ : G), x i j⁆, ⁅(liftM a₁ : G), x i j⁆⁆,
                        hN'_comm_el _ (Subgroup.commutator_mem_commutator h2A h1A)]; group
              rw [hid2]
              have hinv_eq : (⁅(liftM a₁ : G), x i j⁆ * ⁅(liftM a₂ : G), x i j⁆ *
                  (⁅⁅(liftM a₂ : G), x i j⁆, ⁅(liftM a₁ : G), x i j⁆⁆ *
                    ⁅(liftM a₁ : G), ⁅(liftM a₂ : G), x i j⁆⁆))⁻¹ *
                  (⁅(liftM a₁ : G), x i j⁆ * ⁅(liftM a₂ : G), x i j⁆) =
                  (⁅⁅(liftM a₂ : G), x i j⁆, ⁅(liftM a₁ : G), x i j⁆⁆ *
                    ⁅(liftM a₁ : G), ⁅(liftM a₂ : G), x i j⁆⁆)⁻¹ := by
                rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
              rw [hinv_eq]
              have h2A : ⁅(liftM a₂ : G), x i j⁆ ∈ N :=
                commutatorElement_mem_normal_left N (liftM a₂).2 (x i j)
              have h1A : ⁅(liftM a₁ : G), x i j⁆ ∈ N :=
                commutatorElement_mem_normal_left N (liftM a₁).2 (x i j)
              exact hN'leZ (Subgroup.inv_mem _ (Subgroup.mul_mem _
                (Subgroup.commutator_mem_commutator h2A h1A)
                (Subgroup.commutator_mem_commutator (liftM a₁).2 h2A))) }
        let B2_fun : (Fin m → M) → (Fin m → M) → ZMod 2 := fun u v =>
          (∑ j : Fin m, (br2 (dxM j (v j)) (dxM j (u j)) + br2 (u j) (dxM j (v j)))) +
          (∑ a : Fin m, ∑ b : Fin m, if a < b then br2 (dxM a (v a)) (dxM b (u b)) else 0)
        -- Proof that Q(u + v) = Q(u) + Q(v) + B2_fun u v on V!
        have hQ_add : ∀ u v : V, Q (u + v) = Q u + Q v + B2_fun (Additive.toMul u).1 (Additive.toMul v).1 := by
          intro u v
          -- Mirror hf_add from Part 5b directly in N (using hA'G)!
          have huN' : (φbar i (Additive.toMul u).1 : G) ∈ ⁅N, N⁆ := by
            have := MonoidHom.mem_ker.mp (Additive.toMul u).2
            have h1 : qN' (φbar i (Additive.toMul u).1).1 = 1 := congrArg Subtype.val this
            exact (QuotientGroup.eq_one_iff _).mp h1
          have hvN' : (φbar i (Additive.toMul v).1 : G) ∈ ⁅N, N⁆ := by
            have := MonoidHom.mem_ker.mp (Additive.toMul v).2
            have h1 : qN' (φbar i (Additive.toMul v).1).1 = 1 := congrArg Subtype.val this
            exact (QuotientGroup.eq_one_iff _).mp h1
          -- Compute φbar i (u * v) = φbar i u * φbar i v * Err(u, v) where toZ2(Err) = B2_fun u v
          set uM : Fin m → M := (Additive.toMul u).1
          set vM : Fin m → M := (Additive.toMul v).1
          let P : Fin m → N := fun j => ⟨⁅(liftM (uM j) : G), x i j⁆,
            commutatorElement_mem_normal_left N (liftM (uM j)).2 (x i j)⟩
          let Qp : Fin m → N := fun j => ⟨⁅(liftM (vM j) : G), x i j⁆,
            commutatorElement_mem_normal_left N (liftM (vM j)).2 (x i j)⟩
          let E : Fin m → G := fun j => ⁅(Qp j : G), (P j : G)⁆ * ⁅(liftM (uM j) : G), (Qp j : G)⁆
          have hE_mem : ∀ j, E j ∈ ⁅N, N⁆ := fun j =>
            Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator (Qp j).2 (P j).2)
              (Subgroup.commutator_mem_commutator (liftM (uM j)).2 (Qp j).2)
          have hpt : ∀ j : Fin m, ⁅(liftM (uM j) : G) * (liftM (vM j) : G), x i j⁆ =
              ((P j : G) * (Qp j : G)) * E j := by
            intro j
            have hc1 : (liftM (uM j) : G) * (Qp j : G) * (liftM (uM j) : G)⁻¹ =
                ⁅(liftM (uM j) : G), (Qp j : G)⁆ * (Qp j : G) := by
              simp only [commutatorElement_def]; group
            have hc2 : (Qp j : G) * (P j : G) = ⁅(Qp j : G), (P j : G)⁆ * (P j : G) * (Qp j : G) := by
              simp only [commutatorElement_def]; group
            calc ⁅(liftM (uM j) : G) * (liftM (vM j) : G), x i j⁆
                = ((liftM (uM j) : G) * (Qp j : G) * (liftM (uM j) : G)⁻¹) * (P j : G) := by
                  simp only [P, Qp, commutatorElement_def]; group
              _ = ⁅(liftM (uM j) : G), (Qp j : G)⁆ * ((Qp j : G) * (P j : G)) := by rw [hc1, mul_assoc]
              _ = ⁅(liftM (uM j) : G), (Qp j : G)⁆ * (⁅(Qp j : G), (P j : G)⁆ * (P j : G) * (Qp j : G)) := by
                  rw [hc2]
              _ = ((P j : G) * (Qp j : G)) * E j := by
                  dsimp only [E]
                  rw [hN'_comm_el _ (Subgroup.commutator_mem_commutator (liftM (uM j)).2 (Qp j).2),
                    mul_assoc ⁅(Qp j : G), (P j : G)⁆,
                    hN'_comm_el _ (Subgroup.commutator_mem_commutator (Qp j).2 (P j).2)]; group
          -- Rearrange listProd (P j * Qp j * E j) = listProd P * listProd Qp * Err
          have hpull : ∀ (n : ℕ) (X Y : Fin n → G), (∀ j, Y j ∈ ⁅N, N⁆) →
              listProd (fun j => X j * Y j) = listProd X * listProd Y := by
            intro n; induction n with
            | zero => intro _ _ _; simp [listProd]
            | succ n ih =>
              intro X Y hY
              rw [listProd_succ', listProd_succ', listProd_succ',
                ih _ _ (fun j => hY j.castSucc)]
              have hYN' : listProd (fun j : Fin n => Y j.castSucc) ∈ ⁅N, N⁆ :=
                listProd_mem_subgroup ⁅N, N⁆ _ fun j => hY j.castSucc
              calc (listProd (fun j : Fin n => X j.castSucc) * listProd (fun j : Fin n => Y j.castSucc)) *
                    (X (Fin.last n) * Y (Fin.last n))
                  = listProd (fun j : Fin n => X j.castSucc) *
                    (listProd (fun j : Fin n => Y j.castSucc) * X (Fin.last n)) * Y (Fin.last n) := by group
                _ = listProd (fun j : Fin n => X j.castSucc) *
                    (X (Fin.last n) * listProd (fun j : Fin n => Y j.castSucc)) * Y (Fin.last n) := by
                    rw [hN'_comm_el _ hYN']
                _ = (listProd (fun j : Fin n => X j.castSucc) * X (Fin.last n)) *
                    (listProd (fun j : Fin n => Y j.castSucc) * Y (Fin.last n)) := by group
          have hzip : ∀ (n : ℕ) (A B : Fin n → N),
              ∃ err : G, err ∈ ⁅N, N⁆ ∧
                listProd (fun j => (A j : G) * (B j : G)) =
                  listProd (fun j => (A j : G)) * listProd (fun j => (B j : G)) * err ∧
                toZ2 err = ∑ a : Fin n, ∑ b : Fin n,
                  if a < b then br2 (QuotientGroup.mk (B a)) (QuotientGroup.mk (A b)) else 0 := by
            intro n; induction n with
            | zero => intro A B; exact ⟨1, Subgroup.one_mem _, by simp [listProd], by simp [toZ2]⟩
            | succ n ih =>
              intro A B
              obtain ⟨err0, herr0_mem, herr0_eq, herr0_z2⟩ := ih (fun j => A j.castSucc) (fun j => B j.castSucc)
              set A' : G := listProd (fun j : Fin n => (A j.castSucc : G))
              set B' : G := listProd (fun j : Fin n => (B j.castSucc : G))
              have hB'N : B' ∈ N := listProd_mem_subgroup N _ fun j => (B j.castSucc).2
              refine ⟨err0 * ⁅B', (A (Fin.last n) : G)⁆,
                Subgroup.mul_mem _ herr0_mem (Subgroup.commutator_mem_commutator hB'N (A (Fin.last n)).2), ?_, ?_⟩
              · rw [listProd_succ', listProd_succ', listProd_succ', herr0_eq]
                have hBA : B' * (A (Fin.last n) : G) = (A (Fin.last n) : G) * B' * ⁅B', (A (Fin.last n) : G)⁆ := by
                  rw [← hN'_comm_el _ (Subgroup.commutator_mem_commutator hB'N (A (Fin.last n)).2),
                    commutatorElement_def]; group
                have hcB := hN'_comm_el ⁅B', (A (Fin.last n) : G)⁆
                  (Subgroup.commutator_mem_commutator hB'N (A (Fin.last n)).2)
                calc A' * B' * err0 * ((A (Fin.last n) : G) * (B (Fin.last n) : G))
                    = A' * (B' * (A (Fin.last n) : G)) * (B (Fin.last n) : G) * err0 := by
                      rw [mul_assoc (A' * B'), hN'_comm_el err0 herr0_mem]; group
                  _ = A' * ((A (Fin.last n) : G) * B' * ⁅B', (A (Fin.last n) : G)⁆) * (B (Fin.last n) : G) * err0 := by
                      rw [hBA]
                  _ = (A' * (A (Fin.last n) : G) * B') * (⁅B', (A (Fin.last n) : G)⁆ * (B (Fin.last n) : G)) * err0 := by
                      group
                  _ = (A' * (A (Fin.last n) : G) * B') * ((B (Fin.last n) : G) * ⁅B', (A (Fin.last n) : G)⁆) * err0 := by
                      rw [hcB (B (Fin.last n) : G)]
                  _ = (A' * (A (Fin.last n) : G)) * (B' * (B (Fin.last n) : G)) * (⁅B', (A (Fin.last n) : G)⁆ * err0) := by
                      group
                  _ = (A' * (A (Fin.last n) : G)) * (B' * (B (Fin.last n) : G)) * (err0 * ⁅B', (A (Fin.last n) : G)⁆) := by
                      rw [hcB err0]
              · rw [htoZ2_mul _ _ herr0_mem (Subgroup.commutator_mem_commutator hB'N (A (Fin.last n)).2), herr0_z2]
                have hcomm_B' : toZ2 ⁅B', (A (Fin.last n) : G)⁆ =
                    ∑ a : Fin n, br2 (QuotientGroup.mk (B a.castSucc)) (QuotientGroup.mk (A (Fin.last n))) := by
                  have hprod_toZ2 : ∀ (k : ℕ) (f : Fin k → N) (y : N),
                      toZ2 ⁅listProd (fun j => (f j : G)), (y : G)⁆ =
                        ∑ j : Fin k, br2 (QuotientGroup.mk (f j)) (QuotientGroup.mk y) := by
                    intro k; induction k with
                    | zero => intro f y; simp [listProd, toZ2]
                    | succ k ihk =>
                      intro f y
                      have hfN : listProd (fun j : Fin k => (f j.castSucc : G)) ∈ N :=
                        listProd_mem_subgroup N _ fun j => (f j.castSucc).2
                      rw [listProd_succ', comm_mul_left_of_central hA'G hfN (f (Fin.last k)).2 y.2,
                        htoZ2_mul _ _ (Subgroup.commutator_mem_commutator hfN y.2)
                          (Subgroup.commutator_mem_commutator (f (Fin.last k)).2 y.2),
                        ihk (fun j => f j.castSucc) y, Fin.sum_univ_castSucc, hbr2_eq]
                  exact hprod_toZ2 n (fun j => B j.castSucc) (A (Fin.last n))
                rw [hcomm_B', Fin.sum_univ_castSucc]
                have hlast : (∑ b : Fin (n + 1), if Fin.last n < b then
                    br2 (QuotientGroup.mk (B (Fin.last n))) (QuotientGroup.mk (A b)) else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro b _
                  have hnot : ¬(Fin.last n < b) := not_lt.mpr (Fin.le_last b)
                  simp [hnot]
                rw [hlast, add_zero]
                have hinner : ∀ a : Fin n,
                    (∑ b : Fin (n + 1), if a.castSucc < b then
                      br2 (QuotientGroup.mk (B a.castSucc)) (QuotientGroup.mk (A b)) else 0) =
                    (∑ b : Fin n, if a < b then
                      br2 (QuotientGroup.mk (B a.castSucc)) (QuotientGroup.mk (A b.castSucc)) else 0) +
                    br2 (QuotientGroup.mk (B a.castSucc)) (QuotientGroup.mk (A (Fin.last n))) := fun a => by
                  rw [Fin.sum_univ_castSucc]
                  have hlt : a.castSucc < Fin.last n := Fin.castSucc_lt_last a
                  simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
                simp_rw [hinner, Finset.sum_add_distrib]
          obtain ⟨err, herr_mem, herr_eq, herr_z2⟩ := hzip m P Qp
          have hE_prod_mem : listProd E ∈ ⁅N, N⁆ := listProd_mem_subgroup ⁅N, N⁆ E hE_mem
          have hE_prod_z2 : toZ2 (listProd E) =
              ∑ j : Fin m, (br2 (dxM j (vM j)) (dxM j (uM j)) + br2 (uM j) (dxM j (vM j))) := by
            have hgen : ∀ (k : ℕ) (f : Fin k → G), (∀ j, f j ∈ ⁅N, N⁆) →
                toZ2 (listProd f) = ∑ j : Fin k, toZ2 (f j) := by
              intro k; induction k with
              | zero => intro _ _; simp [listProd, toZ2]
              | succ k ihk =>
                intro f hf
                have hfN' : listProd (fun j : Fin k => f j.castSucc) ∈ ⁅N, N⁆ :=
                  listProd_mem_subgroup ⁅N, N⁆ _ fun j => hf j.castSucc
                rw [listProd_succ', htoZ2_mul _ _ hfN' (hf (Fin.last k)), ihk _ (fun j => hf j.castSucc),
                  Fin.sum_univ_castSucc]
            rw [hgen m E hE_mem]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [E]
            rw [htoZ2_mul _ _ (Subgroup.commutator_mem_commutator (Qp j).2 (P j).2)
              (Subgroup.commutator_mem_commutator (liftM (uM j)).2 (Qp j).2),
              ← hbr2_eq (Qp j) (P j), ← hbr2_eq (liftM (uM j)) (Qp j), hliftM]
            rfl
          have hprod_eq : (φbar i (uM * vM) : G) =
              (φbar i uM : G) * (φbar i vM : G) * (err * listProd E) := by
            have hq : uM * vM = fun j => QuotientGroup.mk (liftM (uM j) * liftM (vM j)) := by
              funext j; rw [QuotientGroup.mk_mul, hliftM, hliftM]; rfl
            rw [hq, hφbar_eq i (fun j => liftM (uM j) * liftM (vM j))]
            dsimp only [commProd]; simp_rw [Subgroup.coe_mul, hpt]
            rw [hpull m _ E hE_mem, herr_eq, mul_assoc]
            rfl
          change toZ2 (φbar i (uM * vM)).1 = _
          rw [hprod_eq, htoZ2_mul _ _ (Subgroup.mul_mem _ huN' hvN') (Subgroup.mul_mem _ herr_mem hE_prod_mem),
            htoZ2_mul _ _ huN' hvN', htoZ2_mul _ _ herr_mem hE_prod_mem, herr_z2, hE_prod_z2]
          change (toZ2 (φbar i uM).1 + toZ2 (φbar i vM).1) +
              ((∑ a : Fin m, ∑ b : Fin m, if a < b then br2 (dxM a (vM a)) (dxM b (uM b)) else 0) +
                ∑ j : Fin m, (br2 (dxM j (vM j)) (dxM j (uM j)) + br2 (uM j) (dxM j (vM j)))) =
            toZ2 (φbar i uM).1 + toZ2 (φbar i vM).1 +
              ((∑ j : Fin m, (br2 (dxM j (vM j)) (dxM j (uM j)) + br2 (uM j) (dxM j (vM j)))) +
                ∑ a : Fin m, ∑ b : Fin m, if a < b then br2 (dxM a (vM a)) (dxM b (uM b)) else 0)
          ring
        -- Build ZMod 2-bilinear map B2 : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 and apply quad_linear_char2!
        let B2 : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
          addHomToZModLinear
            { toFun := fun u =>
                addHomToZModLinear
                  { toFun := fun v => B2_fun (Additive.toMul u).1 (Additive.toMul v).1
                    map_zero' := by
                      dsimp only [B2_fun]
                      have h1 : (Additive.toMul (0 : V)).1 = 1 := rfl
                      rw [h1]
                      simp only [Pi.one_apply, map_one]
                      have hb0 : ∀ a : M, br2 a 1 = 0 ∧ br2 1 a = 0 := fun a => by
                        have h1a : br2 1 a = br2 (1 * 1) a := by simp
                        rw [hbr2_mul_left] at h1a
                        have h2a : br2 a 1 = br2 a (1 * 1) := by simp
                        rw [hbr2_mul_right] at h2a
                        exact ⟨add_left_cancel (h2a.symm.trans (add_zero _).symm),
                          add_left_cancel (h1a.symm.trans (add_zero _).symm)⟩
                      simp [hb0]
                    map_add' := fun v₁ v₂ => by
                      dsimp only [B2_fun]
                      simp only [show ∀ j, (Additive.toMul (v₁ + v₂)).1 j =
                        (Additive.toMul v₁).1 j * (Additive.toMul v₂).1 j from fun _ => rfl,
                        map_mul, hbr2_mul_left, hbr2_mul_right]
                      have h1 : (∑ j : Fin m,
                          (br2 (dxM j ((Additive.toMul v₁).1 j)) (dxM j ((Additive.toMul u).1 j)) +
                           br2 (dxM j ((Additive.toMul v₂).1 j)) (dxM j ((Additive.toMul u).1 j)) +
                           (br2 ((Additive.toMul u).1 j) (dxM j ((Additive.toMul v₁).1 j)) +
                            br2 ((Additive.toMul u).1 j) (dxM j ((Additive.toMul v₂).1 j))))) =
                          (∑ j : Fin m, (br2 (dxM j ((Additive.toMul v₁).1 j)) (dxM j ((Additive.toMul u).1 j)) +
                            br2 ((Additive.toMul u).1 j) (dxM j ((Additive.toMul v₁).1 j)))) +
                          (∑ j : Fin m, (br2 (dxM j ((Additive.toMul v₂).1 j)) (dxM j ((Additive.toMul u).1 j)) +
                            br2 ((Additive.toMul u).1 j) (dxM j ((Additive.toMul v₂).1 j)))) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun j _ => by ring
                      have h2 : (∑ a : Fin m, ∑ b : Fin m,
                          if a < b then
                            br2 (dxM a ((Additive.toMul v₁).1 a)) (dxM b ((Additive.toMul u).1 b)) +
                            br2 (dxM a ((Additive.toMul v₂).1 a)) (dxM b ((Additive.toMul u).1 b))
                          else 0) =
                          (∑ a : Fin m, ∑ b : Fin m,
                            if a < b then br2 (dxM a ((Additive.toMul v₁).1 a)) (dxM b ((Additive.toMul u).1 b)) else 0) +
                          (∑ a : Fin m, ∑ b : Fin m,
                            if a < b then br2 (dxM a ((Additive.toMul v₂).1 a)) (dxM b ((Additive.toMul u).1 b)) else 0) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun a _ => ?_
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun b _ => ?_
                        split_ifs <;> ring
                      rw [h1, h2]; ring }
              map_zero' := by
                apply LinearMap.ext; intro v
                change B2_fun (Additive.toMul (0 : V)).1 (Additive.toMul v).1 = 0
                dsimp only [B2_fun]
                have h1 : (Additive.toMul (0 : V)).1 = 1 := rfl
                rw [h1]; simp only [Pi.one_apply, map_one]
                have hb0 : ∀ a : M, br2 a 1 = 0 ∧ br2 1 a = 0 := fun a => by
                  have h1a : br2 1 a = br2 (1 * 1) a := by simp
                  rw [hbr2_mul_left] at h1a
                  have h2a : br2 a 1 = br2 a (1 * 1) := by simp
                  rw [hbr2_mul_right] at h2a
                  exact ⟨add_left_cancel (h2a.symm.trans (add_zero _).symm),
                    add_left_cancel (h1a.symm.trans (add_zero _).symm)⟩
                simp [hb0]
              map_add' := fun u₁ u₂ => by
                apply LinearMap.ext; intro v
                change B2_fun (Additive.toMul (u₁ + u₂)).1 (Additive.toMul v).1 =
                  B2_fun (Additive.toMul u₁).1 (Additive.toMul v).1 +
                  B2_fun (Additive.toMul u₂).1 (Additive.toMul v).1
                dsimp only [B2_fun]
                simp only [show ∀ j, (Additive.toMul (u₁ + u₂)).1 j =
                  (Additive.toMul u₁).1 j * (Additive.toMul u₂).1 j from fun _ => rfl,
                  map_mul, hbr2_mul_left, hbr2_mul_right]
                have h1 : (∑ j : Fin m,
                    (br2 (dxM j ((Additive.toMul v).1 j)) (dxM j ((Additive.toMul u₁).1 j)) +
                     br2 (dxM j ((Additive.toMul v).1 j)) (dxM j ((Additive.toMul u₂).1 j)) +
                     (br2 ((Additive.toMul u₁).1 j) (dxM j ((Additive.toMul v).1 j)) +
                      br2 ((Additive.toMul u₂).1 j) (dxM j ((Additive.toMul v).1 j))))) =
                    (∑ j : Fin m, (br2 (dxM j ((Additive.toMul v).1 j)) (dxM j ((Additive.toMul u₁).1 j)) +
                      br2 ((Additive.toMul u₁).1 j) (dxM j ((Additive.toMul v).1 j)))) +
                    (∑ j : Fin m, (br2 (dxM j ((Additive.toMul v).1 j)) (dxM j ((Additive.toMul u₂).1 j)) +
                      br2 ((Additive.toMul u₂).1 j) (dxM j ((Additive.toMul v).1 j)))) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => by ring
                have h2 : (∑ a : Fin m, ∑ b : Fin m,
                    if a < b then
                      br2 (dxM a ((Additive.toMul v).1 a)) (dxM b ((Additive.toMul u₁).1 b)) +
                      br2 (dxM a ((Additive.toMul v).1 a)) (dxM b ((Additive.toMul u₂).1 b))
                    else 0) =
                    (∑ a : Fin m, ∑ b : Fin m,
                      if a < b then br2 (dxM a ((Additive.toMul v).1 a)) (dxM b ((Additive.toMul u₁).1 b)) else 0) +
                    (∑ a : Fin m, ∑ b : Fin m,
                      if a < b then br2 (dxM a ((Additive.toMul v).1 a)) (dxM b ((Additive.toMul u₂).1 b)) else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  split_ifs <;> ring
                rw [h1, h2]; ring }
        have hB2_symm : ∀ u v : V, B2 u v = B2 v u := fun u v => by
          have h1 := hQ_add u v
          have h2 := hQ_add v u
          rw [add_comm u v] at h1
          change B2_fun (Additive.toMul u).1 (Additive.toMul v).1 =
            B2_fun (Additive.toMul v).1 (Additive.toMul u).1
          linear_combination h2 - h1
        have hQ_smul : ∀ (r : ZMod 2) (u : V), Q (r • u) = r ^ 2 * Q u := by
          intro r u
          fin_cases r
          · change Q ((0 : ZMod 2) • u) = (0 : ZMod 2) ^ 2 * Q u
            rw [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul]
            change toZ2 (φbar i 1).1 = 0
            have h1 : (φbar i 1 : G) = commProd (fun _ => (1 : G)) (x i) := hφbar_eq i 1
            have h2 : commProd (fun _ => (1 : G)) (x i) = 1 := by
              dsimp [commProd]
              have : ∀ (k : ℕ) (y : Fin k → G), listProd (fun j => ⁅(1 : G), y j⁆) = 1 := by
                intro k; induction k with
                | zero => intro _; rfl
                | succ k ih => intro y; rw [listProd_succ', ih, commutatorElement_one_left, mul_one]
              exact this m (x i)
            rw [h1, h2]; simp [toZ2]
          · change Q ((1 : ZMod 2) • u) = (1 : ZMod 2) ^ 2 * Q u
            rw [one_smul, one_pow, one_mul]
        have hQ0_le : ({u : V | Q u = 0} : Set V).ncard ≤ ({u : Fin m → M | φbar i u = 1} : Set _).ncard := by
          let f : ({u : V | Q u = 0} : Set V) → ({u : Fin m → M | φbar i u = 1} : Set _) :=
            fun u => ⟨(Additive.toMul u.1).1, Subtype.ext (by
              have hq0 : toZ2 (φbar i (Additive.toMul u.1).1).1 = 0 := u.2
              simpa [toZ2] using hq0)⟩
          have hinj : Injective f := fun a b h => by
            have h1 : (f a).1 = (f b).1 := congrArg Subtype.val h
            exact Subtype.ext (Additive.toMul.injective (Subtype.ext h1))
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          exact Nat.card_le_card_of_injective f hinj
        by_cases hQne : ∃ u : V, Q u + (0 : V →ₗ[ZMod 2] ZMod 2) u ≠ 0
        · obtain ⟨P, _, _, _, hP_fib⟩ := quad_linear_char2 (fun x : ZMod 2 => by fin_cases x <;> rfl)
            Q B2 0 hQ_smul hQ_add hB2_symm hQne
          have h4 := hP_fib 0 P.zero_mem
          simp only [LinearMap.zero_apply, add_zero, Nat.card_eq_fintype_card, ZMod.card] at h4
          calc Nat.card (φtilde i).ker = Nat.card V := rfl
            _ ≤ 2 ^ 2 * ({u : V | Q u = 0} : Set V).ncard := h4
            _ ≤ Nat.card M * ({u : V | Q u = 0} : Set V).ncard := Nat.mul_le_mul_right _ hM_ge4
            _ ≤ Nat.card M * ({u : Fin m → M | φbar i u = 1} : Set _).ncard := Nat.mul_le_mul_left _ hQ0_le
        · push Not at hQne
          have huniv : ({u : V | Q u = 0} : Set V) = Set.univ := by
            ext u; simpa using hQne u
          rw [huniv, Set.ncard_univ] at hQ0_le
          calc Nat.card (φtilde i).ker = Nat.card V := rfl
            _ ≤ ({u : Fin m → M | φbar i u = 1} : Set _).ncard := hQ0_le
            _ ≤ Nat.card M * ({u : Fin m → M | φbar i u = 1} : Set _).ncard :=
                Nat.le_mul_of_pos_left _ Nat.card_pos
      -- Now split φtilde i⁻¹(qN' c) = φbar i⁻¹(c) ∪ φbar i⁻¹(c^3) and apply pigeonhole!
      have hc_split : ∀ i : Fin 3, ∃ b : Bool,
          Nat.card (φtilde i).ker ≤
            Nat.card M * ({u : Fin m → M | (φbar i u : G) = if b then (c : G) else (c : G) ^ 3} : Set _).ncard := by
        intro i
        obtain ⟨u0, hu0⟩ := hφtilde_surj i ⟨qN' c.1, ⟨c.1, c.2, rfl⟩⟩
        let FibC : Set (Fin m → M) := {u | φtilde i u = ⟨qN' c.1, ⟨c.1, c.2, rfl⟩⟩}
        have hFibC_card : FibC.ncard = Nat.card (φtilde i).ker := by
          let e : (φtilde i).ker ≃ FibC :=
            { toFun := fun k => ⟨u0 * k.1, by
                change φtilde i (u0 * k.1) = _
                rw [map_mul, hu0, MonoidHom.mem_ker.mp k.2, mul_one]⟩
              invFun := fun u => ⟨u0⁻¹ * u.1, by
                rw [MonoidHom.mem_ker, map_mul, map_inv, hu0, u.2, inv_mul_cancel]⟩
              left_inv := fun k => Subtype.ext (by group)
              right_inv := fun u => Subtype.ext (by group) }
          rw [← Nat.card_coe_set_eq, ← Nat.card_congr e]
        have hsub : FibC ⊆ {u | (φbar i u : G) = (c : G)} ∪ {u | (φbar i u : G) = (c : G) ^ 3} := by
          intro u hu
          have hq : qN' (φbar i u).1 = qN' c.1 := congrArg Subtype.val hu
          have hd : (c : G)⁻¹ * (φbar i u).1 ∈ ⁅N, N⁆ := by
            rw [← QuotientGroup.ker_mk' ⁅N, N⁆, MonoidHom.mem_ker, map_mul, map_inv, hq, inv_mul_cancel]
          rcases hN'_cases _ hd with h1 | h2
          · left; exact (inv_mul_eq_one.mp h1).symm
          · right
            calc (φbar i u : G) = (c : G) * ((c : G)⁻¹ * (φbar i u : G)) := by group
              _ = (c : G) * (c : G) ^ 2 := by rw [h2]
              _ = (c : G) ^ 3 := by group
        have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        rw [hFibC_card] at hle
        by_cases hcmp : ({u : Fin m → M | (φbar i u : G) = (c : G)} : Set _).ncard ≤
            ({u : Fin m → M | (φbar i u : G) = (c : G) ^ 3} : Set _).ncard
        · refine ⟨false, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h2 : Nat.card (φtilde i).ker ≤ 2 * ({u : Fin m → M | (φbar i u : G) = (c : G) ^ 3} : Set _).ncard := by omega
          exact h2.trans (Nat.mul_le_mul_right _ (by omega))
        · refine ⟨true, ?_⟩
          simp only [↓reduceIte]
          have h2 : Nat.card (φtilde i).ker ≤ 2 * ({u : Fin m → M | (φbar i u : G) = (c : G)} : Set _).ncard := by omega
          exact h2.trans (Nat.mul_le_mul_right _ (by omega))
      choose b hb using hc_split
      -- Construct κs depending on κ = 1 or κ = c^2!
      have hκ_mem : (κ : G) ∈ ⁅N, N⁆ := hKN' ▸ κ.2
      rcases hN'_cases κ.1 hκ_mem with hκ1 | hκc2
      · refine ⟨fun _ => 1, by simp [hκ1], fun i => ?_⟩
        apply card_fiber_ge_of_cosets N Z hZle.le d m (x i) 1 1 {u : Fin m → M | φbar i u = 1}
        · calc Nat.card M ^ m ≤ Nat.card (φtilde i).ker * Nat.card M ^ d := hker_bound i
            _ ≤ (Nat.card M * ({u : Fin m → M | φbar i u = 1} : Set _).ncard) * Nat.card M ^ d :=
                Nat.mul_le_mul_right _ (hfib1_bound i)
            _ = ({u : Fin m → M | φbar i u = 1} : Set _).ncard * Nat.card M ^ (d + 1) := by
                rw [pow_succ]; ring
        · intro a ha
          simp only [Pi.one_apply, Subgroup.coe_one, one_mul]
          rw [← hφbar_eq i a, ha]; rfl
      · -- Two of b 0, b 1, b 2 are equal by pigeonhole!
        obtain ⟨s, t, hst_ne, hbst⟩ := bool_pigeonhole3 b
        obtain ⟨j0, hj0s, hj0t⟩ := fin3_exists_third s t hst_ne
        let ce : N := if b s then c else c ^ 3
        have hce2 : (ce : G) * (ce : G) = (c : G) ^ 2 := by
          dsimp only [ce]
          cases b s
          · simp only [Bool.false_eq_true, ↓reduceIte, Subgroup.coe_pow]
            calc (c : G) ^ 3 * (c : G) ^ 3 = (c : G) ^ 4 * (c : G) ^ 2 := by group
              _ = (c : G) ^ 2 := by rw [hc4, one_mul]
          · simp only [↓reduceIte, sq]
        let κs : Fin 3 → N := fun i => if i = j0 then 1 else ce
        refine ⟨κs, ?_, ?_⟩
        · rw [hκc2]
          have hks_s : (κs s : G) = (ce : G) := by simp [κs, hj0s.symm]
          have hks_t : (κs t : G) = (ce : G) := by simp [κs, hj0t.symm]
          have hks_j0 : (κs j0 : G) = 1 := by simp [κs]
          rw [prod3_of_distinct (fun i => (κs i : G)) s t j0 hst_ne hj0s hj0t
            (by rw [hks_s, hks_t]) (fun w => by rw [hks_j0, one_mul, mul_one]),
            hks_s, hks_t, hks_j0, mul_one, hce2]
        · intro i
          by_cases hi : i = j0
          · subst hi
            simp only [κs, ↓reduceIte, Subgroup.coe_one]
            apply card_fiber_ge_of_cosets N Z hZle.le d m (x i) 1 1 {u : Fin m → M | φbar i u = 1}
            · calc Nat.card M ^ m ≤ Nat.card (φtilde i).ker * Nat.card M ^ d := hker_bound i
                _ ≤ (Nat.card M * ({u : Fin m → M | φbar i u = 1} : Set _).ncard) * Nat.card M ^ d :=
                    Nat.mul_le_mul_right _ (hfib1_bound i)
                _ = ({u : Fin m → M | φbar i u = 1} : Set _).ncard * Nat.card M ^ (d + 1) := by
                    rw [pow_succ]; ring
            · intro a ha
              simp only [Pi.one_apply, Subgroup.coe_one, one_mul]
              rw [← hφbar_eq i a, ha]; rfl
          · simp only [κs, hi, ↓reduceIte]
            have hbi : b i = b s := by
              rcases fin3_eq_of_ne s t j0 i hst_ne hj0s hj0t hi with rfl | rfl
              · rfl
              · exact hbst.symm
            have hce_eq : (ce : G) = if b i then (c : G) else (c : G) ^ 3 := by
              rw [hbi]; dsimp [ce]; cases b s <;> simp
            apply card_fiber_ge_of_cosets N Z hZle.le d m (x i) (ce : G) 1
              {u : Fin m → M | (φbar i u : G) = if b i then (c : G) else (c : G) ^ 3}
            · calc Nat.card M ^ m ≤ Nat.card (φtilde i).ker * Nat.card M ^ d := hker_bound i
                _ ≤ (Nat.card M * ({u : Fin m → M | (φbar i u : G) = if b i then (c : G) else (c : G) ^ 3} : Set _).ncard) *
                    Nat.card M ^ d := Nat.mul_le_mul_right _ (hb i)
                _ = ({u : Fin m → M | (φbar i u : G) = if b i then (c : G) else (c : G) ^ 3} : Set _).ncard *
                    Nat.card M ^ (d + 1) := by rw [pow_succ]; ring
            · intro a ha
              simp only [Pi.one_apply, Subgroup.coe_one, one_mul]
              rw [← hφbar_eq i a, hce_eq]
              exact ha
    · -- Case 3: |⁅N, N⁆| > 2! Build universal cover via Part 5a and apply prop_6_2!
      have hN'_gt2 : 2 < Nat.card (⁅N, N⁆ : Subgroup G) := by omega
      exact prop_7_1_case3 d m g hg N Z hZle hNcomm hZmax hZcent hN'leZ K hKN' x hx κ
        hp_prime hMexp hN'_exp_p hp_eq2_props hN'_gt2

end SolEqns

end NSSoluble

end Part5c

section Part6

open Function Subgroup
open scoped commutatorElement Pointwise

namespace NSSoluble

section KeyTheorem

/-! ### 3-block Soluble Key Theorem (Nikolov-Segal Theorem 3.10, soluble case) -/

/-- The 3-block Soluble Key Theorem (Nikolov-Segal Theorem 3.10 for soluble `H ◁ G`):
For `d ≥ 2`, set `k = 2*d*d + d + 1` and `m = d * k`.
For any finite `d`-generated group `G = ⟨g_0, ..., g_{d-1}⟩` and any soluble normal subgroup
`H ◁ G` with `[H, G] = H`, every `h ∈ H` is a product of `3` blocks `commProd (v i) gRep`
(`v i : Fin m → H`) such that each block's conjugates `conj (tau gRep (v i) j) (gRep j)`
generate `G`. -/
theorem soluble_key_theorem (d : ℕ) (hd : 2 ≤ d) :
    let k := 2 * d * d + d + 1
    let m := d * k
    ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G]
      (H : Subgroup G) [H.Normal] [Group.IsSolvable H],
      Nat.card H ≤ n →
      ⁅H, (⊤ : Subgroup G)⁆ = H →
      ∀ (g : Fin d → G),
        Subgroup.closure (Set.range g) = ⊤ →
        let gRep : Fin m → G := fun j => g ⟨j.1 % d, Nat.mod_lt j.1 (by omega)⟩
        ∀ h ∈ H, ∃ v : Fin 3 → Fin m → H,
          listProd (fun i : Fin 3 => commProd (fun j => (v i j : G)) gRep) = h ∧
          ∀ i : Fin 3,
            Subgroup.closure (Set.range fun j =>
              MulAut.conj (tau gRep (fun j => (v i j : G)) j) (gRep j)) = ⊤ := by
  intro k m n
  induction n with
  | zero =>
    intro G _ _ H _ _ hcard
    exfalso
    have hpos : 0 < Nat.card H := Nat.card_pos
    omega
  | succ n ih =>
    intro G _ _ H _ _ hcard hHcomm g hg gRep h hh
    have hd_pos : 0 < d := by omega
    have hk_pos : 0 < k := by dsimp [k]; omega
    -- Base case: H = ⊥
    by_cases hHbot : H = ⊥
    · have hh1 : h = 1 := Subgroup.mem_bot.mp (hHbot ▸ hh)
      subst hh1
      refine ⟨fun _ _ => 1, ?_, fun _ => ?_⟩
      · have hcomm1 : commProd (fun _ : Fin m => (1 : G)) gRep = 1 := by
          dsimp [commProd]
          have : ∀ (r : ℕ) (y : Fin r → G), listProd (fun j => ⁅(1 : G), y j⁆) = 1 := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r ihr => intro y; rw [listProd_succ', ihr, commutatorElement_one_left, mul_one]
          exact this m gRep
        simp [listProd, hcomm1]
      · have htau1 : ∀ j : Fin m, tau gRep (fun _ => (1 : G)) j = 1 := fun j => by
          unfold tau prefixProd
          rw [mul_one]
          apply List.prod_eq_one
          intro x hx
          have hx' := List.mem_of_mem_take hx
          rw [List.mem_ofFn] at hx'
          obtain ⟨r, rfl⟩ := hx'
          exact commutatorElement_one_left _
        simp_rw [Subgroup.coe_one, htau1, map_one, MulAut.one_apply]
        have hrange : Set.range gRep = Set.range g := by
          ext x; constructor
          · rintro ⟨j, rfl⟩; exact ⟨⟨j.1 % d, Nat.mod_lt j.1 hd_pos⟩, rfl⟩
          · rintro ⟨i, rfl⟩
            have hi_lt : i.1 < m := by
              have : i.1 < d := i.2
              have : d ≤ m := Nat.le_mul_of_pos_right d hk_pos
              omega
            refine ⟨⟨i.1, hi_lt⟩, ?_⟩
            dsimp [gRep]
            congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt i.2
        rw [hrange, hg]
    -- Inductive step: H ≠ ⊥ -> obtain soluble quasi-minimal normal N and maximal Z < N!
    classical
    obtain ⟨N, Z, hNn, hZn, hNH, hZlt, hNcomm, ⟨nZ, hnZ⟩, hZH, hchief, hNder⟩ :=
      exists_quasiminimal H hHbot hHcomm
    haveI := hNn
    haveI := hZn
    have hZcommG : Z ≤ commutator G := by
      rw [_root_.commutator_def]
      exact (hZlt.le.trans hNH).trans (hHcomm ▸ Subgroup.commutator_mono le_top le_rfl)
    -- Choose K ◁ G with ⊥ < K ≤ N ≤ H according to Cases 3.3.1, 3.3.2, 3.3.3!
    let K : Subgroup G :=
      if ⁅Z, (⊤ : Subgroup G)⁆ ≠ ⊥ then ⁅Z, (⊤ : Subgroup G)⁆
      else if ⁅N, N⁆ = ⊥ then N else ⁅N, N⁆
    have hKn : K.Normal := by
      dsimp only [K]; split_ifs <;> infer_instance
    haveI := hKn
    have hKne : K ≠ ⊥ := by
      dsimp only [K]
      split_ifs with h1 h2
      · exact h1
      · exact ne_of_gt (lt_of_le_of_lt bot_le hZlt)
      · exact h2
    have hKleN : K ≤ N := by
      dsimp only [K]
      split_ifs
      · exact (Subgroup.commutator_le.mpr fun z hz w _ =>
          commutatorElement_mem_normal_left Z hz w).trans hZlt.le
      · exact le_rfl
      · exact hNder.trans hZlt.le
    have hKleH : K ≤ H := hKleN.trans hNH
    -- Quotient by K and apply IH!
    let qK : G →* G ⧸ K := QuotientGroup.mk' K
    have hqK_surj : Surjective qK := QuotientGroup.mk'_surjective K
    let Hbar : Subgroup (G ⧸ K) := H.map qK
    haveI : Hbar.Normal := Subgroup.Normal.map ‹H.Normal› qK hqK_surj
    haveI : Group.IsSolvable Hbar :=
      Group.isSolvable_of_surjective (qK.subgroupMap_surjective H)
    have hHbar_card : Nat.card Hbar ≤ n := by
      let KH : Subgroup H := K.subgroupOf H
      haveI : KH.Normal := Subgroup.normal_subgroupOf
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup KH
      have hqeq : Nat.card (H ⧸ KH) = Nat.card Hbar := by
        let f : H →* Hbar :=
          { toFun := fun x => ⟨qK x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one qK)
            map_mul' := fun a b => Subtype.ext (map_mul qK a.1 b.1) }
        have hf_surj : Surjective f := by
          rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hf_ker : f.ker = KH := by
          ext x
          rw [MonoidHom.mem_ker]
          change (⟨qK x.1, _⟩ : Hbar) = 1 ↔ x.1 ∈ K
          rw [Subtype.ext_iff]
          exact QuotientGroup.eq_one_iff x.1
        rw [← hf_ker]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
      have hKH_card : Nat.card KH = Nat.card K := by
        let e : KH ≃ K :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hKleH y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Nat.card_congr e
      have hK_ge2 : 2 ≤ Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hKne
      rw [hqeq, hKH_card] at hlag
      have hHbar_pos : 0 < Nat.card Hbar := Nat.card_pos
      have hlt : Nat.card Hbar < Nat.card H := by
        calc Nat.card Hbar = Nat.card Hbar * 1 := (mul_one _).symm
          _ < Nat.card Hbar * Nat.card K := Nat.mul_lt_mul_of_pos_left (by omega) hHbar_pos
          _ = Nat.card H := hlag.symm
      omega
    have hHbar_comm : ⁅Hbar, (⊤ : Subgroup (G ⧸ K))⁆ = Hbar := by
      have htop : (⊤ : Subgroup G).map qK = ⊤ := Subgroup.map_top_of_surjective qK hqK_surj
      rw [← htop, ← Subgroup.map_commutator, hHcomm]
    have hqg : Subgroup.closure (Set.range (qK ∘ g)) = ⊤ := by
      rw [Set.range_comp, ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective qK hqK_surj]
    -- Apply IH to Hbar in G ⧸ K!
    obtain ⟨ubar, hubar_prod, hubar_gen⟩ :=
      ih (G ⧸ K) Hbar hHbar_card hHbar_comm (qK ∘ g) hqg (qK h) ⟨h, hh, rfl⟩
    -- Lift ubar i j to u i j : H!
    have hu_ex : ∀ (i : Fin 3) (j : Fin m), ∃ x : H, qK x.1 = (ubar i j : G ⧸ K) := fun i j => by
      obtain ⟨x, hx, hxq⟩ := (ubar i j).2
      exact ⟨⟨x, hx⟩, hxq⟩
    choose u hu using hu_ex
    -- Compute κ = h * (∏_i commProd (u i) gRep)⁻¹ ∈ K!
    let prodU : G := listProd (fun i : Fin 3 => commProd (fun j => (u i j : G)) gRep)
    let κ : G := h * prodU⁻¹
    have hκK : κ ∈ K := by
      rw [← QuotientGroup.eq_one_iff]
      change qK (h * prodU⁻¹) = 1
      rw [map_mul, map_inv]
      have hprod_eq : qK prodU = qK h := by
        dsimp only [prodU]
        rw [map_listProd]
        have hcomp : (fun i : Fin 3 => qK (commProd (fun j => (u i j : G)) gRep)) =
            (fun i : Fin 3 => commProd (fun j => (ubar i j : G ⧸ K)) (fun j => (qK ∘ g) ⟨j.1 % d, Nat.mod_lt j.1 hd_pos⟩)) := by
          funext i
          rw [map_commProd qK]
          congr 1
          · funext j; exact hu i j
        rw [hcomp, hubar_prod]
      rw [hprod_eq, mul_inv_cancel]
    -- Set up w i, y i j, t i j and the generating hypotheses modulo K!
    let w : Fin 3 → G := fun i => prefixProd (fun r => commProd (fun j => (u r j : G)) gRep) i
    let y : Fin 3 → Fin m → G := fun i j =>
      MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j) (gRep j)
    let t : Fin 3 → Fin m → G := fun i j =>
      MulAut.conj (hPrefix gRep j * (u i j : G)) (gRep j)
    have hK_gen_tau : ∀ i : Fin 3,
        K ⊔ Subgroup.closure (Set.range fun j => MulAut.conj (tau gRep (fun r => (u i r : G)) j) (gRep j)) = ⊤ := by
      intro i
      have hmap : (Subgroup.closure (Set.range fun j =>
          MulAut.conj (tau gRep (fun r => (u i r : G)) j) (gRep j))).map qK = ⊤ := by
        rw [MonoidHom.map_closure, ← Set.range_comp]
        have hfeq : (qK ∘ fun j => MulAut.conj (tau gRep (fun r => (u i r : G)) j) (gRep j)) =
            (fun j => MulAut.conj (tau (fun r => (qK ∘ g) ⟨r.1 % d, Nat.mod_lt r.1 hd_pos⟩)
              (fun r => (ubar i r : G ⧸ K)) j) ((qK ∘ g) ⟨j.1 % d, Nat.mod_lt j.1 hd_pos⟩)) := by
          funext j
          change qK (tau gRep (fun r => (u i r : G)) j * gRep j * (tau gRep (fun r => (u i r : G)) j)⁻¹) = _
          rw [map_mul, map_mul, map_inv]
          have htau_q : qK (tau gRep (fun r => (u i r : G)) j) =
              tau (fun r => (qK ∘ g) ⟨r.1 % d, Nat.mod_lt r.1 hd_pos⟩) (fun r => (ubar i r : G ⧸ K)) j := by
            unfold tau prefixProd
            rw [map_mul, hu i j]
            congr 1
            rw [map_list_prod]
            congr 1
            rw [List.map_take, List.map_ofFn]
            congr 2; funext r; dsimp only [Function.comp_apply]
            rw [map_commutatorElement, hu i r]
          rw [htau_q]; rfl
        rw [hfeq]
        exact hubar_gen i
      rw [eq_top_iff]; intro x _
      have hx : qK x ∈ (Subgroup.closure _).map qK := hmap ▸ Subgroup.mem_top (qK x)
      obtain ⟨x', hx', hxx'⟩ := hx
      have hd : x * x'⁻¹ ∈ K := by
        rw [← QuotientGroup.eq_one_iff]; change qK (x * x'⁻¹) = 1
        rw [map_mul, map_inv, hxx', mul_inv_cancel]
      have hx_eq : x = (x * x'⁻¹) * x' := by group
      rw [hx_eq]
      exact (K ⊔ _).mul_mem (Subgroup.mem_sup_left hd) (Subgroup.mem_sup_right hx')
    have hK_gen_t : ∀ i : Fin 3, K ⊔ Subgroup.closure (Set.range (t i)) = ⊤ := fun i => by
      have h312 := lemma_3_12 gRep (fun r => (u i r : G))
      rw [← h312]
      exact hK_gen_tau i
    have hK_gen_y : ∀ i : Fin 3, K ⊔ Subgroup.closure (Set.range (y i)) = ⊤ := fun i => by
      have hconj : (K ⊔ Subgroup.closure (Set.range fun j =>
          MulAut.conj (tau gRep (fun r => (u i r : G)) j) (gRep j))).map (MulAut.conj (w i)).toMonoidHom =
          K ⊔ Subgroup.closure (Set.range (y i)) := by
        rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp]
        congr 1
        · ext x; constructor
          · rintro ⟨z, hz, rfl⟩; exact hKn.conj_mem z hz (w i)
          · intro hx; exact ⟨(w i)⁻¹ * x * w i, hKn.conj_mem' x hx (w i), by change w i * ((w i)⁻¹ * x * w i) * (w i)⁻¹ = x; group⟩
        · congr 2; funext j; dsimp only [Function.comp_apply, y]; rw [map_mul, MulAut.mul_apply]; rfl
      rw [← hconj, hK_gen_tau i]
      exact Subgroup.map_top_of_surjective _ (MulAut.conj (w i)).surjective
    -- Helper: given a : Fin 3 → Fin m → N such that b = conj (w * tau) a solves ∏ commProd (b i) (y i) = κ
    -- and c = conj (hPrefix * u) a satisfies closure (range (conj (c i) (t i))) = ⊤, produce v = u * a!
    have hfinish : ∀ a : Fin 3 → Fin m → N,
        listProd (fun i : Fin 3 =>
          commProd (fun j => MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j) (a i j : G)) (y i)) = κ →
        (∀ i : Fin 3, Subgroup.closure (Set.range fun j =>
          MulAut.conj (MulAut.conj (hPrefix gRep j * (u i j : G)) (a i j : G)) (t i j)) = ⊤) →
        ∃ v : Fin 3 → Fin m → H,
          listProd (fun i : Fin 3 => commProd (fun j => (v i j : G)) gRep) = h ∧
          ∀ i : Fin 3, Subgroup.closure (Set.range fun j =>
            MulAut.conj (tau gRep (fun j => (v i j : G)) j) (gRep j)) = ⊤ := by
      intro a hsol hgen
      let v : Fin 3 → Fin m → H := fun i j => ⟨(u i j : G) * (a i j : G), H.mul_mem (u i j).2 (hNH (a i j).2)⟩
      refine ⟨v, ?_, fun i => ?_⟩
      · have h311 := lemma_3_11_multi (fun i j => (u i j : G)) (fun i j => (a i j : G)) gRep
        change listProd (fun i => commProd (fun j => (v i j : G)) gRep) * prodU⁻¹ =
          listProd (fun i : Fin 3 =>
            commProd (fun j => MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j) (a i j : G)) (y i)) at h311
        rw [hsol] at h311
        exact mul_inv_eq_iff_eq_mul.mp (h311.trans rfl) |> fun h1 => by
          dsimp [κ] at h1; rw [h1]; group
      · rw [lemma_3_12 gRep (fun j => (v i j : G))]
        convert hgen i using 2
        ext x; constructor <;> rintro ⟨j, rfl⟩ <;> refine ⟨j, ?_⟩
        · dsimp only [v, t]; simp only [MulAut.conj_apply]; group
        · dsimp only [v, t]; simp only [MulAut.conj_apply]; group
    -- Helper: u i j, commProd (u r) gRep, tau gRep (u i) j, w i all lie in H!
    have hcommU_H : ∀ r : Fin 3, commProd (fun j => (u r j : G)) gRep ∈ H := fun r => by
      dsimp [commProd]
      have : ∀ (s : ℕ) (f : Fin s → G), (∀ j, f j ∈ H) → listProd f ∈ H := by
        intro s; induction s with
        | zero => intro _ _; exact H.one_mem
        | succ s ihs => intro f hf; rw [listProd_succ']; exact H.mul_mem (ihs _ fun j => hf j.castSucc) (hf (Fin.last s))
      apply this; intro j; exact commutatorElement_mem_normal_left H (u r j).2 (gRep j)
    have hw_H : ∀ i : Fin 3, w i ∈ H := fun i => by
      dsimp [w, prefixProd]
      apply Subgroup.list_prod_mem
      intro x hx
      have hx' := List.mem_of_mem_take hx
      rw [List.mem_ofFn] at hx'
      obtain ⟨r, rfl⟩ := hx'
      exact hcommU_H r
    have htau_H : ∀ (i : Fin 3) (j : Fin m), tau gRep (fun r => (u i r : G)) j ∈ H := fun i j => by
      dsimp [tau, prefixProd]
      refine H.mul_mem (Subgroup.list_prod_mem _ fun x hx => ?_) (u i j).2
      have hx' := List.mem_of_mem_take hx
      rw [List.mem_ofFn] at hx'
      obtain ⟨r, rfl⟩ := hx'
      exact commutatorElement_mem_normal_left H (u i r).2 (gRep r)
    -- Now split into Case 3.3.1 (`[Z, G] ≠ 1`) vs Cases 3.3.2 & 3.3.3 (`[Z, G] = 1`)!
    by_cases hZG : ⁅Z, (⊤ : Subgroup G)⁆ ≠ ⊥
    · -- Case 3.3.1: K = ⁅Z, ⊤⁆ ≠ ⊥!
      have hK_eq : K = ⁅Z, (⊤ : Subgroup G)⁆ := if_pos hZG
      have hZab : ⁅Z, Z⁆ = ⊥ := eq_bot_iff.mpr (hZH ▸ Subgroup.commutator_mono le_rfl (hZlt.le.trans hNH))
      obtain ⟨z0, hz0⟩ := abelian_commutator_eq_commProd Z hZab g (by rw [hg, sup_top_eq]) κ (hK_eq ▸ hκK)
      -- Pad z0 : Fin d → Z to b0 : Fin m → Z (`z0 j` for `j < d`, `1` for `j ≥ d`)
      let b : Fin 3 → Fin m → Z := fun i j =>
        if i = 0 then if hj : j.1 < d then z0 ⟨j.1, hj⟩ else 1 else 1
      -- Define a i j := (MulAut.conj (w i * tau gRep (u i) j))⁻¹ (b i j) ∈ Z ≤ N!
      let a : Fin 3 → Fin m → N := fun i j =>
        ⟨(MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j)).symm (b i j : G),
          hZlt.le (hZn.conj_mem' (b i j).1 (b i j).2 _)⟩
      apply hfinish a
      · -- Check listProd (commProd (b i) (y i)) = κ!
        have hb_eq : ∀ i j, MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j) (a i j : G) = (b i j : G) :=
          fun i j => MulEquiv.apply_symm_apply _ _
        simp_rw [hb_eq]
        -- Since [Z, H] = 1 and w i * tau ∈ H, ⁅b i j, y i j⁆ = ⁅b i j, gRep j⁆!
        have hcomm_y : ∀ (i : Fin 3) (j : Fin m), ⁅(b i j : G), y i j⁆ = ⁅(b i j : G), gRep j⁆ := by
          intro i j
          set h0 : G := w i * tau gRep (fun r => (u i r : G)) j
          have hh0 : h0 ∈ H := H.mul_mem (hw_H i) (htau_H i j)
          have hcommZ : ∀ z ∈ Z, h0 * z = z * h0 := fun z hz =>
            (commutatorElement_eq_one_iff_mul_comm.mp
              (Subgroup.mem_bot.mp (hZH ▸ Subgroup.commutator_mem_commutator hz hh0))).symm
          have hbgZ : ⁅(b i j : G), gRep j⁆ ∈ Z := commutatorElement_mem_normal_left Z (b i j).2 (gRep j)
          dsimp only [y]
          have h1 : (b i j : G) = h0 * (b i j : G) * h0⁻¹ := by
            rw [hcommZ _ (b i j).2]; group
          calc ⁅(b i j : G), h0 * gRep j * h0⁻¹⁆
              = ⁅h0 * (b i j : G) * h0⁻¹, h0 * gRep j * h0⁻¹⁆ := by rw [← h1]
            _ = h0 * ⁅(b i j : G), gRep j⁆ * h0⁻¹ := by simp only [commutatorElement_def]; group
            _ = (⁅(b i j : G), gRep j⁆ * h0) * h0⁻¹ := by rw [hcommZ _ hbgZ]
            _ = ⁅(b i j : G), gRep j⁆ := by group
        have h0_eq : commProd (fun j => (b 0 j : G)) (y 0) = κ := by
          unfold commProd
          simp_rw [hcomm_y 0]
          -- First d terms are ⁅z0 j, g j⁆, remaining m - d terms are 1!
          have hd_le_m : d ≤ m := Nat.le_mul_of_pos_right d hk_pos
          have hsplit : ∀ (r : ℕ) (f : Fin r → G) (p : ℕ) (hp : p ≤ r),
              (∀ j : Fin r, p ≤ j.1 → f j = 1) →
              listProd f = listProd (fun j : Fin p => f ⟨j.1, lt_of_lt_of_le j.2 hp⟩) := by
            intro r; induction r with
            | zero =>
              intro f p hp _
              have hp0 : p = 0 := Nat.le_zero.mp hp
              subst hp0; rfl
            | succ r ihr =>
              intro f p hp htail
              by_cases hpr : p = r + 1
              · subst hpr; rfl
              · have hple : p ≤ r := by omega
                rw [listProd_succ', htail (Fin.last r) (by simp; omega), mul_one]
                exact ihr (fun j => f j.castSucc) p hple (fun j hj => htail j.castSucc hj)
          rw [hsplit m _ d hd_le_m (fun j hj => by
            have hnot : ¬(j.1 < d) := not_lt.mpr hj
            simp [b, hnot])]
          have hmatch : (fun j : Fin d => ⁅(b 0 ⟨j.1, lt_of_lt_of_le j.2 hd_le_m⟩ : G),
              gRep ⟨j.1, lt_of_lt_of_le j.2 hd_le_m⟩⁆) = fun j : Fin d => ⁅(z0 j : G), g j⁆ := by
            funext j
            dsimp only [b, gRep]
            simp only [↓reduceIte, j.2, ↓reduceDIte]
            congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt j.2
          rw [hmatch]
          exact hz0
        have h1_eq : commProd (fun j => (b 1 j : G)) (y 1) = 1 := by
          unfold commProd; simp_rw [hcomm_y 1]
          have : ∀ (r : ℕ) (f : Fin r → G), listProd (fun j => ⁅(1 : G), f j⁆) = 1 := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r ihr => intro f; rw [listProd_succ', ihr, commutatorElement_one_left, mul_one]
          exact this m gRep
        have h2_eq : commProd (fun j => (b 2 j : G)) (y 2) = 1 := by
          unfold commProd; simp_rw [hcomm_y 2]
          have : ∀ (r : ℕ) (f : Fin r → G), listProd (fun j => ⁅(1 : G), f j⁆) = 1 := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r ihr => intro f; rw [listProd_succ', ihr, commutatorElement_one_left, mul_one]
          exact this m gRep
        change listProd (fun i : Fin 3 => commProd (fun j => (b i j : G)) (y i)) = κ
        rw [listProd_succ, listProd_succ, listProd_succ, listProd_zero]
        change commProd (fun j => (b 0 j : G)) (y 0) *
          (commProd (fun j => (b 1 j : G)) (y 1) * (commProd (fun j => (b 2 j : G)) (y 2) * 1)) = κ
        rw [h0_eq, h1_eq, h2_eq]; group
      · -- Generating condition: c i j ∈ Z, and Z ≤ Φ(G) (hypercentral_sup_eq_top)!
        intro i
        apply hypercentral_sup_eq_top nZ G Z _ hZcommG hnZ
        have hKleZ : K ≤ Z := by
          rw [hK_eq, Subgroup.commutator_le]
          intro z hz w _; exact commutatorElement_mem_normal_left Z hz w
        have hZgen : Z ⊔ Subgroup.closure (Set.range (t i)) = ⊤ :=
          top_unique (hK_gen_t i ▸ sup_le_sup_right hKleZ _)
        apply top_unique
        rw [← hZgen]
        refine sup_le le_sup_left ?_
        rw [Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        have hcZ : MulAut.conj (hPrefix gRep j * (u i j : G)) (a i j : G) ∈ Z := by
          have haZ : (a i j : G) ∈ Z := hZn.conj_mem' (b i j).1 (b i j).2 _
          exact hZn.conj_mem _ haZ _
        set c0 := MulAut.conj (hPrefix gRep j * (u i j : G)) (a i j : G)
        have h1 : MulAut.conj c0 (t i j) ∈ Z ⊔ Subgroup.closure (Set.range fun j =>
            MulAut.conj (MulAut.conj (hPrefix gRep j * (u i j : G)) (a i j : G)) (t i j)) :=
          Subgroup.mem_sup_right (Subgroup.subset_closure ⟨j, rfl⟩)
        have h2 : c0⁻¹ * (c0 * t i j * c0⁻¹) * c0 = t i j := by group
        rw [← h2]
        exact (Z ⊔ _).mul_mem ((Z ⊔ _).mul_mem (Subgroup.mem_sup_left (Z.inv_mem hcZ)) h1) (Subgroup.mem_sup_left hcZ)
    · -- Cases 3.3.2 & 3.3.3: [Z, G] = 1!
      push Not at hZG
      have hK_eq : K = if ⁅N, N⁆ = ⊥ then N else ⁅N, N⁆ := if_neg (not_not.mpr hZG)
      have hZmax : ∀ L : Subgroup G, L.Normal → L < N → L ≤ Z := by
        intro L hLn hLlt
        have hnorm : (Z ⊔ L).Normal := inferInstance
        rcases hchief (Z ⊔ L) hnorm le_sup_left (sup_le hZlt.le hLlt.le) with heq | heq
        · exact le_sup_right.trans heq.le
        · -- Impossible: if Z ⊔ L = N and [Z, G] = 1, then N = [N, G] = [Z ⊔ L, G] = [L, G] ≤ L < N!
          exfalso
          have hcommL : ⁅N, (⊤ : Subgroup G)⁆ ≤ L := by
            rw [← heq, Subgroup.commutator_le]
            intro x hx w _
            obtain ⟨z, hz, l, hl, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
            have hcz : ⁅z, w⁆ = 1 :=
              Subgroup.mem_bot.mp (hZG ▸ Subgroup.commutator_mem_commutator hz (Subgroup.mem_top w))
            have hid : ⁅z * l, w⁆ = (z * ⁅l, w⁆ * z⁻¹) * ⁅z, w⁆ := by
              simp only [commutatorElement_def]; group
            rw [hid, hcz, mul_one]
            have hlw : ⁅l, w⁆ ∈ L := commutatorElement_mem_normal_left L hl w
            exact hLn.conj_mem _ hlw z
          rw [hNcomm] at hcommL
          exact not_le_of_gt hLlt hcommL
      -- Step A: Apply prop_7_1 to get κs : Fin 3 → N with large fibers!
      have hK_iff : (⁅N, N⁆ = ⊥ → K = N) ∧ (⁅N, N⁆ ≠ ⊥ → K = ⁅N, N⁆) :=
        ⟨fun h => by rw [hK_eq, if_pos h], fun h => by rw [hK_eq, if_neg h]⟩
      obtain ⟨κs, hκs_prod, hκs_fib⟩ :=
        prop_7_1 d m g hg N Z hZlt hNcomm hZmax hZG hchief hNder K hK_iff y hK_gen_y ⟨κ, hκK⟩
      -- Step B: Apply Part 2 (exists_small_centralizer + abelian_lifting_bound) in G ⧸ Z!
      let qZ : G →* G ⧸ Z := QuotientGroup.mk' Z
      have hqZ_surj : Surjective qZ := QuotientGroup.mk'_surjective Z
      let Mbar : Subgroup (G ⧸ Z) := N.map qZ
      haveI : Mbar.Normal := Subgroup.Normal.map hNn qZ hqZ_surj
      have hMbar_ab : ⁅Mbar, Mbar⁆ = ⊥ := by
        rw [eq_bot_iff, Subgroup.commutator_le]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [← map_commutatorElement, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact hNder (Subgroup.commutator_mem_commutator ha hb)
      have hMbar_ne : Mbar ≠ ⊥ := fun hbot =>
        not_le_of_gt hZlt (by rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot)
      have hMbar_min : Mbar ≠ ⊥ ∧ ∀ L : Subgroup (G ⧸ Z), L.Normal → L ≤ Mbar → L = ⊥ ∨ L = Mbar := by
        refine ⟨hMbar_ne, fun L hLn hLM => ?_⟩
        let L' : Subgroup G := L.comap qZ
        have hL'n : L'.Normal := inferInstance
        have hZL' : Z ≤ L' := fun z hz => by
          have hqz : qZ z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
          change qZ z ∈ L; rw [hqz]; exact L.one_mem
        have hL'N : L' ≤ N := fun x hx => by
          have hxM : qZ x ∈ N.map qZ := hLM hx
          obtain ⟨y0, hy0, hyq⟩ := hxM
          have hd : y0⁻¹ * x ∈ Z := by
            rw [← QuotientGroup.eq_one_iff]; change qZ (y0⁻¹ * x) = 1
            rw [map_mul, map_inv, hyq, inv_mul_cancel]
          have hxeq : x = y0 * (y0⁻¹ * x) := by group
          rw [hxeq]; exact N.mul_mem hy0 (hZlt.le hd)
        rcases hchief L' hL'n hZL' hL'N with hZ' | hN'
        · left
          rw [← Subgroup.map_comap_eq_self_of_surjective hqZ_surj L]
          change L'.map qZ = ⊥
          rw [hZ']
          exact (Subgroup.map_eq_bot_iff Z).mpr (by simp [qZ])
        · right
          rw [← Subgroup.map_comap_eq_self_of_surjective hqZ_surj L]
          change L'.map qZ = Mbar
          rw [hN']
      have hMbar_cent_bot : Mbar ⊓ Subgroup.center (G ⧸ Z) = ⊥ := by
        rcases hMbar_min.2 (Mbar ⊓ Subgroup.center (G ⧸ Z)) inferInstance inf_le_left with hbot | heq
        · exact hbot
        · exfalso
          have hMleZ : Mbar ≤ Subgroup.center (G ⧸ Z) := heq ▸ inf_le_right
          have hcomm_bot : ⁅Mbar, (⊤ : Subgroup (G ⧸ Z))⁆ = ⊥ :=
            Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hMleZ
          have htop : (⊤ : Subgroup G).map qZ = ⊤ := Subgroup.map_top_of_surjective qZ hqZ_surj
          rw [← htop, ← Subgroup.map_commutator, hNcomm] at hcomm_bot
          exact hMbar_ne hcomm_bot
      have hqgZ : Subgroup.closure (Set.range (qZ ∘ g)) = ⊤ := by
        rw [Set.range_comp, ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective qZ hqZ_surj]
      obtain ⟨i0, hi0⟩ := exists_small_centralizer Mbar hMbar_ne hMbar_cent_bot hd_pos (qZ ∘ g) hqgZ
      -- Card isomorphism Mbar ≃ N ⧸ Z.subgroupOf N
      have hcard_Mbar : Nat.card Mbar = Nat.card (N ⧸ Z.subgroupOf N) := by
        let f : N →* Mbar :=
          { toFun := fun x => ⟨qZ x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one qZ)
            map_mul' := fun a b => Subtype.ext (map_mul qZ a.1 b.1) }
        have hf_surj : Surjective f := by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hf_ker : f.ker = Z.subgroupOf N := by
          ext x; rw [MonoidHom.mem_ker]
          change (⟨qZ x.1, _⟩ : Mbar) = 1 ↔ x.1 ∈ Z
          rw [Subtype.ext_iff]; exact QuotientGroup.eq_one_iff x.1
        rw [← hf_ker]
        exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv).symm
      -- Pick J = {j : Fin m | j.1 % d = i0.1}, which has card = k!
      let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.1 % d = i0.1
      have hJ_card : k ≤ J.card := by
        let emb : Fin k → Fin m := fun r => ⟨r.1 * d + i0.1, by
          have hr : r.1 < k := r.2
          have hi : i0.1 < d := i0.2
          have : r.1 * d + i0.1 < (r.1 + 1) * d := by nlinarith
          have : (r.1 + 1) * d ≤ k * d := Nat.mul_le_mul_right d hr
          dsimp [m]; nlinarith⟩
        have hemb_inj : Injective emb := by
          intro r₁ r₂ hr
          have hval : r₁.1 * d + i0.1 = r₂.1 * d + i0.1 := congrArg Fin.val hr
          have hmul : r₁.1 * d = r₂.1 * d := by omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos hmul)
        have hemb_mem : ∀ r : Fin k, emb r ∈ J := fun r => by
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, emb]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i0.2]
        have hsub : Finset.univ.image emb ⊆ J := fun x hx => by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hemb_mem r
        calc k = (Finset.univ : Finset (Fin k)).card := by simp
          _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
          _ ≤ J.card := Finset.card_le_card hsub
      -- For each block i : Fin 3, find b i ∈ Fib_i \ Bad_b!
      have hgood_block : ∀ i : Fin 3, ∃ a_i : Fin m → N,
          commProd (fun j => MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j) (a_i j : G)) (y i) = (κs i : G) ∧
          Subgroup.closure (Set.range fun j =>
            MulAut.conj (MulAut.conj (hPrefix gRep j * (u i j : G)) (a_i j : G)) (t i j)) = ⊤ := by
        intro i
        let tbar : Fin m → G ⧸ Z := fun j => qZ (t i j)
        have htbar_gen : Mbar ⊔ Subgroup.closure (Set.range tbar) = ⊤ := by
          have h1 : (N ⊔ Subgroup.closure (Set.range (t i))).map qZ = Mbar ⊔ Subgroup.closure (Set.range tbar) := by
            rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp]; rfl
          rw [← h1]
          have htopN : N ⊔ Subgroup.closure (Set.range (t i)) = ⊤ :=
            top_unique (hK_gen_t i ▸ sup_le_sup_right hKleN _)
          rw [htopN]
          exact Subgroup.map_top_of_surjective qZ hqZ_surj
        have hJ_bound : ∀ j ∈ J,
            Nat.card (centralizerIn Mbar (tbar j)) ^ d * Nat.card Mbar ≤ Nat.card Mbar ^ d := by
          intro j hj
          have hmod : j.1 % d = i0.1 := (Finset.mem_filter.mp hj).2
          have hgrep : gRep j = g i0 := by dsimp [gRep]; congr 1; exact Fin.ext hmod
          have hconj : tbar j = MulAut.conj (qZ (hPrefix gRep j * (u i j : G))) (qZ (g i0)) := by
            dsimp [tbar, t]
            rw [hgrep]
            change qZ ((hPrefix gRep j * (u i j : G)) * g i0 * (hPrefix gRep j * (u i j : G))⁻¹) = _
            rw [map_mul, map_mul, map_inv]
          rw [hconj, card_centralizerIn_conj]
          exact hi0
        have hBadM := abelian_lifting_bound Mbar hMbar_ab hMbar_min (qZ ∘ g) hqgZ tbar htbar_gen J hJ_card hJ_bound
        -- Lift Bad_M to Bad_c ⊆ Fin m → N!
        let Bad_M : Set (Fin m → Mbar) :=
          {c | Subgroup.closure (Set.range fun j => MulAut.conj (c j : G ⧸ Z) (tbar j)) ≠ ⊤}
        let Bad_c : Set (Fin m → N) :=
          {c | Subgroup.closure (Set.range fun j => MulAut.conj (c j : G) (t i j)) ≠ ⊤}
        let qM : (Fin m → N) → (Fin m → Mbar) := fun c j => ⟨qZ (c j).1, ⟨(c j).1, (c j).2, rfl⟩⟩
        have hBad_c_eq : Bad_c = {c | qM c ∈ Bad_M} := by
          ext c
          change (Subgroup.closure (Set.range fun j => MulAut.conj (c j : G) (t i j)) ≠ ⊤) ↔
            (Subgroup.closure (Set.range fun j => MulAut.conj (qZ (c j : G)) (tbar j)) ≠ ⊤)
          apply not_iff_not.mpr
          constructor
          · intro htop
            have hmap : (Subgroup.closure (Set.range fun j => MulAut.conj (c j : G) (t i j))).map qZ =
                Subgroup.closure (Set.range fun j => MulAut.conj (qZ (c j : G)) (tbar j)) := by
              rw [MonoidHom.map_closure, ← Set.range_comp]
              have hfeq : (qZ ∘ fun j => MulAut.conj (c j : G) (t i j)) =
                  (fun j => MulAut.conj (qZ (c j : G)) (tbar j)) := funext fun j => by
                dsimp only [Function.comp_apply, tbar]
                rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
              rw [hfeq]
            rw [← hmap, htop]
            exact Subgroup.map_top_of_surjective qZ hqZ_surj
          · intro htop
            apply hypercentral_sup_eq_top nZ G Z _ hZcommG hnZ
            rw [eq_top_iff]; intro x _
            have hmap : (Subgroup.closure (Set.range fun j => MulAut.conj (c j : G) (t i j))).map qZ = ⊤ := by
              rw [MonoidHom.map_closure, ← Set.range_comp]
              have hfeq : (qZ ∘ fun j => MulAut.conj (c j : G) (t i j)) =
                  (fun j => MulAut.conj (qZ (c j : G)) (tbar j)) := funext fun j => by
                dsimp only [Function.comp_apply, tbar]
                rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
              rw [hfeq]; exact htop
            have hx : qZ x ∈ (Subgroup.closure _).map qZ := hmap ▸ Subgroup.mem_top (qZ x)
            obtain ⟨x', hx', hxx'⟩ := hx
            have hd : x * x'⁻¹ ∈ Z := by
              rw [← QuotientGroup.eq_one_iff]; change qZ (x * x'⁻¹) = 1
              rw [map_mul, map_inv, hxx', mul_inv_cancel]
            have hx_eq : x = (x * x'⁻¹) * x' := by group
            rw [hx_eq]
            exact (Z ⊔ _).mul_mem (Subgroup.mem_sup_left hd) (Subgroup.mem_sup_right hx')
        -- Count Bad_c.ncard = Bad_M.ncard * Nat.card Z ^ m!
        have hBad_c_card : Bad_c.ncard = Bad_M.ncard * Nat.card Z ^ m := by
          have hqM_surj : Surjective qM := fun v => by
            choose a ha_mem ha_eq using fun j : Fin m => (v j).2
            exact ⟨fun j => ⟨a j, ha_mem j⟩, funext fun j => Subtype.ext (ha_eq j)⟩
          choose sec hsec using hqM_surj
          let e : Bad_M × (Fin m → Z) ≃ Bad_c :=
            { toFun := fun p => ⟨fun j => ⟨(sec p.1.1 j : G) * (p.2 j : G), N.mul_mem (sec p.1.1 j).2 (hZlt.le (p.2 j).2)⟩, by
                rw [hBad_c_eq]
                have hqeq : qM (fun j => ⟨(sec p.1.1 j : G) * (p.2 j : G), N.mul_mem (sec p.1.1 j).2 (hZlt.le (p.2 j).2)⟩) = p.1.1 := by
                  funext j; apply Subtype.ext
                  change qZ ((sec p.1.1 j : G) * (p.2 j : G)) = (p.1.1 j : G ⧸ Z)
                  have hqz : qZ (p.2 j).1 = 1 := (QuotientGroup.eq_one_iff (p.2 j).1).mpr (p.2 j).2
                  rw [map_mul, hqz, mul_one]
                  exact congrArg Subtype.val (congrFun (hsec p.1.1) j)
                change qM (fun j => ⟨(sec p.1.1 j : G) * (p.2 j : G), _⟩) ∈ Bad_M
                rw [hqeq]; exact p.1.2⟩
              invFun := fun c =>
                ⟨⟨qM c.1, (Set.ext_iff.mp hBad_c_eq c.1).mp c.2⟩, fun j => ⟨(sec (qM c.1) j : G)⁻¹ * (c.1 j : G), by
                  rw [← QuotientGroup.eq_one_iff]
                  change qZ ((sec (qM c.1) j : G)⁻¹ * (c.1 j : G)) = 1
                  have hq : qZ (sec (qM c.1) j).1 = qZ (c.1 j).1 :=
                    congrArg Subtype.val (congrFun (hsec (qM c.1)) j)
                  rw [map_mul, map_inv, hq, inv_mul_cancel]⟩⟩
              left_inv := by
                rintro ⟨⟨v, hv⟩, z⟩
                have hqeq : qM (fun j => ⟨(sec v j : G) * (z j : G), N.mul_mem (sec v j).2 (hZlt.le (z j).2)⟩) = v := by
                  funext j; apply Subtype.ext
                  change qZ ((sec v j : G) * (z j : G)) = (v j : G ⧸ Z)
                  have hqz : qZ (z j).1 = 1 := (QuotientGroup.eq_one_iff (z j).1).mpr (z j).2
                  rw [map_mul, hqz, mul_one]
                  exact congrArg Subtype.val (congrFun (hsec v) j)
                apply Prod.ext
                · exact Subtype.ext hqeq
                · funext j; apply Subtype.ext
                  change (sec (qM _) j : G)⁻¹ * ((sec v j : G) * (z j : G)) = (z j : G)
                  rw [hqeq]; group
              right_inv := by
                rintro ⟨c, hc⟩
                apply Subtype.ext; funext j; apply Subtype.ext; group }
          rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_prod, Nat.card_coe_set_eq,
            Nat.card_fun, Nat.card_fin]
        -- Bijection e_bc : (Fin m → N) ≃ (Fin m → N) from b_i to c_i (via a_i)!
        let e_ab : (Fin m → N) ≃ (Fin m → N) :=
          { toFun := fun a j => ⟨MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j) (a j : G),
              hNn.conj_mem (a j).1 (a j).2 _⟩
            invFun := fun b j => ⟨(MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j)).symm (b j : G),
              hNn.conj_mem' (b j).1 (b j).2 _⟩
            left_inv := fun a => funext fun j => Subtype.ext (MulEquiv.symm_apply_apply _ _)
            right_inv := fun b => funext fun j => Subtype.ext (MulEquiv.apply_symm_apply _ _) }
        let e_ac : (Fin m → N) ≃ (Fin m → N) :=
          { toFun := fun a j => ⟨MulAut.conj (hPrefix gRep j * (u i j : G)) (a j : G),
              hNn.conj_mem (a j).1 (a j).2 _⟩
            invFun := fun c j => ⟨(MulAut.conj (hPrefix gRep j * (u i j : G))).symm (c j : G),
              hNn.conj_mem' (c j).1 (c j).2 _⟩
            left_inv := fun a => funext fun j => Subtype.ext (MulEquiv.symm_apply_apply _ _)
            right_inv := fun c => funext fun j => Subtype.ext (MulEquiv.apply_symm_apply _ _) }
        let e_bc : (Fin m → N) ≃ (Fin m → N) := e_ab.symm.trans e_ac
        let Bad_b : Set (Fin m → N) := e_bc.symm '' Bad_c
        let Fib_b : Set (Fin m → N) := {b | commProd (fun j => (b j : G)) (y i) = (κs i : G)}
        have hBad_b_card : Bad_b.ncard = Bad_c.ncard := Set.ncard_image_of_injective _ e_bc.symm.injective
        -- Prove Bad_b.ncard < Fib_b.ncard by comparing d-th powers!
        have hN_card : Nat.card N = Nat.card Mbar * Nat.card Z := by
          rw [hcard_Mbar]
          have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf N)
          have hZeq : Nat.card (Z.subgroupOf N) = Nat.card Z := by
            let e : Z.subgroupOf N ≃ Z :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun z => ⟨⟨z.1, hZlt.le z.2⟩, z.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr e
          rwa [hZeq] at hlag
        have hBad_b_bound : Bad_b.ncard ^ d * Nat.card Mbar ^ k ≤
            Nat.card N ^ (m * d) * Nat.card Mbar ^ (d * d) := by
          rw [hBad_b_card, hBad_c_card, mul_pow]
          calc Bad_M.ncard ^ d * (Nat.card Z ^ m) ^ d * Nat.card Mbar ^ k
              = (Bad_M.ncard ^ d * Nat.card Mbar ^ k) * Nat.card Z ^ (m * d) := by rw [← pow_mul]; ring
            _ ≤ Nat.card Mbar ^ (m * d + d * d) * Nat.card Z ^ (m * d) := Nat.mul_le_mul_right _ hBadM
            _ = (Nat.card Mbar * Nat.card Z) ^ (m * d) * Nat.card Mbar ^ (d * d) := by
                rw [pow_add, mul_pow]; ring
            _ = Nat.card N ^ (m * d) * Nat.card Mbar ^ (d * d) := by rw [hN_card]
        have hFib_b_bound : Nat.card N ^ (m * d) ≤ Fib_b.ncard ^ d * Nat.card Mbar ^ (d * (d + 1)) := by
          have h1 := hκs_fib i
          rw [← hcard_Mbar] at h1
          have h2 := Nat.pow_le_pow_left h1 d
          rw [← pow_mul, mul_pow, ← pow_mul, mul_comm (d + 1) d] at h2
          exact h2
        have hMbar_gt1 : 1 < Nat.card Mbar := (Subgroup.one_lt_card_iff_ne_bot Mbar).mpr hMbar_ne
        have hFib_pos : 0 < Fib_b.ncard := by
          have h1 := hκs_fib i
          have hNpos : 0 < Nat.card N ^ m := pow_pos Nat.card_pos m
          by_contra h0
          have hEq0 : Fib_b.ncard = 0 := by omega
          change Nat.card N ^ m ≤ Fib_b.ncard * _ at h1
          rw [hEq0, zero_mul] at h1
          omega
        have hlt_pow : Nat.card Mbar ^ (2 * d * d + d) < Nat.card Mbar ^ k :=
          Nat.pow_lt_pow_right hMbar_gt1 (by dsimp [k]; omega)
        have hnot_sub : ¬ (Fib_b ⊆ Bad_b) := by
          intro hsub
          have hle_nc : Fib_b.ncard ≤ Bad_b.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          have hchain : Fib_b.ncard ^ d * Nat.card Mbar ^ k ≤ Fib_b.ncard ^ d * Nat.card Mbar ^ (2 * d * d + d) :=
            calc Fib_b.ncard ^ d * Nat.card Mbar ^ k
                ≤ Bad_b.ncard ^ d * Nat.card Mbar ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle_nc d)
              _ ≤ Nat.card N ^ (m * d) * Nat.card Mbar ^ (d * d) := hBad_b_bound
              _ ≤ (Fib_b.ncard ^ d * Nat.card Mbar ^ (d * (d + 1))) * Nat.card Mbar ^ (d * d) :=
                  Nat.mul_le_mul_right _ hFib_b_bound
              _ = Fib_b.ncard ^ d * Nat.card Mbar ^ (2 * d * d + d) := by
                  rw [mul_assoc, ← pow_add]
                  congr 2; ring
          have hle_p : Nat.card Mbar ^ k ≤ Nat.card Mbar ^ (2 * d * d + d) :=
            Nat.le_of_mul_le_mul_left hchain (pow_pos hFib_pos d)
          omega
        rw [Set.not_subset] at hnot_sub
        obtain ⟨b_i, hb_fib, hb_not_bad⟩ := hnot_sub
        let a_i : Fin m → N := e_ab.symm b_i
        refine ⟨a_i, ?_, ?_⟩
        · have heq : (fun j => MulAut.conj (w i * tau gRep (fun r => (u i r : G)) j) (a_i j : G)) =
              fun j => (b_i j : G) := funext fun j => congrArg Subtype.val (congrFun (e_ab.apply_symm_apply b_i) j)
          rw [heq]; exact hb_fib
        · by_contra hne_top
          apply hb_not_bad
          refine ⟨e_ac a_i, hne_top, ?_⟩
          dsimp only [e_bc, a_i]
          simp
      choose a ha_sol ha_gen using hgood_block
      apply hfinish a
      · rw [listProd_succ, listProd_succ, listProd_succ, listProd_zero]
        change commProd (fun j => MulAut.conj (w 0 * tau gRep (fun r => (u 0 r : G)) j) (a 0 j : G)) (y 0) *
          (commProd (fun j => MulAut.conj (w 1 * tau gRep (fun r => (u 1 r : G)) j) (a 1 j : G)) (y 1) *
          (commProd (fun j => MulAut.conj (w 2 * tau gRep (fun r => (u 2 r : G)) j) (a 2 j : G)) (y 2) * 1)) = κ
        rw [ha_sol 0, ha_sol 1, ha_sol 2, mul_one, ← mul_assoc, hκs_prod]
      · exact ha_gen

/-! ### Final Deduction of `H3` with `c = 1` -/

theorem h3_proved :
    ∀ d : ℕ, 2 ≤ d → ∃ k c : ℕ, ∀ (G : Type) [Group G] [Finite G],
      commutator G = ⊤ →
      (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
      ∀ R : Subgroup G, Maximal (fun N : Subgroup G => N.Normal ∧ Group.IsSolvable N) R →
      Nat.card (⁅R, R⁆ : Subgroup G) ≤
        c * ((⁅R, R⁆ : Subgroup G) ∩ commutatorSet G ^ k : Set G).ncard := by
  intro d hd
  let k0 := 2 * d * d + d + 1
  let m := d * k0
  refine ⟨3 * m + d, 1, ?_⟩
  intro G _ _ _ ⟨s, hs_card, hs_gen⟩ R hR
  haveI : R.Normal := hR.prop.1
  haveI : Group.IsSolvable R := hR.prop.2
  -- Pad s (of size ≤ d) to a tuple g : Fin d → G with closure (range g) = ⊤!
  have hg_ex : ∃ g : Fin d → G, Subgroup.closure (Set.range g) = ⊤ := by
    classical
    by_cases hs_empty : s = ∅
    · refine ⟨fun _ => 1, ?_⟩
      rw [hs_empty, Finset.coe_empty, Subgroup.closure_empty] at hs_gen
      exact top_unique (hs_gen ▸ bot_le)
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hs_empty
      let L := s.toList
      have hLlen : L.length ≤ d := by simpa [L] using hs_card
      let g : Fin d → G := fun i => L[i.1]?.getD x0
      refine ⟨g, top_unique ?_⟩
      rw [← hs_gen, Subgroup.closure_le]
      intro x hx
      have hxL : x ∈ L := Finset.mem_toList.mpr hx
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hxL
      have hidx_d : idx < d := lt_of_lt_of_le hidx hLlen
      exact Subgroup.subset_closure ⟨⟨idx, hidx_d⟩, by simp [g, hidx, hget]⟩
  obtain ⟨g, hg⟩ := hg_ex
  -- Stabilize iterComm R n to get H = [R,ₙ G] with [H, G] = H!
  obtain ⟨n, hn, hHcomm⟩ := iterComm_stabilizes R
  let H := iterComm R n
  haveI : H.Normal := iterComm_normal R n
  have hHleR : H ≤ R := iterComm_le_self R n
  haveI : Group.IsSolvable H :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hHleR)
  -- Show EVERY x ∈ ⁅R, R⁆ lies in commutatorSet G ^ (3 * m + d)!
  have hsub : ((⁅R, R⁆ : Subgroup G) : Set G) ⊆ commutatorSet G ^ (3 * m + d) := by
    intro x hx
    have hxRG : x ∈ ⁅R, (⊤ : Subgroup G)⁆ := Subgroup.commutator_mono le_rfl le_top hx
    obtain ⟨b, hb, a, rfl⟩ := lemma_3_4 R g hg n hn x hxRG
    obtain ⟨v, hv_prod, _⟩ := soluble_key_theorem d hd (Nat.card H) G H le_rfl hHcomm g hg b hb
    let gRep : Fin m → G := fun j => g ⟨j.1 % d, Nat.mod_lt j.1 (by omega)⟩
    have hb_mem : b ∈ commutatorSet G ^ (3 * m) := by
      rw [← hv_prod, listProd_succ, listProd_succ, listProd_succ, listProd_zero, mul_one]
      have h0 : commProd (fun j => (v 0 j : G)) gRep ∈ commutatorSet G ^ m := commProd_mem_pow _ _
      have h1 : commProd (fun j => (v 1 j : G)) gRep ∈ commutatorSet G ^ m := commProd_mem_pow _ _
      have h2 : commProd (fun j => (v 2 j : G)) gRep ∈ commutatorSet G ^ m := commProd_mem_pow _ _
      have h12 : commProd (fun j => (v 1 j : G)) gRep * commProd (fun j => (v 2 j : G)) gRep ∈
          commutatorSet G ^ (m + m) := by
        rw [pow_add]; exact Set.mul_mem_mul h1 h2
      have h012 : commProd (fun j => (v 0 j : G)) gRep *
          (commProd (fun j => (v 1 j : G)) gRep * commProd (fun j => (v 2 j : G)) gRep) ∈
          commutatorSet G ^ (m + (m + m)) := by
        rw [pow_add]; exact Set.mul_mem_mul h0 h12
      have heq : m + (m + m) = 3 * m := by ring
      rwa [heq] at h012
    have ha_mem : commProd (fun i => (a i : G)) g ∈ commutatorSet G ^ d := commProd_mem_pow _ _
    rw [pow_add]
    exact Set.mul_mem_mul hb_mem ha_mem
  have hinter : (((⁅R, R⁆ : Subgroup G) : Set G) ∩ commutatorSet G ^ (3 * m + d)) =
      ((⁅R, R⁆ : Subgroup G) : Set G) := Set.inter_eq_left.mpr hsub
  rw [one_mul, hinter, ← Nat.card_coe_set_eq]
  exact le_rfl

end KeyTheorem

end NSSoluble

end Part6

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H1_R1_H2_R2.H3 :=
  NSSoluble.h3_proved
