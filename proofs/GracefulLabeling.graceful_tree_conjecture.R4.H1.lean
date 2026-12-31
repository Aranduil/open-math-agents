import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R4

/-
Graceful Labeling of All Trees of Diameter at Most Five (Hrnčiar–Haviar 2001).

Author: Xavier Butler (with AI research assistance).

We prove `OMA.R_GracefulLabeling_graceful_tree_conjecture_R4.H1`: every finite tree `T`
with diameter at most 5 (and containing a subdivided claw, hence at least one edge) admits
a graceful labeling `f : V → ℕ`.

Proof outline:
1. Core arithmetic and `List.Perm` transfer lemmas (`distNat`, `perm_range'_map_distNat_sym`,
   `perm_two_range'_map_distNat_sym`, and the reusable `WalkState` engine for Type-1 and
   Type-2 leaf transfers).
2. `D4` (0-centered graceful diameter-4 trees) and `D5` (graceful diameter-5 trees) with
   elementary operations (`reflect`, `addLeaves`, `attachBranch`, `attachCaterpillar`,
   Method 1 and Method 2 branch-pair transfers).
3. Composable `diam4_odd` engine (`B1`, `B4`, Type-1/Type-2 tail, and fixed suffixes
   `S4`, `S5`, `S7`), plus the four structured constructions (`diam4_6even`, `oddA_2evenB`,
   `o1_vs_o1e1`, `balanced_r1_0`), and the complete parity dispatcher
   `diam5_graceful : ∀ A B : List ℕ, Nonempty (D5 A B)`.
4. Tree bicenter decomposition: every finite tree of diameter ≤ 5 with an edge decomposes
   around a bicenter edge `r₀ — r₁` into `D5 A B`, yielding `OMA.solution`.
-/

namespace OMA.P_GracefulLabeling_graceful_tree_conjecture_R4_H1

open SimpleGraph
open List (Perm)

def distNat (x y : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (y : ℤ))

lemma distNat_comm (x y : ℕ) : distNat x y = distNat y x := by
  unfold distNat
  rw [← Int.natAbs_neg, neg_sub]

lemma distNat_zero_left (x : ℕ) : distNat 0 x = x := by
  unfold distNat; simp

lemma distNat_zero_right (x : ℕ) : distNat x 0 = x := by
  rw [distNat_comm, distNat_zero_left]

lemma distNat_of_le {x y : ℕ} (h : x ≤ y) : distNat x y = y - x := by
  unfold distNat; omega

lemma distNat_of_ge {x y : ℕ} (h : y ≤ x) : distNat x y = x - y := by
  rw [distNat_comm, distNat_of_le h]

lemma distNat_reflect {M x y : ℕ} (hx : x ≤ M) (hy : y ≤ M) :
    distNat (M - x) (M - y) = distNat x y := by
  unfold distNat; omega

lemma distNat_sym {u v x y : ℕ} (h : x + y = u + v) :
    distNat v x = distNat u y := by
  unfold distNat; omega

lemma range'_succ_split (s m n : ℕ) :
    List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
  have h := List.range'_append (s := s) (m := m) (n := n) (step := 1)
  simp only [Nat.one_mul] at h
  exact h.symm

lemma range'_eq_map_add (s n : ℕ) :
    List.range' s n = (List.range n).map (fun i => s + i) := by
  induction n generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    rw [ih (s + 1)]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega

lemma range'_zero (n : ℕ) : List.range' 0 n = List.range n := by
  rw [range'_eq_map_add]
  simp

lemma range_append_range' (m z : ℕ) :
    List.range (m + 1) ++ List.range' (m + 1) z = List.range (m + z + 1) := by
  have h := range'_succ_split 0 (m + 1) z
  rw [range'_zero, range'_zero, Nat.zero_add] at h
  have heq : m + 1 + z = m + z + 1 := by omega
  rw [heq] at h
  exact h.symm

lemma range'_one_append (m z : ℕ) :
    List.range' 1 m ++ List.range' (m + 1) z = List.range' 1 (m + z) := by
  have h := range'_succ_split 1 m z
  have h2 : 1 + m = m + 1 := by omega
  rw [h2] at h
  exact h.symm

lemma range'_map_sub_self (s n : ℕ) :
    (List.range' s n).reverse = (List.range' s n).map (fun x => 2 * s + n - 1 - x) := by
  rw [List.reverse_range', range'_eq_map_add, List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  omega

lemma perm_range'_map_distNat_sym {u v p len : ℕ}
    (hlen : len = 0 ∨ 2 * p + len - 1 = u + v) :
    ((List.range' p len).map (distNat v)).Perm ((List.range' p len).map (distNat u)) := by
  rcases hlen with rfl | hsum
  · simp
  · have hrev : ((List.range' p len).map (distNat u)).Perm
        (((List.range' p len).reverse).map (distNat u)) :=
      (List.reverse_perm _).symm.map _
    refine Perm.trans ?_ hrev.symm
    rw [range'_map_sub_self, List.map_map]
    have heq : (List.range' p len).map (distNat v) =
        (List.range' p len).map (distNat u ∘ fun x => 2 * p + len - 1 - x) := by
      apply List.map_congr_left
      intro x hx
      rw [List.mem_range'] at hx
      simp only [Function.comp_apply]
      apply distNat_sym
      omega
    rw [heq]

lemma perm_two_range'_map_distNat_sym {u v a d h : ℕ}
    (hh : h = 0 ∨ a + d + h - 1 = u + v) :
    ((List.range' a h ++ List.range' d h).map (distNat v)).Perm
      ((List.range' a h ++ List.range' d h).map (distNat u)) := by
  rcases hh with rfl | hsum
  · simp
  · have hmap : ∀ (s t : ℕ), s + t + h - 1 = u + v →
        ((List.range' s h).map (distNat v)).Perm ((List.range' t h).map (distNat u)) := by
      intro s t hst
      have hrev : ((List.range' t h).map (distNat u)).Perm
          (((List.range' t h).reverse).map (distNat u)) :=
        (List.reverse_perm _).symm.map _
      refine Perm.trans ?_ hrev.symm
      rw [List.reverse_range', range'_eq_map_add, List.map_map, List.map_map]
      have heq : (List.range h).map (distNat v ∘ fun i => s + i) =
          (List.range h).map (distNat u ∘ fun i => t + h - 1 - i) := by
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        simp only [Function.comp_apply]
        apply distNat_sym
        omega
      rw [heq]
    rw [List.map_append, List.map_append]
    refine Perm.trans (Perm.append (hmap a d hsum) (hmap d a (by omega))) ?_
    exact List.perm_append_comm

lemma range'_split3 {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    List.range' a (d - a) =
      List.range' a (b - a) ++ List.range' b (c - b) ++ List.range' c (d - c) := by
  have h12 : List.range' a (c - a) = List.range' a (b - a) ++ List.range' b (c - b) := by
    have := range'_succ_split a (b - a) (c - b)
    have ha : b - a + (c - b) = c - a := by omega
    have hb : a + (b - a) = b := by omega
    rw [ha, hb] at this; exact this
  have h23 : List.range' a (d - a) = List.range' a (c - a) ++ List.range' c (d - c) := by
    have := range'_succ_split a (c - a) (d - c)
    have ha : c - a + (d - c) = d - a := by omega
    have hc : a + (c - a) = c := by omega
    rw [ha, hc] at this; exact this
  rw [h23, h12]

lemma range'_map_distNat_high {u L len : ℕ} (h : L + len - 1 ≤ u) :
    ((List.range' L len).map (distNat u)).Perm (List.range' (u + 1 - (L + len)) len) := by
  cases len with
  | zero => simp
  | succ k =>
    have hrev : ((List.range' (u + 1 - (L + (k + 1))) (k + 1))).Perm
        ((List.range' (u + 1 - (L + (k + 1))) (k + 1)).reverse) :=
      (List.reverse_perm _).symm
    refine Perm.trans ?_ hrev.symm
    rw [List.reverse_range', range'_eq_map_add, List.map_map]
    have heq : (List.range (k + 1)).map (distNat u ∘ fun i => L + i) =
        (List.range (k + 1)).map (fun i => u + 1 - (L + (k + 1)) + (k + 1) - 1 - i) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp_apply]
      rw [distNat_of_ge (by omega)]
      omega
    rw [heq]

lemma range'_map_distNat_low {u L len : ℕ} (h : u ≤ L) :
    (List.range' L len).map (distNat u) = List.range' (L - u) len := by
  induction len generalizing L with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.range'_succ, distNat_of_le h]
    congr 1
    have h2 : L + 1 - u = L - u + 1 := by omega
    rw [← h2]
    exact ih (by omega)

lemma perm_rearrange4 {α : Type*} (x y z w : List α) :
    (x ++ (y ++ (z ++ w))).Perm (z ++ (x ++ (w ++ y))) := by
  have h1 : (y ++ (z ++ w)).Perm ((z ++ w) ++ y) := List.perm_append_comm
  refine Perm.trans (Perm.append_left x h1) ?_
  have h2 : (x ++ ((z ++ w) ++ y)).Perm ((x ++ z) ++ (w ++ y)) := by
    simp only [List.append_assoc]; exact Perm.refl _
  refine Perm.trans h2 ?_
  have h3 : ((x ++ z) ++ (w ++ y)).Perm ((z ++ x) ++ (w ++ y)) :=
    Perm.append_right _ List.perm_append_comm
  simpa [List.append_assoc] using h3

lemma perm_rearrange5 {α : Type*} (a b c d e : List α) :
    (a ++ (b ++ (c ++ (d ++ e)))).Perm (d ++ (a ++ (b ++ (e ++ c)))) := by
  have h1 : (c ++ (d ++ e)).Perm ((d ++ e) ++ c) := List.perm_append_comm
  refine Perm.trans (Perm.append_left a (Perm.append_left b h1)) ?_
  have h2 : (a ++ (b ++ ((d ++ e) ++ c))).Perm (((a ++ b) ++ d) ++ (e ++ c)) := by
    simp only [List.append_assoc]; exact Perm.refl _
  refine Perm.trans h2 ?_
  have h3 : (((a ++ b) ++ d) ++ (e ++ c)).Perm ((d ++ (a ++ b)) ++ (e ++ c)) :=
    Perm.append_right _ List.perm_append_comm
  simpa [List.append_assoc] using h3

structure WalkState (L₀ len₀ u₀ : ℕ) where
  cur : ℕ
  rem : List ℕ
  alloc : List (ℕ × List ℕ)
  hVerts : (alloc.flatMap Prod.snd ++ rem).Perm (List.range' L₀ len₀)
  hWeights :
    (alloc.flatMap (fun p => p.2.map (distNat p.1)) ++ rem.map (distNat cur)).Perm
      ((List.range' L₀ len₀).map (distNat u₀))

def WalkState.init (L₀ len₀ u₀ : ℕ) : WalkState L₀ len₀ u₀ where
  cur := u₀
  rem := List.range' L₀ len₀
  alloc := []
  hVerts := by simp
  hWeights := by simp

def WalkState.stepT1 {L₀ len₀ u₀ : ℕ} (st : WalkState L₀ len₀ u₀)
    (a len v a' cnt : ℕ)
    (hrem : st.rem = List.range' a len)
    (hcnt : cnt < len)
    (ha1 : a ≤ a')
    (ha2 : a' + (len - cnt) ≤ a + len)
    (hsum : 2 * a' + (len - cnt) - 1 = st.cur + v) :
    WalkState L₀ len₀ u₀ where
  cur := v
  rem := List.range' a' (len - cnt)
  alloc := st.alloc ++ [(st.cur, List.range' a (a' - a) ++ List.range' (a' + (len - cnt)) (a + len - (a' + (len - cnt))))]
  hVerts := by
    have hsp := range'_split3 ha1 (show a' ≤ a' + (len - cnt) by omega) ha2
    have hlen1 : a + len - a = len := by omega
    have hlen2 : a' + (len - cnt) - a' = len - cnt := by omega
    rw [hlen1, hlen2] at hsp
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    refine Perm.trans ?_ st.hVerts
    rw [hrem, hsp]
    apply Perm.append_left
    simp only [List.append_assoc]
    apply Perm.append_left
    exact List.perm_append_comm
  hWeights := by
    have hsp := range'_split3 ha1 (show a' ≤ a' + (len - cnt) by omega) ha2
    have hlen1 : a + len - a = len := by omega
    have hlen2 : a' + (len - cnt) - a' = len - cnt := by omega
    rw [hlen1, hlen2] at hsp
    simp only [List.flatMap_append, List.flatMap_singleton, List.map_append, List.append_assoc]
    refine Perm.trans ?_ st.hWeights
    rw [hrem, hsp, List.map_append, List.map_append]
    apply Perm.append_left
    simp only [List.append_assoc]
    apply Perm.append_left
    have hsym := perm_range'_map_distNat_sym (u := st.cur) (v := v) (p := a') (len := len - cnt) (Or.inr hsum)
    exact Perm.trans (Perm.append_left _ hsym) List.perm_append_comm

def WalkState.stepT2One {L₀ len₀ u₀ : ℕ} (st : WalkState L₀ len₀ u₀)
    (a len v a' d' h : ℕ)
    (hrem : st.rem = List.range' a len)
    (h1 : a ≤ a')
    (h2 : a' + h ≤ d')
    (h3 : d' + h ≤ a + len)
    (hsum : a' + d' + h - 1 = st.cur + v) :
    WalkState L₀ len₀ u₀ where
  cur := v
  rem := List.range' a' h ++ List.range' d' h
  alloc := st.alloc ++ [(st.cur,
    List.range' a (a' - a) ++ List.range' (a' + h) (d' - (a' + h)) ++ List.range' (d' + h) (a + len - (d' + h)))]
  hVerts := by
    have hs1 := range'_split3 h1 (show a' ≤ a' + h by omega) (show a' + h ≤ a + len by omega)
    have hs2 := range'_split3 h2 (show d' ≤ d' + h by omega) h3
    have hlen1 : a + len - a = len := by omega
    have hlen2 : a' + h - a' = h := by omega
    have hlen3 : d' + h - d' = h := by omega
    rw [hlen1, hlen2] at hs1
    rw [hlen3] at hs2
    rw [hs2] at hs1
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    refine Perm.trans ?_ st.hVerts
    rw [hrem, hs1]
    simp only [List.append_assoc]
    apply Perm.append_left
    apply Perm.append_left
    exact perm_rearrange4 _ _ _ _
  hWeights := by
    have hs1 := range'_split3 h1 (show a' ≤ a' + h by omega) (show a' + h ≤ a + len by omega)
    have hs2 := range'_split3 h2 (show d' ≤ d' + h by omega) h3
    have hlen1 : a + len - a = len := by omega
    have hlen2 : a' + h - a' = h := by omega
    have hlen3 : d' + h - d' = h := by omega
    rw [hlen1, hlen2] at hs1
    rw [hlen3] at hs2
    rw [hs2] at hs1
    simp only [List.flatMap_append, List.flatMap_singleton, List.map_append, List.append_assoc]
    refine Perm.trans ?_ st.hWeights
    rw [hrem, hs1]
    simp only [List.map_append, List.append_assoc]
    apply Perm.append_left
    apply Perm.append_left
    have hsym := perm_two_range'_map_distNat_sym (u := st.cur) (v := v) (a := a') (d := d') (h := h) (Or.inr hsum)
    rw [List.map_append, List.map_append] at hsym
    have step1 := Perm.append_left
      (List.map (distNat st.cur) (List.range' (a' + h) (d' - (a' + h))) ++
       List.map (distNat st.cur) (List.range' (d' + h) (a + len - (d' + h)))) hsym
    simp only [List.append_assoc] at step1
    exact Perm.trans step1 (perm_rearrange4 _ _ _ _)

def WalkState.stepT2Two {L₀ len₀ u₀ : ℕ} (st : WalkState L₀ len₀ u₀)
    (a d H v a' d' h : ℕ)
    (hrem : st.rem = List.range' a H ++ List.range' d H)
    (h1 : a ≤ a') (h2 : a' + h ≤ a + H)
    (h3 : d ≤ d') (h4 : d' + h ≤ d + H)
    (hsum : a' + d' + h - 1 = st.cur + v) :
    WalkState L₀ len₀ u₀ where
  cur := v
  rem := List.range' a' h ++ List.range' d' h
  alloc := st.alloc ++ [(st.cur,
    List.range' a (a' - a) ++ List.range' (a' + h) (a + H - (a' + h)) ++
    List.range' d (d' - d) ++ List.range' (d' + h) (d + H - (d' + h)))]
  hVerts := by
    have hsA := range'_split3 h1 (show a' ≤ a' + h by omega) h2
    have hsD := range'_split3 h3 (show d' ≤ d' + h by omega) h4
    have hA1 : a + H - a = H := by omega
    have hA2 : a' + h - a' = h := by omega
    have hD1 : d + H - d = H := by omega
    have hD2 : d' + h - d' = h := by omega
    rw [hA1, hA2] at hsA
    rw [hD1, hD2] at hsD
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    refine Perm.trans ?_ st.hVerts
    rw [hrem, hsA, hsD]
    simp only [List.append_assoc]
    apply Perm.append_left
    apply Perm.append_left
    exact perm_rearrange5 _ _ _ _ _
  hWeights := by
    have hsA := range'_split3 h1 (show a' ≤ a' + h by omega) h2
    have hsD := range'_split3 h3 (show d' ≤ d' + h by omega) h4
    have hA1 : a + H - a = H := by omega
    have hA2 : a' + h - a' = h := by omega
    have hD1 : d + H - d = H := by omega
    have hD2 : d' + h - d' = h := by omega
    rw [hA1, hA2] at hsA
    rw [hD1, hD2] at hsD
    simp only [List.flatMap_append, List.flatMap_singleton, List.map_append, List.append_assoc]
    refine Perm.trans ?_ st.hWeights
    rw [hrem, hsA, hsD]
    simp only [List.map_append, List.append_assoc]
    apply Perm.append_left
    apply Perm.append_left
    have hsym := perm_two_range'_map_distNat_sym (u := st.cur) (v := v) (a := a') (d := d') (h := h) (Or.inr hsum)
    rw [List.map_append, List.map_append] at hsym
    have step1 := Perm.append_left
      (List.map (distNat st.cur) (List.range' (a' + h) (a + H - (a' + h))) ++
       List.map (distNat st.cur) (List.range' d (d' - d)) ++
       List.map (distNat st.cur) (List.range' (d' + h) (d + H - (d' + h)))) hsym
    simp only [List.append_assoc] at step1
    exact Perm.trans step1 (perm_rearrange5 _ _ _ _ _)

def WalkState.finish {L₀ len₀ u₀ : ℕ} (st : WalkState L₀ len₀ u₀) : List (ℕ × List ℕ) :=
  st.alloc ++ [(st.cur, st.rem)]

lemma WalkState.finish_verts {L₀ len₀ u₀ : ℕ} (st : WalkState L₀ len₀ u₀) :
    (st.finish.flatMap Prod.snd).Perm (List.range' L₀ len₀) := by
  simpa [WalkState.finish] using st.hVerts

lemma WalkState.finish_weights {L₀ len₀ u₀ : ℕ} (st : WalkState L₀ len₀ u₀) :
    (st.finish.flatMap (fun p => p.2.map (distNat p.1))).Perm
      ((List.range' L₀ len₀).map (distNat u₀)) := by
  simpa [WalkState.finish] using st.hWeights

def gather (v : ℕ) (alloc : List (ℕ × List ℕ)) : List ℕ :=
  (alloc.filter (fun p => p.1 == v)).flatMap Prod.snd

lemma gather_nil (v : ℕ) : gather v [] = [] := rfl

lemma gather_append (v : ℕ) (a b : List (ℕ × List ℕ)) :
    gather v (a ++ b) = gather v a ++ gather v b := by
  simp [gather, List.filter_append, List.flatMap_append]

lemma gather_singleton_eq (v : ℕ) (ls : List ℕ) : gather v [(v, ls)] = ls := by
  simp [gather]

lemma gather_singleton_ne {v u : ℕ} (h : u ≠ v) (ls : List ℕ) : gather v [(u, ls)] = [] := by
  simp [gather, h]

lemma flatMap_gather_verts (vs : List ℕ) (hnd : vs.Nodup)
    (alloc : List (ℕ × List ℕ)) (hsub : ∀ p ∈ alloc, p.1 ∈ vs) :
    (vs.flatMap (fun v => gather v alloc)).Perm (alloc.flatMap Prod.snd) := by
  induction alloc with
  | nil =>
    have h0 : vs.flatMap (fun v => gather v []) = [] := by
      induction vs with
      | nil => rfl
      | cons _ _ _ => simp [gather_nil]
    simp [h0]
  | cons p rest ih =>
    have hmem : p.1 ∈ vs := hsub p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 ∈ vs := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
    have hstep : ∀ (l : List ℕ), l.Nodup → p.1 ∈ l →
        (l.flatMap (fun v => gather v (p :: rest))).Perm
          (p.2 ++ l.flatMap (fun v => gather v rest)) := by
      intro l hl hm
      induction l with
      | nil => cases hm
      | cons x xs ihx =>
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons]
        by_cases hxp : p.1 = x
        · subst hxp
          have h1 : gather p.1 (p :: rest) = p.2 ++ gather p.1 rest := by
            simp [gather]
          have h2 : ∀ y ∈ xs, gather y (p :: rest) = gather y rest := by
            intro y hy
            have hne : p.1 ≠ y := fun h => hl.1 (h ▸ hy)
            simp [gather, hne]
          have h3 : xs.flatMap (fun v => gather v (p :: rest)) =
              xs.flatMap (fun v => gather v rest) :=
            List.flatMap_congr h2
          rw [h1, h3, List.append_assoc]
        · have h1 : gather x (p :: rest) = gather x rest := by
            simp [gather, hxp]
          have hm' : p.1 ∈ xs := (List.mem_cons.mp hm).resolve_left hxp
          rw [h1]
          refine Perm.trans (Perm.append_left _ (ihx hl.2 hm')) ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact Perm.append_right _ List.perm_append_comm
    exact Perm.trans (hstep vs hnd hmem) (Perm.append_left _ (ih hrest))

lemma flatMap_gather_weights (vs : List ℕ) (hnd : vs.Nodup)
    (alloc : List (ℕ × List ℕ)) (hsub : ∀ p ∈ alloc, p.1 ∈ vs) :
    (vs.flatMap (fun v => (gather v alloc).map (distNat v))).Perm
      (alloc.flatMap (fun p => p.2.map (distNat p.1))) := by
  induction alloc with
  | nil =>
    have h0 : vs.flatMap (fun v => (gather v []).map (distNat v)) = [] := by
      induction vs with
      | nil => rfl
      | cons _ _ _ => simp [gather_nil]
    simp [h0]
  | cons p rest ih =>
    have hmem : p.1 ∈ vs := hsub p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 ∈ vs := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
    have hstep : ∀ (l : List ℕ), l.Nodup → p.1 ∈ l →
        (l.flatMap (fun v => (gather v (p :: rest)).map (distNat v))).Perm
          (p.2.map (distNat p.1) ++ l.flatMap (fun v => (gather v rest).map (distNat v))) := by
      intro l hl hm
      induction l with
      | nil => cases hm
      | cons x xs ihx =>
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons]
        by_cases hxp : p.1 = x
        · subst hxp
          have h1 : (gather p.1 (p :: rest)).map (distNat p.1) =
              p.2.map (distNat p.1) ++ (gather p.1 rest).map (distNat p.1) := by
            simp [gather, List.map_append]
          have h2 : ∀ y ∈ xs, (gather y (p :: rest)).map (distNat y) =
              (gather y rest).map (distNat y) := by
            intro y hy
            have hne : p.1 ≠ y := fun h => hl.1 (h ▸ hy)
            simp [gather, hne]
          have h3 : xs.flatMap (fun v => (gather v (p :: rest)).map (distNat v)) =
              xs.flatMap (fun v => (gather v rest).map (distNat v)) :=
            List.flatMap_congr h2
          rw [h1, h3, List.append_assoc]
        · have h1 : (gather x (p :: rest)).map (distNat x) =
              (gather x rest).map (distNat x) := by
            simp [gather, hxp]
          have hm' : p.1 ∈ xs := (List.mem_cons.mp hm).resolve_left hxp
          rw [h1]
          refine Perm.trans (Perm.append_left _ (ihx hl.2 hm')) ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact Perm.append_right _ List.perm_append_comm
    exact Perm.trans (hstep vs hnd hmem) (Perm.append_left _ (ih hrest))

structure D4 (B : List ℕ) where
  N : ℕ
  ch : List (ℕ × List ℕ)
  hLen : (ch.map (fun p => p.2.length)).Perm B
  hVerts : (0 :: ch.flatMap (fun p => p.1 :: p.2)).Perm (List.range (N + 1))
  hWeights : (ch.flatMap (fun p => p.1 :: p.2.map (distNat p.1))).Perm (List.range' 1 N)

structure D5 (A B : List ℕ) where
  M : ℕ
  r₀ : ℕ
  r₁ : ℕ
  chA : List (ℕ × List ℕ)
  chB : List (ℕ × List ℕ)
  hLenA : (chA.map (fun p => p.2.length)).Perm A
  hLenB : (chB.map (fun p => p.2.length)).Perm B
  hVerts :
    (r₀ :: r₁ :: (chA.flatMap (fun p => p.1 :: p.2) ++
      chB.flatMap (fun p => p.1 :: p.2))).Perm (List.range (M + 1))
  hWeights :
    (distNat r₀ r₁ ::
      (chA.flatMap (fun p => distNat r₀ p.1 :: p.2.map (distNat p.1)) ++
      chB.flatMap (fun p => distNat r₁ p.1 :: p.2.map (distNat p.1)))).Perm (List.range' 1 M)

def D5.perm {A A' B B' : List ℕ} (hA : A.Perm A') (hB : B.Perm B') (d : D5 A B) : D5 A' B' where
  M := d.M
  r₀ := d.r₀
  r₁ := d.r₁
  chA := d.chA
  chB := d.chB
  hLenA := d.hLenA.trans hA
  hLenB := d.hLenB.trans hB
  hVerts := d.hVerts
  hWeights := d.hWeights

def D4.perm {B B' : List ℕ} (hB : B.Perm B') (d : D4 B) : D4 B' where
  N := d.N
  ch := d.ch
  hLen := d.hLen.trans hB
  hVerts := d.hVerts
  hWeights := d.hWeights

def D5.swap {A B : List ℕ} (d : D5 A B) : D5 B A where
  M := d.M
  r₀ := d.r₁
  r₁ := d.r₀
  chA := d.chB
  chB := d.chA
  hLenA := d.hLenB
  hLenB := d.hLenA
  hVerts := by
    refine Perm.trans ?_ d.hVerts
    have h1 : (d.r₁ :: d.r₀ :: (d.chB.flatMap (fun p => p.1 :: p.2) ++
        d.chA.flatMap (fun p => p.1 :: p.2))).Perm
        (d.r₀ :: d.r₁ :: (d.chB.flatMap (fun p => p.1 :: p.2) ++
        d.chA.flatMap (fun p => p.1 :: p.2))) := Perm.swap d.r₀ d.r₁ _
    exact Perm.trans h1 (Perm.cons _ (Perm.cons _ List.perm_append_comm))
  hWeights := by
    refine Perm.trans ?_ d.hWeights
    rw [distNat_comm]
    exact Perm.cons _ List.perm_append_comm

lemma D5.mem_le {A B : List ℕ} (d : D5 A B) {x : ℕ}
    (hx : x ∈ d.r₀ :: d.r₁ :: (d.chA.flatMap (fun p => p.1 :: p.2) ++
      d.chB.flatMap (fun p => p.1 :: p.2))) : x ≤ d.M := by
  have hm := d.hVerts.subset hx
  rw [List.mem_range] at hm
  omega

def D5.reflect {A B : List ℕ} (d : D5 A B) : D5 A B where
  M := d.M
  r₀ := d.M - d.r₀
  r₁ := d.M - d.r₁
  chA := d.chA.map (fun p => (d.M - p.1, p.2.map (d.M - ·)))
  chB := d.chB.map (fun p => (d.M - p.1, p.2.map (d.M - ·)))
  hLenA := by
    simpa [List.map_map, Function.comp_def] using d.hLenA
  hLenB := by
    simpa [List.map_map, Function.comp_def] using d.hLenB
  hVerts := by
    have hmap :
        ((d.M - d.r₀) :: (d.M - d.r₁) ::
          ((d.chA.map (fun p => (d.M - p.1, p.2.map (d.M - ·)))).flatMap (fun p => p.1 :: p.2) ++
          (d.chB.map (fun p => (d.M - p.1, p.2.map (d.M - ·)))).flatMap (fun p => p.1 :: p.2))) =
        (d.r₀ :: d.r₁ :: (d.chA.flatMap (fun p => p.1 :: p.2) ++
          d.chB.flatMap (fun p => p.1 :: p.2))).map (d.M - ·) := by
      simp [List.flatMap_map, List.map_flatMap, List.map_append]
    rw [hmap]
    refine Perm.trans (d.hVerts.map (d.M - ·)) ?_
    have hrev : (List.range (d.M + 1)).map (d.M - ·) = (List.range (d.M + 1)).reverse := by
      have hr := List.reverse_range' (s := 0) (n := d.M + 1)
      rw [range'_zero] at hr
      simpa using hr.symm
    rw [hrev]
    exact List.reverse_perm _
  hWeights := by
    have hr0 : d.r₀ ≤ d.M := d.mem_le (by simp)
    have hr1 : d.r₁ ≤ d.M := d.mem_le (by simp)
    have hA : ∀ p ∈ d.chA, p.1 ≤ d.M ∧ ∀ x ∈ p.2, x ≤ d.M := by
      intro p hp
      constructor
      · apply d.mem_le
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self ..⟩
      · intro x hx
        apply d.mem_le
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _ hx⟩
    have hB : ∀ p ∈ d.chB, p.1 ≤ d.M ∧ ∀ x ∈ p.2, x ≤ d.M := by
      intro p hp
      constructor
      · apply d.mem_le
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self ..⟩
      · intro x hx
        apply d.mem_le
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _ hx⟩
    have heqA :
        (d.chA.map (fun p => (d.M - p.1, p.2.map (d.M - ·)))).flatMap
          (fun p => distNat (d.M - d.r₀) p.1 :: p.2.map (distNat p.1)) =
        d.chA.flatMap (fun p => distNat d.r₀ p.1 :: p.2.map (distNat p.1)) := by
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro p hp
      obtain ⟨hp1, hp2⟩ := hA p hp
      simp only [List.map_map]
      congr 1
      · exact distNat_reflect hr0 hp1
      · apply List.map_congr_left
        intro x hx
        exact distNat_reflect hp1 (hp2 x hx)
    have heqB :
        (d.chB.map (fun p => (d.M - p.1, p.2.map (d.M - ·)))).flatMap
          (fun p => distNat (d.M - d.r₁) p.1 :: p.2.map (distNat p.1)) =
        d.chB.flatMap (fun p => distNat d.r₁ p.1 :: p.2.map (distNat p.1)) := by
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro p hp
      obtain ⟨hp1, hp2⟩ := hB p hp
      simp only [List.map_map]
      congr 1
      · exact distNat_reflect hr1 hp1
      · apply List.map_congr_left
        intro x hx
        exact distNat_reflect hp1 (hp2 x hx)
    rw [distNat_reflect hr0 hr1, heqA, heqB]
    exact d.hWeights

def D5.addLeavesA {A B : List ℕ} (d : D5 A B) (hr0 : d.r₀ = 0) (z : ℕ) :
    D5 (List.replicate z 0 ++ A) B where
  M := d.M + z
  r₀ := 0
  r₁ := d.r₁
  chA := (List.range' (d.M + 1) z).map (fun x => (x, [])) ++ d.chA
  chB := d.chB
  hLenA := by
    rw [List.map_append, List.map_map]
    have hm : (List.range' (d.M + 1) z).map (fun x => ([] : List ℕ).length) =
        List.replicate z 0 := by simp
    simpa [Function.comp_def, hm] using d.hLenA.append_left (List.replicate z 0)
  hLenB := d.hLenB
  hVerts := by
    have hfm : ((List.range' (d.M + 1) z).map (fun x => (x, ([] : List ℕ)))).flatMap
        (fun p => p.1 :: p.2) = List.range' (d.M + 1) z := by
      rw [List.flatMap_map]; simp
    rw [List.flatMap_append, hfm]
    have h1 : (0 :: d.r₁ :: ((List.range' (d.M + 1) z ++ d.chA.flatMap (fun p => p.1 :: p.2)) ++
        d.chB.flatMap (fun p => p.1 :: p.2))).Perm
        ((d.r₀ :: d.r₁ :: (d.chA.flatMap (fun p => p.1 :: p.2) ++
          d.chB.flatMap (fun p => p.1 :: p.2))) ++ List.range' (d.M + 1) z) := by
      rw [hr0]
      simp only [List.cons_append, List.append_assoc]
      apply Perm.cons
      apply Perm.cons
      have hc := List.perm_append_comm (l₁ := List.range' (d.M + 1) z)
        (l₂ := d.chA.flatMap (fun p => p.1 :: p.2) ++ d.chB.flatMap (fun p => p.1 :: p.2))
      simpa [List.append_assoc] using hc
    refine Perm.trans h1 ?_
    refine Perm.trans (d.hVerts.append_right _) ?_
    exact Perm.of_eq (range_append_range' d.M z)
  hWeights := by
    have hfm : ((List.range' (d.M + 1) z).map (fun x => (x, ([] : List ℕ)))).flatMap
        (fun p => distNat 0 p.1 :: p.2.map (distNat p.1)) = List.range' (d.M + 1) z := by
      rw [List.flatMap_map]; simp [distNat_zero_left]
    rw [List.flatMap_append, hfm]
    have h1 : (distNat 0 d.r₁ :: ((List.range' (d.M + 1) z ++
        d.chA.flatMap (fun p => distNat 0 p.1 :: p.2.map (distNat p.1))) ++
        d.chB.flatMap (fun p => distNat d.r₁ p.1 :: p.2.map (distNat p.1)))).Perm
        ((distNat d.r₀ d.r₁ ::
          (d.chA.flatMap (fun p => distNat d.r₀ p.1 :: p.2.map (distNat p.1)) ++
          d.chB.flatMap (fun p => distNat d.r₁ p.1 :: p.2.map (distNat p.1)))) ++
          List.range' (d.M + 1) z) := by
      rw [hr0]
      simp only [List.cons_append, List.append_assoc]
      apply Perm.cons
      have hc := List.perm_append_comm (l₁ := List.range' (d.M + 1) z)
        (l₂ := d.chA.flatMap (fun p => distNat 0 p.1 :: p.2.map (distNat p.1)) ++
          d.chB.flatMap (fun p => distNat d.r₁ p.1 :: p.2.map (distNat p.1)))
      simpa [List.append_assoc] using hc
    refine Perm.trans h1 ?_
    refine Perm.trans (d.hWeights.append_right _) ?_
    exact Perm.of_eq (range'_one_append d.M z)

def D5.attachBranchA {A B : List ℕ} (d : D5 A B) (hr0 : d.r₀ = 0) (a : ℕ) :
    D5 (a :: A) B :=
  let d1 := (d.addLeavesA hr0 1).reflect
  { M := d1.M + a
    r₀ := d1.r₀
    r₁ := d1.r₁
    chA := (0, List.range' (d1.M + 1) a) :: (d.chA.map (fun p => (d.M + 1 - p.1, p.2.map (d.M + 1 - ·))))
    chB := d1.chB
    hLenA := by
      have h1 : (d.chA.map (fun p => (d.M + 1 - p.1, p.2.map (d.M + 1 - ·)))).map (fun p => p.2.length) =
          d.chA.map (fun p => p.2.length) := by
        simp [List.map_map, Function.comp_def]
      simp only [List.map_cons, List.length_range', h1]
      exact Perm.cons a d.hLenA
    hLenB := d1.hLenB
    hVerts := by
      have hd1A : d1.chA = (0, []) :: d.chA.map (fun p => (d.M + 1 - p.1, p.2.map (d.M + 1 - ·))) := by
        simp [d1, D5.reflect, D5.addLeavesA]
      have h1 : (d1.r₀ :: d1.r₁ ::
          (((0, List.range' (d1.M + 1) a) :: d.chA.map (fun p => (d.M + 1 - p.1, p.2.map (d.M + 1 - ·)))).flatMap (fun p => p.1 :: p.2) ++
          d1.chB.flatMap (fun p => p.1 :: p.2))).Perm
          ((d1.r₀ :: d1.r₁ :: (d1.chA.flatMap (fun p => p.1 :: p.2) ++
            d1.chB.flatMap (fun p => p.1 :: p.2))) ++ List.range' (d1.M + 1) a) := by
        rw [hd1A]
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]
        apply Perm.cons
        apply Perm.cons
        apply Perm.cons
        have hc := List.perm_append_comm (l₁ := List.range' (d1.M + 1) a)
          (l₂ := (d.chA.map (fun p => (d.M + 1 - p.1, p.2.map (d.M + 1 - ·)))).flatMap (fun p => p.1 :: p.2) ++
            d1.chB.flatMap (fun p => p.1 :: p.2))
        simpa [List.append_assoc] using hc
      refine Perm.trans h1 ?_
      refine Perm.trans (d1.hVerts.append_right _) ?_
      exact Perm.of_eq (range_append_range' d1.M a)
    hWeights := by
      have hd1A : d1.chA = (0, []) :: d.chA.map (fun p => (d.M + 1 - p.1, p.2.map (d.M + 1 - ·))) := by
        simp [d1, D5.reflect, D5.addLeavesA]
      have hfm : (List.range' (d1.M + 1) a).map (distNat 0) = List.range' (d1.M + 1) a := by
        have h := range'_map_distNat_low (u := 0) (L := d1.M + 1) (len := a) (Nat.zero_le _)
        simpa using h
      have h1 : (distNat d1.r₀ d1.r₁ ::
          (((0, List.range' (d1.M + 1) a) :: d.chA.map (fun p => (d.M + 1 - p.1, p.2.map (d.M + 1 - ·)))).flatMap
            (fun p => distNat d1.r₀ p.1 :: p.2.map (distNat p.1)) ++
          d1.chB.flatMap (fun p => distNat d1.r₁ p.1 :: p.2.map (distNat p.1)))).Perm
          ((distNat d1.r₀ d1.r₁ ::
            (d1.chA.flatMap (fun p => distNat d1.r₀ p.1 :: p.2.map (distNat p.1)) ++
            d1.chB.flatMap (fun p => distNat d1.r₁ p.1 :: p.2.map (distNat p.1)))) ++
            List.range' (d1.M + 1) a) := by
        rw [hd1A]
        simp only [List.flatMap_cons, hfm, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
        apply Perm.cons
        apply Perm.cons
        have hc := List.perm_append_comm (l₁ := List.range' (d1.M + 1) a)
          (l₂ := (d.chA.map (fun p => (d.M + 1 - p.1, p.2.map (d.M + 1 - ·)))).flatMap
              (fun p => distNat d1.r₀ p.1 :: p.2.map (distNat p.1)) ++
            d1.chB.flatMap (fun p => distNat d1.r₁ p.1 :: p.2.map (distNat p.1)))
        simpa [List.append_assoc] using hc
      refine Perm.trans h1 ?_
      refine Perm.trans (d1.hWeights.append_right _) ?_
      exact Perm.of_eq (range'_one_append d1.M a) }

def D4.addLeaves {B : List ℕ} (d : D4 B) (z : ℕ) : D4 (List.replicate z 0 ++ B) where
  N := d.N + z
  ch := (List.range' (d.N + 1) z).map (fun x => (x, [])) ++ d.ch
  hLen := by
    rw [List.map_append, List.map_map]
    have hm : (List.range' (d.N + 1) z).map (fun _ => ([] : List ℕ).length) =
        List.replicate z 0 := by simp
    simpa [Function.comp_def, hm] using d.hLen.append_left (List.replicate z 0)
  hVerts := by
    have hfm : ((List.range' (d.N + 1) z).map (fun x => (x, ([] : List ℕ)))).flatMap
        (fun p => p.1 :: p.2) = List.range' (d.N + 1) z := by
      rw [List.flatMap_map]; simp
    rw [List.flatMap_append, hfm]
    have h1 : (0 :: (List.range' (d.N + 1) z ++ d.ch.flatMap (fun p => p.1 :: p.2))).Perm
        ((0 :: d.ch.flatMap (fun p => p.1 :: p.2)) ++ List.range' (d.N + 1) z) := by
      simp only [List.cons_append]
      exact Perm.cons _ List.perm_append_comm
    refine Perm.trans h1 ?_
    refine Perm.trans (d.hVerts.append_right _) ?_
    exact Perm.of_eq (range_append_range' d.N z)
  hWeights := by
    have hfm : ((List.range' (d.N + 1) z).map (fun x => (x, ([] : List ℕ)))).flatMap
        (fun p => p.1 :: p.2.map (distNat p.1)) = List.range' (d.N + 1) z := by
      rw [List.flatMap_map]; simp
    rw [List.flatMap_append, hfm]
    refine Perm.trans List.perm_append_comm ?_
    refine Perm.trans (d.hWeights.append_right _) ?_
    exact Perm.of_eq (range'_one_append d.N z)

def D4.toD5Empty {B : List ℕ} (d : D4 B) : D5 [] B :=
  let d0 : D5 [] B :=
    { M := d.N + 1
      r₀ := d.N + 1
      r₁ := 0
      chA := []
      chB := d.ch
      hLenA := by simp
      hLenB := d.hLen
      hVerts := by
        have h1 : ((d.N + 1) :: 0 :: (([] : List (ℕ × List ℕ)).flatMap (fun p => p.1 :: p.2) ++
            d.ch.flatMap (fun p => p.1 :: p.2))).Perm
            ((0 :: d.ch.flatMap (fun p => p.1 :: p.2)) ++ [d.N + 1]) := by
          simp only [List.flatMap_nil, List.nil_append]
          exact (List.perm_append_singleton (d.N + 1) _).symm
        refine Perm.trans h1 ?_
        refine Perm.trans (d.hVerts.append_right _) ?_
        exact Perm.of_eq (List.range_succ.symm)
      hWeights := by
        have hch : d.ch.flatMap (fun p => distNat 0 p.1 :: p.2.map (distNat p.1)) =
            d.ch.flatMap (fun p => p.1 :: p.2.map (distNat p.1)) := by
          apply List.flatMap_congr; intro p _; simp [distNat_zero_left]
        simp only [List.flatMap_nil, List.nil_append, distNat_zero_right, hch]
        have h1 : ((d.N + 1) :: d.ch.flatMap (fun p => p.1 :: p.2.map (distNat p.1))).Perm
            (d.ch.flatMap (fun p => p.1 :: p.2.map (distNat p.1)) ++ [d.N + 1]) :=
          (List.perm_append_singleton _ _).symm
        refine Perm.trans h1 ?_
        refine Perm.trans (d.hWeights.append_right _) ?_
        have hr := range'_one_append d.N 1
        simpa using Perm.of_eq hr }
  d0.reflect

lemma D4.toD5Empty_r0 {B : List ℕ} (d : D4 B) : (d.toD5Empty).r₀ = 0 := by
  simp [D4.toD5Empty, D5.reflect]

def D4.attachCat0 {B : List ℕ} (d : D4 B) (zA : ℕ) : D5 (List.replicate zA 0) B :=
  (d.toD5Empty.addLeavesA d.toD5Empty_r0 zA).perm (by simp) (Perm.refl _)

def D4.attachCat1 {B : List ℕ} (d : D4 B) (zA a : ℕ) : D5 (a :: List.replicate zA 0) B :=
  let d1 := d.toD5Empty.addLeavesA d.toD5Empty_r0 zA
  have h0 : d1.r₀ = 0 := rfl
  (d1.attachBranchA h0 a).perm (by simp) (Perm.refl _)

def d4Star (z : ℕ) : D4 (List.replicate z 0) where
  N := z
  ch := (List.range' 1 z).map (fun x => (x, []))
  hLen := by simp [List.map_map, Function.comp_def]
  hVerts := by
    have hfm : ((List.range' 1 z).map (fun x => (x, ([] : List ℕ)))).flatMap
        (fun p => p.1 :: p.2) = List.range' 1 z := by
      rw [List.flatMap_map]; simp
    rw [hfm]
    have hr := range'_succ_split 0 1 z
    rw [range'_zero] at hr
    have heq : 1 + z = z + 1 := by omega
    rw [heq] at hr
    simpa [List.range'_succ] using Perm.of_eq hr.symm
  hWeights := by
    have hfm : ((List.range' 1 z).map (fun x => (x, ([] : List ℕ)))).flatMap
        (fun p => p.1 :: p.2.map (distNat p.1)) = List.range' 1 z := by
      rw [List.flatMap_map]; simp
    rw [hfm]

structure T1State (L₀ len₀ u₀ : ℕ) where
  st : WalkState L₀ len₀ u₀
  a : ℕ
  len : ℕ
  hrem : st.rem = List.range' a len
  hlen : 1 ≤ len

structure T2State (L₀ len₀ u₀ : ℕ) where
  st : WalkState L₀ len₀ u₀
  a : ℕ
  d : ℕ
  H : ℕ
  hrem : st.rem = List.range' a H ++ List.range' d H
  hH : 1 ≤ H
  hdisj : a + H ≤ d

def T1State.init (L₀ len₀ u₀ : ℕ) (hlen : 1 ≤ len₀) : T1State L₀ len₀ u₀ where
  st := WalkState.init L₀ len₀ u₀
  a := L₀
  len := len₀
  hrem := rfl
  hlen := hlen

def T1State.step {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt : cnt < t.len)
    (hpar : (2 * t.a + t.len - 1 + cnt + (t.st.cur + v)) % 2 = 0)
    (hlo : 2 * t.a + t.len - 1 ≤ t.st.cur + v + cnt)
    (hhi : t.st.cur + v ≤ 2 * t.a + t.len - 1 + cnt) :
    T1State L₀ len₀ u₀ :=
  let a' := (t.st.cur + v + 1 - (t.len - cnt)) / 2
  { st := t.st.stepT1 t.a t.len v a' cnt t.hrem hcnt (by omega) (by omega) (by omega)
    a := a'
    len := t.len - cnt
    hrem := rfl
    hlen := by omega }

lemma T1State.step_cur {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt : cnt < t.len) (hpar : _) (hlo : _) (hhi : _) :
    (t.step v cnt hcnt hpar hlo hhi).st.cur = v := rfl

lemma T1State.step_len {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt : cnt < t.len) (hpar : _) (hlo : _) (hhi : _) :
    (t.step v cnt hcnt hpar hlo hhi).len = t.len - cnt := rfl

lemma T1State.step_sum {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt : cnt < t.len) (hpar : _) (hlo : _) (hhi : _) :
    2 * (t.step v cnt hcnt hpar hlo hhi).a + (t.step v cnt hcnt hpar hlo hhi).len - 1 = t.st.cur + v := by
  dsimp [T1State.step]; omega

lemma T1State.step_alloc_mem {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt : cnt < t.len) (hpar : _) (hlo : _) (hhi : _) (vs : List ℕ)
    (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ vs) (hcur : t.st.cur ∈ vs) :
    ∀ p ∈ (t.step v cnt hcnt hpar hlo hhi).st.alloc, p.1 ∈ vs := by
  intro p hp
  simp only [T1State.step, WalkState.stepT1, List.mem_append, List.mem_singleton] at hp
  rcases hp with h | rfl
  · exact hsub p h
  · exact hcur

lemma T1State.step_gather_eq {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt : cnt < t.len) (hpar : _) (hlo : _) (hhi : _) :
    (gather t.st.cur (t.step v cnt hcnt hpar hlo hhi).st.alloc).length =
      (gather t.st.cur t.st.alloc).length + cnt := by
  dsimp [T1State.step, WalkState.stepT1]
  rw [gather_append, gather_singleton_eq, List.length_append, List.length_append,
    List.length_range', List.length_range']
  omega

lemma T1State.step_gather_ne {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt x : ℕ)
    (hcnt : cnt < t.len) (hpar : _) (hlo : _) (hhi : _) (hne : t.st.cur ≠ x) :
    (gather x (t.step v cnt hcnt hpar hlo hhi).st.alloc).length =
      (gather x t.st.alloc).length := by
  dsimp [T1State.step, WalkState.stepT1]
  rw [gather_append, gather_singleton_ne hne, List.append_nil]

def T1State.toT2 {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt_pos : 1 ≤ cnt)
    (hcnt : cnt + 2 ≤ t.len)
    (heven : (t.len - cnt) % 2 = 0)
    (hlo : 2 * t.a + t.len - 1 ≤ t.st.cur + v + 1)
    (hhi : t.st.cur + v ≤ 2 * t.a + t.len - 1 + 1) :
    T2State L₀ len₀ u₀ :=
  let h := (t.len - cnt) / 2
  let a' := if t.st.cur + v = 2 * t.a + t.len then t.a + 1 else t.a
  let d' := t.st.cur + v + 1 - (a' + h)
  { st := t.st.stepT2One t.a t.len v a' d' h t.hrem
      (by dsimp [a']; split_ifs <;> omega)
      (by dsimp [a', d', h]; split_ifs <;> omega)
      (by dsimp [a', d', h]; split_ifs <;> omega)
      (by dsimp [a', d', h]; split_ifs <;> omega)
    a := a'
    d := d'
    H := h
    hrem := rfl
    hH := by dsimp [h]; omega
    hdisj := by dsimp [a', d', h]; split_ifs <;> omega }

lemma T1State.toT2_sum {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt_pos : _) (hcnt : _) (heven : _) (hlo : _) (hhi : _) :
    let t2 := t.toT2 v cnt hcnt_pos hcnt heven hlo hhi
    t2.a + t2.d + t2.H - 1 = t.st.cur + v := by
  dsimp [T1State.toT2]; split_ifs <;> omega

lemma T1State.toT2_H {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt_pos : _) (hcnt : _) (heven : _) (hlo : _) (hhi : _) :
    (t.toT2 v cnt hcnt_pos hcnt heven hlo hhi).H = (t.len - cnt) / 2 := rfl

lemma T1State.toT2_cur {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt_pos : _) (hcnt : _) (heven : _) (hlo : _) (hhi : _) :
    (t.toT2 v cnt hcnt_pos hcnt heven hlo hhi).st.cur = v := rfl

lemma T1State.toT2_alloc_mem {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt_pos : _) (hcnt : _) (heven : _) (hlo : _) (hhi : _) (vs : List ℕ)
    (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ vs) (hcur : t.st.cur ∈ vs) :
    ∀ p ∈ (t.toT2 v cnt hcnt_pos hcnt heven hlo hhi).st.alloc, p.1 ∈ vs := by
  intro p hp
  simp only [T1State.toT2, WalkState.stepT2One, List.mem_append, List.mem_singleton] at hp
  rcases hp with h | rfl
  · exact hsub p h
  · exact hcur

lemma T1State.toT2_gather_eq {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt : ℕ)
    (hcnt_pos : _) (hcnt : _) (heven : _) (hlo : _) (hhi : _) :
    (gather t.st.cur (t.toT2 v cnt hcnt_pos hcnt heven hlo hhi).st.alloc).length =
      (gather t.st.cur t.st.alloc).length + cnt := by
  dsimp [T1State.toT2, WalkState.stepT2One]
  rw [gather_append, gather_singleton_eq, List.length_append, List.length_append,
    List.length_append, List.length_range', List.length_range', List.length_range']
  split_ifs <;> omega

lemma T1State.toT2_gather_ne {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀) (v cnt x : ℕ)
    (hcnt_pos : _) (hcnt : _) (heven : _) (hlo : _) (hhi : _) (hne : t.st.cur ≠ x) :
    (gather x (t.toT2 v cnt hcnt_pos hcnt heven hlo hhi).st.alloc).length =
      (gather x t.st.alloc).length := by
  dsimp [T1State.toT2, WalkState.stepT2One]
  rw [gather_append, gather_singleton_ne hne, List.append_nil]

def T2State.step {L₀ len₀ u₀ : ℕ} (t : T2State L₀ len₀ u₀) (v cnt : ℕ)
    (heven : cnt % 2 = 0)
    (hcnt : cnt + 2 ≤ 2 * t.H)
    (hlo : t.a + t.d + t.H - 1 ≤ t.st.cur + v + cnt / 2)
    (hhi : t.st.cur + v ≤ t.a + t.d + t.H - 1 + cnt / 2) :
    T2State L₀ len₀ u₀ :=
  let h := t.H - cnt / 2
  let S := t.a + t.d + t.H - 1
  let a' := if S ≤ t.st.cur + v then t.a + (t.st.cur + v - S) else t.a
  let d' := t.st.cur + v + 1 - (a' + h)
  { st := t.st.stepT2Two t.a t.d t.H v a' d' h t.hrem
      (by dsimp [a', S]; split_ifs <;> omega)
      (by dsimp [a', S, h]; split_ifs <;> omega)
      (by dsimp [a', d', S, h]; split_ifs <;> omega)
      (by dsimp [a', d', S, h]; split_ifs <;> omega)
      (by dsimp [a', d', S, h]; split_ifs <;> omega)
    a := a'
    d := d'
    H := h
    hrem := rfl
    hH := by dsimp [h]; omega
    hdisj := by dsimp [a', d', S, h]; have := t.hdisj; split_ifs <;> omega }

lemma T2State.step_cur {L₀ len₀ u₀ : ℕ} (t : T2State L₀ len₀ u₀) (v cnt : ℕ)
    (heven : _) (hcnt : _) (hlo : _) (hhi : _) :
    (t.step v cnt heven hcnt hlo hhi).st.cur = v := rfl

lemma T2State.step_H {L₀ len₀ u₀ : ℕ} (t : T2State L₀ len₀ u₀) (v cnt : ℕ)
    (heven : _) (hcnt : _) (hlo : _) (hhi : _) :
    (t.step v cnt heven hcnt hlo hhi).H = t.H - cnt / 2 := rfl

lemma T2State.step_sum {L₀ len₀ u₀ : ℕ} (t : T2State L₀ len₀ u₀) (v cnt : ℕ)
    (heven : _) (hcnt : _) (hlo : _) (hhi : _) :
    let t2 := t.step v cnt heven hcnt hlo hhi
    t2.a + t2.d + t2.H - 1 = t.st.cur + v := by
  dsimp [T2State.step]; split_ifs <;> omega

lemma T2State.step_alloc_mem {L₀ len₀ u₀ : ℕ} (t : T2State L₀ len₀ u₀) (v cnt : ℕ)
    (heven : _) (hcnt : _) (hlo : _) (hhi : _) (vs : List ℕ)
    (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ vs) (hcur : t.st.cur ∈ vs) :
    ∀ p ∈ (t.step v cnt heven hcnt hlo hhi).st.alloc, p.1 ∈ vs := by
  intro p hp
  simp only [T2State.step, WalkState.stepT2Two, List.mem_append, List.mem_singleton] at hp
  rcases hp with h | rfl
  · exact hsub p h
  · exact hcur

lemma T2State.step_gather_eq {L₀ len₀ u₀ : ℕ} (t : T2State L₀ len₀ u₀) (v cnt : ℕ)
    (heven : _) (hcnt : _) (hlo : _) (hhi : _) :
    (gather t.st.cur (t.step v cnt heven hcnt hlo hhi).st.alloc).length =
      (gather t.st.cur t.st.alloc).length + cnt := by
  dsimp [T2State.step, WalkState.stepT2Two]
  rw [gather_append, gather_singleton_eq, List.length_append, List.length_append,
    List.length_append, List.length_append,
    List.length_range', List.length_range', List.length_range', List.length_range']
  split_ifs <;> omega

lemma T2State.step_gather_ne {L₀ len₀ u₀ : ℕ} (t : T2State L₀ len₀ u₀) (v cnt x : ℕ)
    (heven : _) (hcnt : _) (hlo : _) (hhi : _) (hne : t.st.cur ≠ x) :
    (gather x (t.step v cnt heven hcnt hlo hhi).st.alloc).length =
      (gather x t.st.alloc).length := by
  dsimp [T2State.step, WalkState.stepT2Two]
  rw [gather_append, gather_singleton_ne hne, List.append_nil]

def altVert (N i : ℕ) : ℕ :=
  if i % 2 = 0 then N - i / 2 else (i + 1) / 2

def altVertList (N s : ℕ) : List ℕ :=
  (List.range (2 * s + 1)).map (altVert N)

lemma altVert_zero (N : ℕ) : altVert N 0 = N := by simp [altVert]

lemma altVert_inj {N s i j : ℕ} (hN : 2 * s + 1 ≤ N)
    (hi : i < 2 * s + 1) (hj : j < 2 * s + 1) (heq : altVert N i = altVert N j) :
    i = j := by
  unfold altVert at heq
  split_ifs at heq <;> omega

lemma altVertList_nodup {N s : ℕ} (hN : 2 * s + 1 ≤ N) : (altVertList N s).Nodup := by
  unfold altVertList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  exact altVert_inj hN hi hj h

lemma altVert_mem_list {N s i : ℕ} (hi : i < 2 * s + 1) :
    altVert N i ∈ altVertList N s := by
  unfold altVertList
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

lemma altVert_sum_adj {N s i : ℕ} (hN : 2 * s + 1 ≤ N) (hi : i + 1 < 2 * s + 1) :
    altVert N i + altVert N (i + 1) = if i % 2 = 0 then N + 1 else N := by
  unfold altVert
  split_ifs <;> omega

lemma altVert_sum_three {N s i : ℕ} (hN : 2 * s + 1 ≤ N) (hi : i + 3 < 2 * s + 1) :
    altVert N i + altVert N (i + 3) = if i % 2 = 0 then N + 2 else N - 1 := by
  unfold altVert
  split_ifs <;> omega

lemma altVert_sum_five {N s i : ℕ} (hN : 2 * s + 1 ≤ N) (hi : i + 5 < 2 * s + 1) :
    altVert N i + altVert N (i + 5) = if i % 2 = 0 then N + 3 else N - 2 := by
  unfold altVert
  split_ifs <;> omega

lemma altVertList_perm_ranges {N s : ℕ} (hN : 2 * s + 1 ≤ N) :
    (altVertList N s).Perm (List.range' 1 s ++ List.range' (N - s) (s + 1)) := by
  unfold altVertList
  induction s with
  | zero => simp [altVert]
  | succ k ih =>
    have hN' : 2 * k + 1 ≤ N := by omega
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append]
    simp only [List.map_singleton]
    have hv1 : altVert N (2 * k + 1) = k + 1 := by unfold altVert; split_ifs <;> omega
    have hv2 : altVert N (2 * k + 1 + 1) = N - (k + 1) := by unfold altVert; split_ifs <;> omega
    rw [hv1, hv2]
    refine Perm.trans (Perm.append_right _ (Perm.append_right _ (ih hN'))) ?_
    have hr1 : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      have := range'_succ_split 1 k 1
      have h1k : 1 + k = k + 1 := by omega
      rw [h1k] at this; simpa using this
    have hr2 : List.range' (N - (k + 1)) (k + 1 + 1) =
        (N - (k + 1)) :: List.range' (N - k) (k + 1) := by
      rw [List.range'_succ]
      have heq : N - (k + 1) + 1 = N - k := by omega
      rw [heq]
    rw [hr1, hr2]
    simp only [List.append_assoc]
    apply Perm.append_left
    have h1 : (List.range' (N - k) (k + 1) ++ ([k + 1] ++ [N - (k + 1)])).Perm
        (([k + 1] ++ [N - (k + 1)]) ++ List.range' (N - k) (k + 1)) := List.perm_append_comm
    simpa [List.append_assoc] using h1

lemma altVertList_verts_perm {N s : ℕ} (hN : 2 * s + 1 ≤ N) :
    (0 :: (altVertList N s ++ List.range' (s + 1) (N - 2 * s - 1))).Perm (List.range (N + 1)) := by
  refine Perm.trans (Perm.cons 0 (Perm.append_right _ (altVertList_perm_ranges hN))) ?_
  have h1 : (0 :: ((List.range' 1 s ++ List.range' (N - s) (s + 1)) ++ List.range' (s + 1) (N - 2 * s - 1))).Perm
      (0 :: (List.range' 1 s ++ (List.range' (s + 1) (N - 2 * s - 1) ++ List.range' (N - s) (s + 1)))) := by
    apply Perm.cons
    simp only [List.append_assoc]
    exact Perm.append_left _ List.perm_append_comm
  refine Perm.trans h1 ?_
  have hs1 : List.range' 1 s ++ List.range' (s + 1) (N - 2 * s - 1) = List.range' 1 (N - s - 1) := by
    have := range'_succ_split 1 s (N - 2 * s - 1)
    have h1s : 1 + s = s + 1 := by omega
    have h2 : s + (N - 2 * s - 1) = N - s - 1 := by omega
    rw [h1s, h2] at this; exact this.symm
  have hs2 : List.range' 1 (N - s - 1) ++ List.range' (N - s) (s + 1) = List.range' 1 N := by
    have := range'_succ_split 1 (N - s - 1) (s + 1)
    have h1s : 1 + (N - s - 1) = N - s := by omega
    have h2 : N - s - 1 + (s + 1) = N := by omega
    rw [h1s, h2] at this; exact this.symm
  have hs0 : 0 :: List.range' 1 N = List.range (N + 1) := by
    have := range'_succ_split 0 1 N
    rw [range'_zero] at this
    have h1N : 1 + N = N + 1 := by omega
    rw [h1N] at this
    simpa [List.range'_succ] using this.symm
  rw [← List.append_assoc, hs1, hs2, hs0]

lemma altVertList_weights_perm {N s : ℕ} (hN : 2 * s + 1 ≤ N) :
    (altVertList N s ++ (List.range' (s + 1) (N - 2 * s - 1)).map (distNat N)).Perm
      (List.range' 1 N) := by
  have hmap := range'_map_distNat_high (u := N) (L := s + 1) (len := N - 2 * s - 1) (by omega)
  have hlo : N + 1 - (s + 1 + (N - 2 * s - 1)) = s + 1 := by omega
  rw [hlo] at hmap
  refine Perm.trans (Perm.append (altVertList_perm_ranges hN) hmap) ?_
  have h1 : ((List.range' 1 s ++ List.range' (N - s) (s + 1)) ++ List.range' (s + 1) (N - 2 * s - 1)).Perm
      (List.range' 1 s ++ (List.range' (s + 1) (N - 2 * s - 1) ++ List.range' (N - s) (s + 1))) := by
    simp only [List.append_assoc]
    exact Perm.append_left _ List.perm_append_comm
  refine Perm.trans h1 ?_
  have hs1 : List.range' 1 s ++ List.range' (s + 1) (N - 2 * s - 1) = List.range' 1 (N - s - 1) := by
    have := range'_succ_split 1 s (N - 2 * s - 1)
    have h1s : 1 + s = s + 1 := by omega
    have h2 : s + (N - 2 * s - 1) = N - s - 1 := by omega
    rw [h1s, h2] at this; exact this.symm
  have hs2 : List.range' 1 (N - s - 1) ++ List.range' (N - s) (s + 1) = List.range' 1 N := by
    have := range'_succ_split 1 (N - s - 1) (s + 1)
    have h1s : 1 + (N - s - 1) = N - s := by omega
    have h2 : N - s - 1 + (s + 1) = N := by omega
    rw [h1s, h2] at this; exact this.symm
  rw [← List.append_assoc, hs1, hs2]

structure AltAlloc (counts : List ℕ) (s : ℕ) where
  hlen : counts.length = 2 * s + 1
  alloc : List (ℕ × List ℕ)
  hsub : ∀ p ∈ alloc, p.1 ∈ altVertList (counts.length + counts.sum) s
  hVerts : (alloc.flatMap Prod.snd).Perm (List.range' (s + 1) counts.sum)
  hWeights :
    (alloc.flatMap (fun p => p.2.map (distNat p.1))).Perm
      ((List.range' (s + 1) counts.sum).map (distNat (counts.length + counts.sum)))
  hCounts : ∀ (i : ℕ) (hi : i < counts.length),
    (gather (altVert (counts.length + counts.sum) i) alloc).length = counts[i]

lemma flatMap_cons_perm {α β : Type*} (l : List α) (f : α → β) (g : α → List β) :
    (l.flatMap (fun x => f x :: g x)).Perm (l.map f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    apply Perm.cons
    refine Perm.trans (Perm.append_left _ ih) ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact Perm.append_right _ List.perm_append_comm

def AltAlloc.toD4 {counts : List ℕ} {s : ℕ} (aa : AltAlloc counts s) : D4 counts :=
  let N := counts.length + counts.sum
  let vs := altVertList N s
  have hN : 2 * s + 1 ≤ N := by have := aa.hlen; omega
  { N := N
    ch := vs.map (fun v => (v, gather v aa.alloc))
    hLen := by
      have heq : (vs.map (fun v => (v, gather v aa.alloc))).map (fun p => p.2.length) = counts := by
        apply List.ext_getElem
        · simp [vs, altVertList, aa.hlen]
        · intro i h1 h2
          simp only [List.getElem_map, vs, altVertList, List.getElem_range]
          exact aa.hCounts i h2
      rw [heq]
    hVerts := by
      have hfm : (vs.map (fun v => (v, gather v aa.alloc))).flatMap (fun p => p.1 :: p.2) =
          vs.flatMap (fun v => v :: gather v aa.alloc) := List.flatMap_map ..
      rw [hfm]
      refine Perm.trans (Perm.cons 0 (flatMap_cons_perm vs id (fun v => gather v aa.alloc))) ?_
      simp only [List.map_id]
      have hg := flatMap_gather_verts vs (altVertList_nodup hN) aa.alloc aa.hsub
      have hsum : N - 2 * s - 1 = counts.sum := by have := aa.hlen; omega
      refine Perm.trans (Perm.cons 0 (Perm.append_left vs (hg.trans aa.hVerts))) ?_
      rw [← hsum]
      exact altVertList_verts_perm hN
    hWeights := by
      have hfm : (vs.map (fun v => (v, gather v aa.alloc))).flatMap
          (fun p => p.1 :: p.2.map (distNat p.1)) =
          vs.flatMap (fun v => v :: (gather v aa.alloc).map (distNat v)) := List.flatMap_map ..
      rw [hfm]
      refine Perm.trans (flatMap_cons_perm vs id (fun v => (gather v aa.alloc).map (distNat v))) ?_
      simp only [List.map_id]
      have hg := flatMap_gather_weights vs (altVertList_nodup hN) aa.alloc aa.hsub
      have hsum : N - 2 * s - 1 = counts.sum := by have := aa.hlen; omega
      have hres := altVertList_weights_perm hN
      rw [hsum] at hres
      exact Perm.trans (Perm.append_left vs (hg.trans aa.hWeights)) hres }

lemma perm_filter_not_append_filter {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter (fun x => !p x) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.not_false]
      exact Perm.cons a ih
    · simp only [List.filter_cons, hpa, Bool.not_true]
      exact List.perm_middle.trans (Perm.cons a ih)

lemma flatMap_perm_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    exact Perm.append (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

lemma flatMap_flatMap_eq {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_append, ih]

def pairSplit {α : Type*} (s : ℕ) (mask : ℕ → Bool) (f : ℕ → α) : List α × List α :=
  let js := List.range s
  let kept := (js.filter (fun j => !mask j)).flatMap (fun j => [f (2 * j), f (2 * j + 1)])
  let moved := (js.filter (fun j => mask j)).flatMap (fun j => [f (2 * j), f (2 * j + 1)])
  (kept, moved)

lemma pairSplit_perm {α : Type*} (s : ℕ) (mask : ℕ → Bool) (f : ℕ → α) :
    ((pairSplit s mask f).1 ++ (pairSplit s mask f).2).Perm
      ((List.range (2 * s)).map f) := by
  unfold pairSplit
  have h1 : (((List.range s).filter (fun j => !mask j)).flatMap (fun j => [f (2 * j), f (2 * j + 1)]) ++
      ((List.range s).filter (fun j => mask j)).flatMap (fun j => [f (2 * j), f (2 * j + 1)])) =
      (((List.range s).filter (fun j => !mask j) ++ (List.range s).filter (fun j => mask j)).flatMap
        (fun j => [f (2 * j), f (2 * j + 1)])) := by
    rw [List.flatMap_append]
  rw [h1]
  have hf : ((List.range s).filter (fun j => !mask j) ++ (List.range s).filter (fun j => mask j)).Perm
      (List.range s) :=
    perm_filter_not_append_filter mask (List.range s)
  refine Perm.trans (hf.flatMap (fun _ _ => Perm.refl _)) ?_
  clear h1 hf
  induction s with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, h2,
      List.range_succ, List.range_succ, List.map_append, List.map_append]
    simp only [List.map_singleton, List.append_assoc]
    exact Perm.append_right _ ih

def AltAlloc.toD5Method1 {counts : List ℕ} {s : ℕ} (aa : AltAlloc counts s) (mask : ℕ → Bool) :
    D5 ((pairSplit s mask (fun i => counts[i]!)).1 ++ [counts[2 * s]!])
       (pairSplit s mask (fun i => counts[i]!)).2 :=
  let N := counts.length + counts.sum
  have hN : 2 * s + 1 ≤ N := by have := aa.hlen; omega
  let entry : ℕ → ℕ × List ℕ := fun i => (altVert N i, gather (altVert N i) aa.alloc)
  let ps := pairSplit s mask entry
  let chA := ps.1 ++ [entry (2 * s)]
  let chB := ps.2
  have hchPerm : (chA ++ chB).Perm ((altVertList N s).map (fun v => (v, gather v aa.alloc))) := by
    have h1 : ((ps.1 ++ [entry (2 * s)]) ++ ps.2).Perm ((ps.1 ++ ps.2) ++ [entry (2 * s)]) := by
      simp only [List.append_assoc]
      exact Perm.append_left _ List.perm_append_comm
    refine Perm.trans h1 ?_
    refine Perm.trans (Perm.append_right _ (pairSplit_perm s mask entry)) ?_
    unfold altVertList
    rw [List.range_succ, List.map_append, List.map_append, List.map_map]
    simp [entry, Function.comp_def]
  { M := N + 1
    r₀ := 0
    r₁ := N + 1
    chA := chA
    chB := chB
    hLenA := by
      have hmap : ∀ j < 2 * s + 1, (entry j).2.length = counts[j]! := by
        intro j hj
        have hj' : j < counts.length := by have := aa.hlen; omega
        simp only [entry, getElem!_pos counts j hj']
        exact aa.hCounts j hj'
      have heq : chA.map (fun p => p.2.length) =
          (pairSplit s mask (fun i => counts[i]!)).1 ++ [counts[2 * s]!] := by
        simp only [chA, ps, pairSplit, List.map_append, List.map_singleton, List.map_flatMap]
        congr 1
        · apply List.flatMap_congr
          intro j hj
          rw [List.mem_filter, List.mem_range] at hj
          simp [hmap (2 * j) (by omega), hmap (2 * j + 1) (by omega)]
        · exact congrArg (fun x => [x]) (hmap (2 * s) (by omega))
      rw [heq]
    hLenB := by
      have hmap : ∀ j < 2 * s + 1, (entry j).2.length = counts[j]! := by
        intro j hj
        have hj' : j < counts.length := by have := aa.hlen; omega
        simp only [entry, getElem!_pos counts j hj']
        exact aa.hCounts j hj'
      have heq : chB.map (fun p => p.2.length) = (pairSplit s mask (fun i => counts[i]!)).2 := by
        simp only [chB, ps, pairSplit, List.map_flatMap]
        apply List.flatMap_congr
        intro j hj
        rw [List.mem_filter, List.mem_range] at hj
        simp [hmap (2 * j) (by omega), hmap (2 * j + 1) (by omega)]
      rw [heq]
    hVerts := by
      rw [← List.flatMap_append]
      let hd4 := aa.toD4
      have h1 : (0 :: (N + 1) :: (chA ++ chB).flatMap (fun p => p.1 :: p.2)).Perm
          ((0 :: hd4.ch.flatMap (fun p => p.1 :: p.2)) ++ [N + 1]) := by
        refine Perm.trans (Perm.cons 0 (Perm.cons (N + 1) (hchPerm.flatMap (fun _ _ => Perm.refl _)))) ?_
        have hs : (0 :: (N + 1) :: hd4.ch.flatMap (fun p => p.1 :: p.2)).Perm
            ((N + 1) :: 0 :: hd4.ch.flatMap (fun p => p.1 :: p.2)) :=
          Perm.swap _ _ _
        exact Perm.trans hs (List.perm_append_singleton _ _).symm
      refine Perm.trans h1 ?_
      refine Perm.trans (hd4.hVerts.append_right [N + 1]) ?_
      exact Perm.of_eq (List.range_succ (n := N + 1)).symm
    hWeights := by
      have hBswap :
          (chB.flatMap (fun p => distNat (N + 1) p.1 :: p.2.map (distNat p.1))).Perm
          (chB.flatMap (fun p => distNat 0 p.1 :: p.2.map (distNat p.1))) := by
        simp only [chB, ps, pairSplit, flatMap_flatMap_eq]
        apply flatMap_perm_congr
        intro j hj
        rw [List.mem_filter, List.mem_range] at hj
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, entry]
        have hsum : altVert N (2 * j) + altVert N (2 * j + 1) = N + 1 := by
          have := altVert_sum_adj hN (i := 2 * j) (by omega)
          simpa using this
        have hd1 : distNat (N + 1) (altVert N (2 * j)) = distNat 0 (altVert N (2 * j + 1)) := by
          apply distNat_sym; omega
        have hd2 : distNat (N + 1) (altVert N (2 * j + 1)) = distNat 0 (altVert N (2 * j)) := by
          apply distNat_sym; omega
        rw [hd1, hd2]
        have hsw : ((distNat 0 (altVert N (2 * j + 1)) :: (gather (altVert N (2 * j)) aa.alloc).map (distNat (altVert N (2 * j)))) ++
            (distNat 0 (altVert N (2 * j)) :: (gather (altVert N (2 * j + 1)) aa.alloc).map (distNat (altVert N (2 * j + 1))))).Perm
            ((distNat 0 (altVert N (2 * j)) :: (gather (altVert N (2 * j)) aa.alloc).map (distNat (altVert N (2 * j)))) ++
            (distNat 0 (altVert N (2 * j + 1)) :: (gather (altVert N (2 * j + 1)) aa.alloc).map (distNat (altVert N (2 * j + 1))))) := by
          simp only [List.cons_append]
          have p1 : (distNat 0 (altVert N (2 * j + 1)) ::
              ((gather (altVert N (2 * j)) aa.alloc).map (distNat (altVert N (2 * j))) ++
               distNat 0 (altVert N (2 * j)) :: (gather (altVert N (2 * j + 1)) aa.alloc).map (distNat (altVert N (2 * j + 1))))).Perm
              (distNat 0 (altVert N (2 * j + 1)) :: distNat 0 (altVert N (2 * j)) ::
              ((gather (altVert N (2 * j)) aa.alloc).map (distNat (altVert N (2 * j))) ++
               (gather (altVert N (2 * j + 1)) aa.alloc).map (distNat (altVert N (2 * j + 1))))) :=
            Perm.cons _ List.perm_middle
          have p2 : (distNat 0 (altVert N (2 * j)) ::
              ((gather (altVert N (2 * j)) aa.alloc).map (distNat (altVert N (2 * j))) ++
               distNat 0 (altVert N (2 * j + 1)) :: (gather (altVert N (2 * j + 1)) aa.alloc).map (distNat (altVert N (2 * j + 1))))).Perm
              (distNat 0 (altVert N (2 * j)) :: distNat 0 (altVert N (2 * j + 1)) ::
              ((gather (altVert N (2 * j)) aa.alloc).map (distNat (altVert N (2 * j))) ++
               (gather (altVert N (2 * j + 1)) aa.alloc).map (distNat (altVert N (2 * j + 1))))) :=
            Perm.cons _ List.perm_middle
          exact p1.trans ((Perm.swap _ _ _).trans p2.symm)
        exact hsw
      refine Perm.trans (Perm.cons _ (Perm.append_left _ hBswap)) ?_
      rw [← List.flatMap_append, distNat_zero_left]
      have h0 : (chA ++ chB).flatMap (fun p => distNat 0 p.1 :: p.2.map (distNat p.1)) =
          (chA ++ chB).flatMap (fun p => p.1 :: p.2.map (distNat p.1)) := by
        apply List.flatMap_congr; intro p _; simp [distNat_zero_left]
      rw [h0]
      refine Perm.trans (Perm.cons (N + 1) (hchPerm.flatMap (fun _ _ => Perm.refl _))) ?_
      let hd4 := aa.toD4
      have h1 : ((N + 1) :: hd4.ch.flatMap (fun p => p.1 :: p.2.map (distNat p.1))).Perm
          (hd4.ch.flatMap (fun p => p.1 :: p.2.map (distNat p.1)) ++ [N + 1]) :=
        (List.perm_append_singleton _ _).symm
      refine Perm.trans h1 ?_
      refine Perm.trans (hd4.hWeights.append_right [N + 1]) ?_
      have hr := range'_one_append N 1
      change (List.range' 1 N ++ [N + 1]).Perm (List.range' 1 (N + 1))
      simpa using Perm.of_eq hr }

lemma T1State.step_exists {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀)
    {vs : List ℕ} (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ vs)
    {u S : ℕ} (hcur : t.st.cur = u) (hu : u ∈ vs) (hS : 2 * t.a + t.len - 1 = S)
    (v cnt : ℕ) (hcnt : cnt < t.len)
    (hpar : (S + cnt + (u + v)) % 2 = 0)
    (hlo : S ≤ u + v + cnt) (hhi : u + v ≤ S + cnt) :
    ∃ t' : T1State L₀ len₀ u₀,
      t'.st.cur = v ∧
      t'.len = t.len - cnt ∧
      2 * t'.a + t'.len - 1 = u + v ∧
      (∀ p ∈ t'.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t'.st.alloc).length =
        (gather x t.st.alloc).length + if x = u then cnt else 0) := by
  refine ⟨t.step v cnt hcnt (by rw [hcur, hS]; exact hpar) (by rw [hcur, hS]; exact hlo)
      (by rw [hcur, hS]; exact hhi), rfl, rfl, ?_, ?_, ?_⟩
  · rw [T1State.step_sum, hcur]
  · exact T1State.step_alloc_mem _ _ _ _ _ _ _ vs hsub (hcur ▸ hu)
  · intro x
    by_cases hxu : x = u
    · subst hxu
      have h := T1State.step_gather_eq t v cnt hcnt
        (by rw [hcur, hS]; exact hpar) (by rw [hcur, hS]; exact hlo) (by rw [hcur, hS]; exact hhi)
      simpa [hcur] using h
    · have hne : t.st.cur ≠ x := by rw [hcur]; exact Ne.symm hxu
      have h := T1State.step_gather_ne t v cnt x hcnt
        (by rw [hcur, hS]; exact hpar) (by rw [hcur, hS]; exact hlo) (by rw [hcur, hS]; exact hhi) hne
      simpa [hxu] using h

lemma T1State.toT2_exists {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀)
    {vs : List ℕ} (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ vs)
    {u S : ℕ} (hcur : t.st.cur = u) (hu : u ∈ vs) (hS : 2 * t.a + t.len - 1 = S)
    (v cnt : ℕ) (hpos : 1 ≤ cnt) (hcnt : cnt + 2 ≤ t.len) (hev : (t.len - cnt) % 2 = 0)
    (hlo : S ≤ u + v + 1) (hhi : u + v ≤ S + 1) :
    ∃ t2 : T2State L₀ len₀ u₀,
      t2.st.cur = v ∧
      2 * t2.H = t.len - cnt ∧
      t2.a + t2.d + t2.H - 1 = u + v ∧
      (∀ p ∈ t2.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t2.st.alloc).length =
        (gather x t.st.alloc).length + if x = u then cnt else 0) := by
  refine ⟨t.toT2 v cnt hpos hcnt hev (by rw [hcur, hS]; exact hlo) (by rw [hcur, hS]; exact hhi),
    rfl, ?_, ?_, ?_, ?_⟩
  · rw [T1State.toT2_H]; omega
  · rw [T1State.toT2_sum, hcur]
  · exact T1State.toT2_alloc_mem _ _ _ _ _ _ _ _ vs hsub (hcur ▸ hu)
  · intro x
    by_cases hxu : x = u
    · subst hxu
      have h := T1State.toT2_gather_eq t v cnt hpos hcnt hev
        (by rw [hcur, hS]; exact hlo) (by rw [hcur, hS]; exact hhi)
      simpa [hcur] using h
    · have hne : t.st.cur ≠ x := by rw [hcur]; exact Ne.symm hxu
      have h := T1State.toT2_gather_ne t v cnt x hpos hcnt hev
        (by rw [hcur, hS]; exact hlo) (by rw [hcur, hS]; exact hhi) hne
      simpa [hxu] using h

lemma T2State.step_exists {L₀ len₀ u₀ : ℕ} (t : T2State L₀ len₀ u₀)
    {vs : List ℕ} (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ vs)
    {u S : ℕ} (hcur : t.st.cur = u) (hu : u ∈ vs) (hS : t.a + t.d + t.H - 1 = S)
    (v cnt : ℕ) (hev : cnt % 2 = 0) (hcnt : cnt + 2 ≤ 2 * t.H)
    (hlo : S ≤ u + v + cnt / 2) (hhi : u + v ≤ S + cnt / 2) :
    ∃ t' : T2State L₀ len₀ u₀,
      t'.st.cur = v ∧
      2 * t'.H = 2 * t.H - cnt ∧
      t'.a + t'.d + t'.H - 1 = u + v ∧
      (∀ p ∈ t'.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t'.st.alloc).length =
        (gather x t.st.alloc).length + if x = u then cnt else 0) := by
  refine ⟨t.step v cnt hev hcnt (by rw [hcur, hS]; exact hlo) (by rw [hcur, hS]; exact hhi),
    rfl, ?_, ?_, ?_, ?_⟩
  · rw [T2State.step_H]; omega
  · rw [T2State.step_sum, hcur]
  · exact T2State.step_alloc_mem _ _ _ _ _ _ _ vs hsub (hcur ▸ hu)
  · intro x
    by_cases hxu : x = u
    · subst hxu
      have h := T2State.step_gather_eq t v cnt hev hcnt
        (by rw [hcur, hS]; exact hlo) (by rw [hcur, hS]; exact hhi)
      simpa [hcur] using h
    · have hne : t.st.cur ≠ x := by rw [hcur]; exact Ne.symm hxu
      have h := T2State.step_gather_ne t v cnt x hev hcnt
        (by rw [hcur, hS]; exact hlo) (by rw [hcur, hS]; exact hhi) hne
      simpa [hxu] using h

lemma drop_sum_eq_add {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (l.drop i).sum = l[i] + (l.drop (i + 1)).sum := by
  rw [List.drop_eq_getElem_cons hi, List.sum_cons]

lemma drop_sum_4 {l : List ℕ} {pos : ℕ} (h : pos + 3 < l.length) :
    (l.drop pos).sum = l[pos] + l[pos + 1] + l[pos + 2] + l[pos + 3] + (l.drop (pos + 4)).sum := by
  have d0 := drop_sum_eq_add (l := l) (i := pos) (by omega)
  have d1 := drop_sum_eq_add (l := l) (i := pos + 1) (by omega)
  have d2 := drop_sum_eq_add (l := l) (i := pos + 2) (by omega)
  have d3 := drop_sum_eq_add (l := l) (i := pos + 3) (by omega)
  rw [show pos + 1 + 1 = pos + 2 by omega] at d1
  rw [show pos + 2 + 1 = pos + 3 by omega] at d2
  rw [show pos + 3 + 1 = pos + 4 by omega] at d3
  omega

lemma drop_sum_5 {l : List ℕ} {pos : ℕ} (h : pos + 4 < l.length) :
    (l.drop pos).sum =
      l[pos] + l[pos + 1] + l[pos + 2] + l[pos + 3] + l[pos + 4] + (l.drop (pos + 5)).sum := by
  have d4 := drop_sum_4 (l := l) (pos := pos) (by omega)
  have d5 := drop_sum_eq_add (l := l) (i := pos + 4) (by omega)
  rw [show pos + 4 + 1 = pos + 5 by omega] at d5
  omega

lemma drop_sum_7 {l : List ℕ} {pos : ℕ} (h : pos + 6 < l.length) :
    (l.drop pos).sum =
      l[pos] + l[pos + 1] + l[pos + 2] + l[pos + 3] + l[pos + 4] + l[pos + 5] + l[pos + 6] +
        (l.drop (pos + 7)).sum := by
  have d5 := drop_sum_5 (l := l) (pos := pos) (by omega)
  have d6 := drop_sum_eq_add (l := l) (i := pos + 5) (by omega)
  have d7 := drop_sum_eq_add (l := l) (i := pos + 6) (by omega)
  rw [show pos + 5 + 1 = pos + 6 by omega] at d6
  rw [show pos + 6 + 1 = pos + 7 by omega] at d7
  omega

lemma drop_sum_zero_iff {l : List ℕ} {k : ℕ} :
    (l.drop k).sum = 0 ↔ ∀ (i : ℕ) (hi : i < l.length), k ≤ i → l[i] = 0 := by
  constructor
  · intro h i hi hki
    have hmem : l[i] ∈ l.drop k := by
      have hidx : i - k < (l.drop k).length := by simp; omega
      have heq : (l.drop k)[i - k] = l[i] := by simp [Nat.add_sub_cancel' hki]
      rw [← heq]
      exact List.getElem_mem hidx
    exact List.sum_eq_zero_iff.mp h l[i] hmem
  · intro h
    rw [List.sum_eq_zero_iff]
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨j, hj, rfl⟩
    simp only [List.length_drop] at hj
    simp only [List.getElem_drop]
    exact h (k + j) (by omega) (by omega)

structure AltPrefix (counts : List ℕ) (s pos : ℕ) where
  hlen : counts.length = 2 * s + 1
  hpos : pos < counts.length
  t : T1State (s + 1) counts.sum (counts.length + counts.sum)
  hcur : t.st.cur = altVert (counts.length + counts.sum) pos
  htlen : t.len = (counts.drop pos).sum
  hsum : 2 * t.a + t.len - 1 =
    if pos % 2 = 0 then counts.length + counts.sum else counts.length + counts.sum + 1
  hsub : ∀ p ∈ t.st.alloc, p.1 ∈ altVertList (counts.length + counts.sum) s
  hprev : ∀ (i : ℕ) (hi : i < counts.length),
    (gather (altVert (counts.length + counts.sum) i) t.st.alloc).length =
      if i < pos then counts[i] else 0

def altAllocZero (counts : List ℕ) (s : ℕ) (hlen : counts.length = 2 * s + 1)
    (hsum : counts.sum = 0) : AltAlloc counts s where
  hlen := hlen
  alloc := []
  hsub := by intro p hp; cases hp
  hVerts := by simp [hsum]
  hWeights := by simp [hsum]
  hCounts := by
    intro i hi
    have h0 := (drop_sum_zero_iff (l := counts) (k := 0)).mp (by simpa using hsum) i hi (Nat.zero_le _)
    simp [gather_nil, h0]

def AltPrefix.init (counts : List ℕ) (s : ℕ) (hlen : counts.length = 2 * s + 1)
    (hsum : 1 ≤ counts.sum) : AltPrefix counts s 0 where
  hlen := hlen
  hpos := by omega
  t := T1State.init (s + 1) counts.sum (counts.length + counts.sum) hsum
  hcur := by simp [T1State.init, WalkState.init, altVert_zero]
  htlen := by simp [T1State.init]
  hsum := by simp [T1State.init]; omega
  hsub := by intro p hp; simp [T1State.init, WalkState.init] at hp
  hprev := by intro i hi; simp [T1State.init, WalkState.init, gather_nil]

def finishT1ToAltAlloc {counts : List ℕ} {s endIdx : ℕ}
    (hlen : counts.length = 2 * s + 1) (hend : endIdx < counts.length)
    (t : T1State (s + 1) counts.sum (counts.length + counts.sum))
    (hcur : t.st.cur = altVert (counts.length + counts.sum) endIdx)
    (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ altVertList (counts.length + counts.sum) s)
    (hcnts : ∀ (i : ℕ) (hi : i < counts.length),
      (gather (altVert (counts.length + counts.sum) i) t.st.alloc).length +
        (if i = endIdx then t.len else 0) = counts[i]) :
    AltAlloc counts s where
  hlen := hlen
  alloc := t.st.finish
  hsub := by
    intro p hp
    simp only [WalkState.finish, List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact hsub p h
    · rw [hcur]; exact altVert_mem_list (by omega)
  hVerts := t.st.finish_verts
  hWeights := t.st.finish_weights
  hCounts := by
    intro i hi
    have hN : 2 * s + 1 ≤ counts.length + counts.sum := by omega
    simp only [WalkState.finish, gather_append, List.length_append, hcur]
    by_cases hEq : i = endIdx
    · subst hEq
      rw [gather_singleton_eq, t.hrem, List.length_range']
      simpa using hcnts i hi
    · have hne : altVert (counts.length + counts.sum) endIdx ≠ altVert (counts.length + counts.sum) i := by
        intro h; exact hEq (altVert_inj hN (by omega) (by omega) h).symm
      rw [gather_singleton_ne hne, List.length_nil]
      simpa [hEq] using hcnts i hi

def finishT2ToAltAlloc {counts : List ℕ} {s endIdx : ℕ}
    (hlen : counts.length = 2 * s + 1) (hend : endIdx < counts.length)
    (t : T2State (s + 1) counts.sum (counts.length + counts.sum))
    (hcur : t.st.cur = altVert (counts.length + counts.sum) endIdx)
    (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ altVertList (counts.length + counts.sum) s)
    (hcnts : ∀ (i : ℕ) (hi : i < counts.length),
      (gather (altVert (counts.length + counts.sum) i) t.st.alloc).length +
        (if i = endIdx then 2 * t.H else 0) = counts[i]) :
    AltAlloc counts s where
  hlen := hlen
  alloc := t.st.finish
  hsub := by
    intro p hp
    simp only [WalkState.finish, List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact hsub p h
    · rw [hcur]; exact altVert_mem_list (by omega)
  hVerts := t.st.finish_verts
  hWeights := t.st.finish_weights
  hCounts := by
    intro i hi
    have hN : 2 * s + 1 ≤ counts.length + counts.sum := by omega
    simp only [WalkState.finish, gather_append, List.length_append, hcur]
    by_cases hEq : i = endIdx
    · subst hEq
      rw [gather_singleton_eq, t.hrem, List.length_append, List.length_range', List.length_range']
      have h2 : t.H + t.H = 2 * t.H := by omega
      rw [h2]
      simpa using hcnts i hi
    · have hne : altVert (counts.length + counts.sum) endIdx ≠ altVert (counts.length + counts.sum) i := by
        intro h; exact hEq (altVert_inj hN (by omega) (by omega) h).symm
      rw [gather_singleton_ne hne, List.length_nil]
      simpa [hEq] using hcnts i hi

lemma AltPrefix.finishZeros {counts : List ℕ} {s pos : ℕ} (ap : AltPrefix counts s pos)
    (hrem0 : (counts.drop (pos + 1)).sum = 0) : Nonempty (AltAlloc counts s) :=
  ⟨finishT1ToAltAlloc ap.hlen ap.hpos ap.t ap.hcur ap.hsub (by
    intro i hi
    rw [ap.hprev i hi]
    have hdrop := drop_sum_eq_add ap.hpos
    have htail := (drop_sum_zero_iff (l := counts) (k := pos + 1)).mp hrem0
    by_cases h1 : i < pos
    · rw [if_pos h1, if_neg (by omega)]; omega
    · by_cases h2 : i = pos
      · subst h2; rw [if_neg h1, if_pos rfl]; have := ap.htlen; omega
      · rw [if_neg h1, if_neg h2]; have := htail i hi (by omega); omega)⟩

lemma AltPrefix.stepB1 {counts : List ℕ} {s pos : ℕ} (ap : AltPrefix counts s pos)
    (hnext : pos + 1 < counts.length)
    (hodd : counts[pos]'(ap.hpos) % 2 = 1)
    (hrem_pos : 1 ≤ (counts.drop (pos + 1)).sum) :
    Nonempty (AltPrefix counts s (pos + 1)) := by
  set N := counts.length + counts.sum
  have hN : 2 * s + 1 ≤ N := by have := ap.hlen; omega
  have hdrop := drop_sum_eq_add ap.hpos
  have hadj := altVert_sum_adj hN (i := pos) (by have := ap.hlen; omega)
  obtain ⟨t1, hc1, hl1, hs1, hsub1, hg1⟩ :=
    ap.t.step_exists ap.hsub ap.hcur (altVert_mem_list (by have := ap.hlen; omega)) ap.hsum
      (altVert N (pos + 1)) (counts[pos]'(ap.hpos))
      (by have := ap.htlen; omega)
      (by rw [hadj]; split_ifs <;> omega)
      (by rw [hadj]; split_ifs <;> omega)
      (by rw [hadj]; split_ifs <;> omega)
  refine ⟨⟨ap.hlen, hnext, t1, hc1, by have := ap.htlen; omega,
    by rw [hs1, hadj]; split_ifs <;> omega, hsub1, ?_⟩⟩
  intro i hi
  rw [hg1, ap.hprev i hi]
  by_cases hip : i = pos
  · subst hip; simp
  · have hne : altVert N i ≠ altVert N pos := fun h =>
      hip (altVert_inj hN (by have := ap.hlen; omega) (by have := ap.hlen; omega) h)
    rw [if_neg hne]; split_ifs <;> omega

lemma T1State.step_delta {L₀ len₀ u₀ : ℕ} (t : T1State L₀ len₀ u₀)
    {vs : List ℕ} (hsub : ∀ p ∈ t.st.alloc, p.1 ∈ vs)
    {u S : ℕ} (hcur : t.st.cur = u) (hu : u ∈ vs) (hS : 2 * t.a + t.len - 1 = S)
    (v cnt d : ℕ) (hcnt : cnt < t.len)
    (hdist : u + v = S + d ∨ S = u + v + d)
    (hge : d ≤ cnt) (hpar : (cnt - d) % 2 = 0) :
    ∃ t' : T1State L₀ len₀ u₀,
      t'.st.cur = v ∧
      t'.len = t.len - cnt ∧
      2 * t'.a + t'.len - 1 = u + v ∧
      (∀ p ∈ t'.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t'.st.alloc).length =
        (gather x t.st.alloc).length + if x = u then cnt else 0) :=
  t.step_exists hsub hcur hu hS v cnt hcnt
    (by rcases hdist with h | h <;> omega)
    (by rcases hdist with h | h <;> omega)
    (by rcases hdist with h | h <;> omega)

lemma walk_B2_half {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (v0 v1 vnext S0 c0 c1 : ℕ)
    (hm0 : v0 ∈ vs) (hm1 : v1 ∈ vs)
    (hcur0 : t0.st.cur = v0) (hS0 : 2 * t0.a + t0.len - 1 = S0)
    (hlen0 : c0 + c1 < t0.len)
    (hc0 : 2 ≤ c0 ∧ c0 % 2 = 0) (hc1 : c1 % 2 = 0)
    (hd1 : v0 + v1 = S0 + 1 ∨ S0 = v0 + v1 + 1)
    (hd3 : v0 + vnext = (v0 + v1) + 1 ∨ v0 + v1 = (v0 + vnext) + 1) :
    ∃ t3 : T1State L₀ len₀ u₀,
      t3.st.cur = vnext ∧
      t3.len = t0.len - (c0 + c1) ∧
      2 * t3.a + t3.len - 1 = v0 + vnext ∧
      (∀ p ∈ t3.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t3.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = v0 then 1 else 0) + (if x = v1 then c1 else 0) +
        (if x = v0 then c0 - 1 else 0)) := by
  obtain ⟨t1, hc1', hl1, hs1, hsub1, hg1⟩ :=
    t0.step_delta hsub0 hcur0 hm0 hS0 v1 1 1 (by omega) hd1 (by omega) (by omega)
  obtain ⟨t2, hc2', hl2, hs2, hsub2, hg2⟩ :=
    t1.step_delta hsub1 hc1' hm1 hs1 v0 c1 0 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  have hs2' : 2 * t2.a + t2.len - 1 = v0 + v1 := by rw [hs2, Nat.add_comm]
  obtain ⟨t3, hc3', hl3, hs3, hsub3, hg3⟩ :=
    t2.step_delta hsub2 hc2' hm0 hs2' vnext (c0 - 1) 1 (by omega) hd3 (by omega) (by omega)
  refine ⟨t3, hc3', by omega, hs3, hsub3, fun x => ?_⟩
  rw [hg3, hg2, hg1]

lemma walk_B4_generic {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (v0 v1 v2 v3 v4 S0 c0 c1 c2 c3 : ℕ)
    (hm0 : v0 ∈ vs) (hm1 : v1 ∈ vs) (hm2 : v2 ∈ vs) (hm3 : v3 ∈ vs)
    (hcur0 : t0.st.cur = v0) (hS0 : 2 * t0.a + t0.len - 1 = S0)
    (hlen0 : c0 + c1 + c2 + c3 < t0.len)
    (hc0 : 2 ≤ c0 ∧ c0 % 2 = 0) (hc1 : c1 % 2 = 0) (hc2 : c2 % 2 = 0) (hc3 : 2 ≤ c3 ∧ c3 % 2 = 0)
    (hd1 : v0 + v1 = S0 + 1 ∨ S0 = v0 + v1 + 1)
    (hd3 : v0 + v3 = (v0 + v1) + 1 ∨ v0 + v1 = (v0 + v3) + 1)
    (hd4 : v2 + v3 = (v0 + v3) + 1 ∨ v0 + v3 = (v2 + v3) + 1)
    (hd6 : v3 + v4 = (v2 + v3) + 1 ∨ v2 + v3 = (v3 + v4) + 1) :
    ∃ t6 : T1State L₀ len₀ u₀,
      t6.st.cur = v4 ∧
      t6.len = t0.len - (c0 + c1 + c2 + c3) ∧
      2 * t6.a + t6.len - 1 = v3 + v4 ∧
      (∀ p ∈ t6.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t6.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = v0 then 1 else 0) + (if x = v1 then c1 else 0) +
        (if x = v0 then c0 - 1 else 0) + (if x = v3 then 1 else 0) +
        (if x = v2 then c2 else 0) + (if x = v3 then c3 - 1 else 0)) := by
  obtain ⟨t3, hc3', hl3, hs3, hsub3, hg3⟩ :=
    walk_B2_half t0 hsub0 v0 v1 v3 S0 c0 c1 hm0 hm1 hcur0 hS0 (by omega) hc0 hc1 hd1 hd3
  obtain ⟨t6, hc6', hl6, hs6, hsub6, hg6⟩ :=
    walk_B2_half t3 hsub3 v3 v2 v4 (v0 + v3) c3 c2 hm3 hm2 hc3' hs3 (by omega) hc3 hc2
      (by rwa [Nat.add_comm v3 v2]) (by rwa [Nat.add_comm v3 v2])
  refine ⟨t6, hc6', by omega, hs6, hsub6, fun x => ?_⟩
  rw [hg6, hg3]

lemma AltPrefix.stepB4 {counts : List ℕ} {s pos : ℕ} (ap : AltPrefix counts s pos)
    (hnext : pos + 4 < counts.length)
    (hc0 : 2 ≤ counts[pos]'(by omega) ∧ counts[pos]'(by omega) % 2 = 0)
    (hc1 : counts[pos + 1]'(by omega) % 2 = 0)
    (hc2 : counts[pos + 2]'(by omega) % 2 = 0)
    (hc3 : 2 ≤ counts[pos + 3]'(by omega) ∧ counts[pos + 3]'(by omega) % 2 = 0)
    (hrem_pos : 1 ≤ (counts.drop (pos + 4)).sum) :
    Nonempty (AltPrefix counts s (pos + 4)) := by
  let N := counts.length + counts.sum
  have hN : 2 * s + 1 ≤ N := by have := ap.hlen; omega
  have hdrop := drop_sum_4 (l := counts) (pos := pos) (by omega)
  let v0 := altVert N pos
  let v1 := altVert N (pos + 1)
  let v2 := altVert N (pos + 2)
  let v3 := altVert N (pos + 3)
  let v4 := altVert N (pos + 4)
  have hv01 : v0 + v1 = if pos % 2 = 0 then N + 1 else N := altVert_sum_adj hN (by have := ap.hlen; omega)
  have hv03 : v0 + v3 = if pos % 2 = 0 then N + 2 else N - 1 := altVert_sum_three hN (by have := ap.hlen; omega)
  have hv23 : v2 + v3 = if pos % 2 = 0 then N + 1 else N := by
    have := altVert_sum_adj hN (i := pos + 2) (by have := ap.hlen; omega)
    have hm : (pos + 2) % 2 = pos % 2 := by omega
    simpa [v2, v3, hm] using this
  have hv34 : v3 + v4 = if pos % 2 = 0 then N else N + 1 := by
    have := altVert_sum_adj hN (i := pos + 3) (by have := ap.hlen; omega)
    change v3 + v4 = _ at this; rw [this]; split_ifs <;> omega
  obtain ⟨t6, hc6', hl6, hs6, hsub6, hg6⟩ :=
    walk_B4_generic ap.t ap.hsub v0 v1 v2 v3 v4
      (if pos % 2 = 0 then N else N + 1)
      counts[pos] counts[pos + 1] counts[pos + 2] counts[pos + 3]
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      ap.hcur ap.hsum (by have := ap.htlen; omega) hc0 hc1 hc2 hc3
      (by rw [hv01]; split_ifs <;> omega)
      (by rw [hv01, hv03]; split_ifs <;> omega)
      (by rw [hv03, hv23]; split_ifs <;> omega)
      (by rw [hv23, hv34]; split_ifs <;> omega)
  have hsum4 : 2 * t6.a + t6.len - 1 =
      if (pos + 4) % 2 = 0 then counts.length + counts.sum else counts.length + counts.sum + 1 := by
    rw [hs6, hv34]
    have hmod : (pos + 4) % 2 = pos % 2 := by omega
    simp only [hmod, N]
  refine ⟨⟨ap.hlen, hnext, t6, hc6', by have := ap.htlen; omega, hsum4, hsub6, ?_⟩⟩
  intro i hi
  rw [hg6, ap.hprev i hi]
  have heq : ∀ j < 4, altVert N i = altVert N (pos + j) ↔ i = pos + j := fun j hj =>
    ⟨fun h => altVert_inj hN (by have := ap.hlen; omega) (by have := ap.hlen; omega) h, fun h => by rw [h]⟩
  have e0 : (altVert N i = v0) ↔ i = pos := by simpa [v0] using heq 0 (by omega)
  have e1 : (altVert N i = v1) ↔ i = pos + 1 := heq 1 (by omega)
  have e2 : (altVert N i = v2) ↔ i = pos + 2 := heq 2 (by omega)
  have e3 : (altVert N i = v3) ↔ i = pos + 3 := heq 3 (by omega)
  rw [show counts.length + counts.sum = N from rfl]
  simp only [e0, e1, e2, e3]
  by_cases h0 : i = pos
  · subst h0
    have n0 : ¬ i < i := by omega
    have n1 : ¬ i = i + 1 := by omega
    have n2 : ¬ i = i + 2 := by omega
    have n3 : ¬ i = i + 3 := by omega
    have p4 : i < i + 4 := by omega
    simp only [n0, n1, n2, n3, p4, if_false, if_true, Nat.zero_add, Nat.add_zero]
    omega
  · by_cases h1 : i = pos + 1
    · subst h1
      have n0 : ¬ pos + 1 < pos := by omega
      have n2 : ¬ pos + 1 = pos + 2 := by omega
      have n3 : ¬ pos + 1 = pos + 3 := by omega
      have p4 : pos + 1 < pos + 4 := by omega
      simp only [n0, h0, n2, n3, p4, if_false, if_true, Nat.zero_add, Nat.add_zero]
    · by_cases h2 : i = pos + 2
      · subst h2
        have n0 : ¬ pos + 2 < pos := by omega
        have n3 : ¬ pos + 2 = pos + 3 := by omega
        have p4 : pos + 2 < pos + 4 := by omega
        simp only [n0, h0, h1, n3, p4, if_false, if_true, Nat.zero_add, Nat.add_zero]
      · by_cases h3 : i = pos + 3
        · subst h3
          have n0 : ¬ pos + 3 < pos := by omega
          have p4 : pos + 3 < pos + 4 := by omega
          simp only [n0, h0, h1, h2, p4, if_false, if_true, Nat.zero_add, Nat.add_zero]
          omega
        · simp only [h0, h1, h2, h3, if_false, Nat.add_zero]
          by_cases hlt : i < pos
          · have p4 : i < pos + 4 := by omega
            simp only [hlt, p4, if_true]
          · have n4 : ¬ i < pos + 4 := by omega
            simp only [hlt, n4, if_false]

lemma finishT2Chain {counts : List ℕ} {s : ℕ} (hlen : counts.length = 2 * s + 1) :
    ∀ (rem : ℕ) (pos : ℕ), pos < counts.length →
      rem = counts.length - pos →
      ∀ (t : T2State (s + 1) counts.sum (counts.length + counts.sum)),
      t.st.cur = altVert (counts.length + counts.sum) pos →
      2 * t.H = (counts.drop pos).sum →
      t.a + t.d + t.H - 1 =
        (if pos % 2 = 0 then counts.length + counts.sum else counts.length + counts.sum + 1) →
      (∀ p ∈ t.st.alloc, p.1 ∈ altVertList (counts.length + counts.sum) s) →
      (∀ (i : ℕ) (hi : i < counts.length),
        (gather (altVert (counts.length + counts.sum) i) t.st.alloc).length =
          if i < pos then counts[i] else 0) →
      (∀ (i : ℕ) (hi : i < counts.length), pos ≤ i →
        counts[i] % 2 = 0 ∧ (counts[i] = 0 → (counts.drop (i + 1)).sum = 0)) →
      Nonempty (AltAlloc counts s) := by
  intro rem
  induction rem with
  | zero => intro pos hpos hrem; omega
  | succ k ih =>
    intro pos hpos hrem t hcur h2H hsum hsub hprev heven
    let N := counts.length + counts.sum
    have hN : 2 * s + 1 ≤ N := by omega
    by_cases hz : (counts.drop (pos + 1)).sum = 0
    · refine ⟨finishT2ToAltAlloc hlen hpos t hcur hsub ?_⟩
      intro i hi
      rw [hprev i hi]
      have hdrop := drop_sum_eq_add hpos
      have htail := (drop_sum_zero_iff (l := counts) (k := pos + 1)).mp hz
      by_cases h1 : i < pos
      · rw [if_pos h1, if_neg (by omega)]; omega
      · by_cases h2 : i = pos
        · subst h2; rw [if_neg h1, if_pos rfl]; omega
        · rw [if_neg h1, if_neg h2]; have := htail i hi (by omega); omega
    · have hnext : pos + 1 < counts.length := by
        by_contra hge
        have hnil : counts.drop (pos + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp [hnil] at hz
      have hcp := heven pos hpos (le_refl pos)
      have hc_ge2 : 2 ≤ counts[pos] := by
        by_contra hlt
        exact hz (hcp.2 (by omega))
      have hdrop := drop_sum_eq_add hpos
      have hnext_ge2 : 2 ≤ (counts.drop (pos + 1)).sum := by
        have hex : ∃ j, ∃ hj : j < counts.length, pos + 1 ≤ j ∧ counts[j] ≠ 0 := by
          by_contra hall
          apply hz
          rw [drop_sum_zero_iff]
          intro j hj hle
          by_contra hnz
          exact hall ⟨j, hj, hle, hnz⟩
        rcases hex with ⟨j, hj, hle, hnz⟩
        have hj_ev := (heven j hj (by omega)).1
        have hmem : counts[j] ∈ counts.drop (pos + 1) := by
          have hidx : j - (pos + 1) < (counts.drop (pos + 1)).length := by simp; omega
          have heq : (counts.drop (pos + 1))[j - (pos + 1)] = counts[j] := by
            simp [Nat.add_sub_cancel' hle]
          rw [← heq]; exact List.getElem_mem hidx
        exact le_trans (by omega) (List.le_sum_of_mem hmem)
      have hadj := altVert_sum_adj hN (i := pos) (by omega)
      obtain ⟨t', hc', h2H', hs', hsub', hg'⟩ :=
        t.step_exists hsub hcur (altVert_mem_list (by omega)) hsum
          (altVert N (pos + 1)) counts[pos] hcp.1 (by omega)
          (by rw [hadj]; split_ifs <;> omega) (by rw [hadj]; split_ifs <;> omega)
      refine ih (pos + 1) hnext (by omega) t' hc' (by omega)
        (by rw [hs', hadj]; split_ifs <;> omega) hsub' ?_ (fun i hi hle => heven i hi (by omega))
      intro i hi
      rw [hg', hprev i hi]
      by_cases hip : i = pos
      · subst hip; simp
      · have hne : altVert N i ≠ altVert N pos := fun h =>
          hip (altVert_inj hN (by omega) (by omega) h)
        rw [if_neg hne]; split_ifs <;> omega

lemma AltPrefix.finishT1T2 {counts : List ℕ} {s : ℕ} :
    ∀ (rem : ℕ) (pos : ℕ), AltPrefix counts s pos →
      rem = counts.length - pos →
      (∀ (i : ℕ) (hi : i < counts.length), pos ≤ i →
        (counts[i] = 0 → (counts.drop (i + 1)).sum = 0) ∧
        (counts[i] % 2 = 0 → ∀ (j : ℕ) (hj : j < counts.length), i ≤ j → counts[j] % 2 = 0)) →
      Nonempty (AltAlloc counts s) := by
  intro rem
  induction rem with
  | zero => intro pos ap hrem; have := ap.hpos; omega
  | succ k ih =>
    intro pos ap hrem hord
    let N := counts.length + counts.sum
    have hN : 2 * s + 1 ≤ N := by have := ap.hlen; omega
    by_cases hz : (counts.drop (pos + 1)).sum = 0
    · exact ap.finishZeros hz
    · have hnext : pos + 1 < counts.length := by
        by_contra hge
        have hnil : counts.drop (pos + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp [hnil] at hz
      have hdrop := drop_sum_eq_add ap.hpos
      by_cases hnext_odd : counts[pos + 1] % 2 = 1
      · have hpos_odd : counts[pos]'(ap.hpos) % 2 = 1 := by
          by_contra hne
          have := (hord pos ap.hpos (le_refl _)).2 (by omega) (pos + 1) hnext (by omega)
          omega
        obtain ⟨ap'⟩ := ap.stepB1 hnext hpos_odd (by omega)
        exact ih (pos + 1) ap' (by omega) (fun i hi hle => hord i hi (by omega))
      · have hall_ev : ∀ (i : ℕ) (hi : i < counts.length), pos + 1 ≤ i →
            counts[i] % 2 = 0 ∧ (counts[i] = 0 → (counts.drop (i + 1)).sum = 0) :=
          fun i hi hle => ⟨(hord (pos + 1) hnext (by omega)).2 (by omega) i hi hle,
            (hord i hi (by omega)).1⟩
        have hpos_pos : 1 ≤ counts[pos]'(ap.hpos) := by
          by_contra hlt
          exact hz ((hord pos ap.hpos (le_refl _)).1 (by omega))
        have hrem_ev : (counts.drop (pos + 1)).sum % 2 = 0 := by
          have haux : ∀ (l : List ℕ), (∀ x ∈ l, x % 2 = 0) → l.sum % 2 = 0 := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t iht =>
              simp only [List.sum_cons]
              have ha := hl a (List.mem_cons_self ..)
              have ht := iht (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              omega
          apply haux
          intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨j, hj, rfl⟩
          simp only [List.length_drop] at hj
          simp only [List.getElem_drop]
          exact (hall_ev (pos + 1 + j) (by omega) (by omega)).1
        have hadj := altVert_sum_adj hN (i := pos) (by have := ap.hlen; omega)
        obtain ⟨t2, hc2, h2H2, hs2, hsub2, hg2⟩ :=
          ap.t.toT2_exists ap.hsub ap.hcur (altVert_mem_list (by have := ap.hlen; omega)) ap.hsum
            (altVert N (pos + 1)) (counts[pos]'(ap.hpos)) hpos_pos
            (by have := ap.htlen; omega) (by have := ap.htlen; omega)
            (by rw [hadj]; split_ifs <;> omega) (by rw [hadj]; split_ifs <;> omega)
        refine finishT2Chain ap.hlen k (pos + 1) hnext (by omega) t2 hc2
          (by have := ap.htlen; omega) (by rw [hs2, hadj]; split_ifs <;> omega) hsub2 ?_ hall_ev
        intro i hi
        rw [hg2, ap.hprev i hi]
        by_cases hip : i = pos
        · subst hip; simp
        · have hne : altVert N i ≠ altVert N pos := fun h =>
            hip (altVert_inj hN (by have := ap.hlen; omega) (by have := ap.hlen; omega) h)
          rw [if_neg hne]; split_ifs <;> omega

lemma walk_S4_generic {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (v0 v1 v2 v3 S0 c0 c1 c2 c3 : ℕ)
    (hm0 : v0 ∈ vs) (hm1 : v1 ∈ vs) (hm3 : v3 ∈ vs)
    (hcur0 : t0.st.cur = v0) (hS0 : 2 * t0.a + t0.len - 1 = S0)
    (hlen0 : t0.len = c0 + c1 + c2 + c3)
    (hc0 : 2 ≤ c0 ∧ c0 % 2 = 0) (hc1 : c1 % 2 = 0) (hc2 : 1 ≤ c2) (hc3 : c3 % 2 = 1)
    (hd1 : v0 + v1 = S0 + 1 ∨ S0 = v0 + v1 + 1)
    (hd3 : v0 + v3 = (v0 + v1) + 1 ∨ v0 + v1 = (v0 + v3) + 1)
    (hd4 : v2 + v3 = (v0 + v3) + 1 ∨ v0 + v3 = (v2 + v3) + 1) :
    ∃ t4 : T1State L₀ len₀ u₀,
      t4.st.cur = v2 ∧ t4.len = c2 ∧
      (∀ p ∈ t4.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t4.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = v0 then 1 else 0) + (if x = v1 then c1 else 0) +
        (if x = v0 then c0 - 1 else 0) + (if x = v3 then c3 else 0)) := by
  obtain ⟨t1, hc1', hl1, hs1, hsub1, hg1⟩ :=
    t0.step_delta hsub0 hcur0 hm0 hS0 v1 1 1 (by omega) hd1 (by omega) (by omega)
  obtain ⟨t2, hc2', hl2, hs2, hsub2, hg2⟩ :=
    t1.step_delta hsub1 hc1' hm1 hs1 v0 c1 0 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  have hs2' : 2 * t2.a + t2.len - 1 = v0 + v1 := by rw [hs2, Nat.add_comm]
  obtain ⟨t3, hc3', hl3, hs3, hsub3, hg3⟩ :=
    t2.step_delta hsub2 hc2' hm0 hs2' v3 (c0 - 1) 1 (by omega) hd3 (by omega) (by omega)
  obtain ⟨t4, hc4', hl4, _, hsub4, hg4⟩ :=
    t3.step_delta hsub3 hc3' hm3 hs3 v2 c3 1 (by omega) (by rwa [Nat.add_comm v3 v2]) (by omega) (by omega)
  refine ⟨t4, hc4', by omega, hsub4, fun x => ?_⟩
  rw [hg4, hg3, hg2, hg1]

lemma AltPrefix.finishS4 {counts : List ℕ} {s pos : ℕ} (ap : AltPrefix counts s pos)
    (hnext : pos + 3 < counts.length)
    (hc0 : 2 ≤ counts[pos]'(by omega) ∧ counts[pos]'(by omega) % 2 = 0)
    (hc1 : counts[pos + 1]'(by omega) % 2 = 0)
    (hc2 : 1 ≤ counts[pos + 2]'(by omega))
    (hc3 : counts[pos + 3]'(by omega) % 2 = 1)
    (hrem0 : (counts.drop (pos + 4)).sum = 0) :
    Nonempty (AltAlloc counts s) := by
  let N := counts.length + counts.sum
  have hN : 2 * s + 1 ≤ N := by have := ap.hlen; omega
  have hdrop := drop_sum_4 (l := counts) (pos := pos) (by omega)
  let v0 := altVert N pos
  let v1 := altVert N (pos + 1)
  let v2 := altVert N (pos + 2)
  let v3 := altVert N (pos + 3)
  have hv01 : v0 + v1 = if pos % 2 = 0 then N + 1 else N := altVert_sum_adj hN (by have := ap.hlen; omega)
  have hv03 : v0 + v3 = if pos % 2 = 0 then N + 2 else N - 1 := altVert_sum_three hN (by have := ap.hlen; omega)
  have hv23 : v2 + v3 = if pos % 2 = 0 then N + 1 else N := by
    have := altVert_sum_adj hN (i := pos + 2) (by have := ap.hlen; omega)
    have hm : (pos + 2) % 2 = pos % 2 := by omega
    simpa [v2, v3, hm] using this
  obtain ⟨t4, hc4', hl4, hsub4, hg4⟩ :=
    walk_S4_generic ap.t ap.hsub v0 v1 v2 v3
      (if pos % 2 = 0 then N else N + 1)
      counts[pos] counts[pos + 1] counts[pos + 2] counts[pos + 3]
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      ap.hcur ap.hsum (by have := ap.htlen; omega) hc0 hc1 hc2 hc3
      (by rw [hv01]; split_ifs <;> omega)
      (by rw [hv01, hv03]; split_ifs <;> omega)
      (by rw [hv03, hv23]; split_ifs <;> omega)
  refine ⟨finishT1ToAltAlloc ap.hlen (show pos + 2 < counts.length by omega) t4 hc4' hsub4 ?_⟩
  intro i hi
  rw [hg4, ap.hprev i hi, hl4]
  have heq : ∀ j < 4, altVert N i = altVert N (pos + j) ↔ i = pos + j := fun j hj =>
    ⟨fun h => altVert_inj hN (by have := ap.hlen; omega) (by have := ap.hlen; omega) h, fun h => by rw [h]⟩
  have e0 : (altVert N i = v0) ↔ i = pos := by simpa [v0] using heq 0 (by omega)
  have e1 : (altVert N i = v1) ↔ i = pos + 1 := heq 1 (by omega)
  have e3 : (altVert N i = v3) ↔ i = pos + 3 := heq 3 (by omega)
  have htail := (drop_sum_zero_iff (l := counts) (k := pos + 4)).mp hrem0
  rw [show counts.length + counts.sum = N from rfl]
  simp only [e0, e1, e3]
  by_cases h0 : i = pos
  · subst h0
    have n0 : ¬ i < i := by omega
    have n1 : ¬ i = i + 1 := by omega
    have n2 : ¬ i = i + 2 := by omega
    have n3 : ¬ i = i + 3 := by omega
    simp only [n0, n1, n2, n3, if_false, if_true, Nat.zero_add, Nat.add_zero]
    omega
  · by_cases h1 : i = pos + 1
    · subst h1
      have n0 : ¬ pos + 1 < pos := by omega
      have n2 : ¬ pos + 1 = pos + 2 := by omega
      have n3 : ¬ pos + 1 = pos + 3 := by omega
      simp only [n0, h0, n2, n3, if_false, if_true, Nat.zero_add, Nat.add_zero]
    · by_cases h2 : i = pos + 2
      · subst h2
        have n0 : ¬ pos + 2 < pos := by omega
        have n3 : ¬ pos + 2 = pos + 3 := by omega
        simp only [n0, h0, h1, n3, if_false, if_true, Nat.zero_add, Nat.add_zero]
      · by_cases h3 : i = pos + 3
        · subst h3
          have n0 : ¬ pos + 3 < pos := by omega
          simp only [n0, h0, h1, h2, if_false, if_true, Nat.zero_add, Nat.add_zero]
        · simp only [h0, h1, h2, h3, if_false, Nat.add_zero]
          by_cases hlt : i < pos
          · simp only [hlt, if_true]
          · simp only [hlt, if_false]; have := htail i hi (by omega); omega

lemma walk_S5_generic {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (v0 v1 v2 v3 v4 S0 c0 c1 c2 c3 c4 : ℕ)
    (hm0 : v0 ∈ vs) (hm1 : v1 ∈ vs) (hm2 : v2 ∈ vs) (hm3 : v3 ∈ vs)
    (hcur0 : t0.st.cur = v0) (hS0 : 2 * t0.a + t0.len - 1 = S0)
    (hlen0 : t0.len = c0 + c1 + c2 + c3 + c4)
    (hc0 : 2 ≤ c0 ∧ c0 % 2 = 0) (hc1 : c1 % 2 = 1) (hc2 : c2 % 2 = 1) (hc3 : c3 % 2 = 1) (hc4 : 1 ≤ c4)
    (hd1 : v0 + v3 = S0 + 2 ∨ S0 = v0 + v3 + 2)
    (hd2 : v2 + v3 = (v0 + v3) + 1 ∨ v0 + v3 = (v2 + v3) + 1)
    (hd3 : v1 + v2 = (v2 + v3) + 1 ∨ v2 + v3 = (v1 + v2) + 1)
    (hd4 : v1 + v4 = (v1 + v2) + 1 ∨ v1 + v2 = (v1 + v4) + 1) :
    ∃ t4 : T1State L₀ len₀ u₀,
      t4.st.cur = v4 ∧ t4.len = c4 ∧
      (∀ p ∈ t4.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t4.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = v0 then c0 else 0) + (if x = v3 then c3 else 0) +
        (if x = v2 then c2 else 0) + (if x = v1 then c1 else 0)) := by
  obtain ⟨t1, hc1', hl1, hs1, hsub1, hg1⟩ :=
    t0.step_delta hsub0 hcur0 hm0 hS0 v3 c0 2 (by omega) hd1 (by omega) (by omega)
  obtain ⟨t2, hc2', hl2, hs2, hsub2, hg2⟩ :=
    t1.step_delta hsub1 hc1' hm3 hs1 v2 c3 1 (by omega) (by rwa [Nat.add_comm v3 v2]) (by omega) (by omega)
  have hs2' : 2 * t2.a + t2.len - 1 = v2 + v3 := by rw [hs2, Nat.add_comm]
  obtain ⟨t3, hc3', hl3, hs3, hsub3, hg3⟩ :=
    t2.step_delta hsub2 hc2' hm2 hs2' v1 c2 1 (by omega) (by rwa [Nat.add_comm v2 v1]) (by omega) (by omega)
  have hs3' : 2 * t3.a + t3.len - 1 = v1 + v2 := by rw [hs3, Nat.add_comm]
  obtain ⟨t4, hc4', hl4, _, hsub4, hg4⟩ :=
    t3.step_delta hsub3 hc3' hm1 hs3' v4 c1 1 (by omega) hd4 (by omega) (by omega)
  refine ⟨t4, hc4', by omega, hsub4, fun x => ?_⟩
  rw [hg4, hg3, hg2, hg1]

lemma AltPrefix.finishS5 {counts : List ℕ} {s pos : ℕ} (ap : AltPrefix counts s pos)
    (hnext : pos + 4 < counts.length)
    (hc0 : 2 ≤ counts[pos]'(by omega) ∧ counts[pos]'(by omega) % 2 = 0)
    (hc1 : counts[pos + 1]'(by omega) % 2 = 1)
    (hc2 : counts[pos + 2]'(by omega) % 2 = 1)
    (hc3 : counts[pos + 3]'(by omega) % 2 = 1)
    (hc4 : 1 ≤ counts[pos + 4]'(by omega))
    (hrem0 : (counts.drop (pos + 5)).sum = 0) :
    Nonempty (AltAlloc counts s) := by
  let N := counts.length + counts.sum
  have hN : 2 * s + 1 ≤ N := by have := ap.hlen; omega
  have hdrop := drop_sum_5 (l := counts) (pos := pos) (by omega)
  let v0 := altVert N pos
  let v1 := altVert N (pos + 1)
  let v2 := altVert N (pos + 2)
  let v3 := altVert N (pos + 3)
  let v4 := altVert N (pos + 4)
  have hv03 : v0 + v3 = if pos % 2 = 0 then N + 2 else N - 1 := altVert_sum_three hN (by have := ap.hlen; omega)
  have hv23 : v2 + v3 = if pos % 2 = 0 then N + 1 else N := by
    have := altVert_sum_adj hN (i := pos + 2) (by have := ap.hlen; omega)
    have hm : (pos + 2) % 2 = pos % 2 := by omega
    simpa [v2, v3, hm] using this
  have hv12 : v1 + v2 = if pos % 2 = 0 then N else N + 1 := by
    have := altVert_sum_adj hN (i := pos + 1) (by have := ap.hlen; omega)
    change v1 + v2 = _ at this; rw [this]; split_ifs <;> omega
  have hv14 : v1 + v4 = if pos % 2 = 0 then N - 1 else N + 2 := by
    have := altVert_sum_three hN (i := pos + 1) (by have := ap.hlen; omega)
    change v1 + v4 = _ at this; rw [this]; split_ifs <;> omega
  obtain ⟨t4, hc4', hl4, hsub4, hg4⟩ :=
    walk_S5_generic ap.t ap.hsub v0 v1 v2 v3 v4
      (if pos % 2 = 0 then N else N + 1)
      counts[pos] counts[pos + 1] counts[pos + 2] counts[pos + 3] counts[pos + 4]
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      ap.hcur ap.hsum (by have := ap.htlen; omega) hc0 hc1 hc2 hc3 hc4
      (by rw [hv03]; split_ifs <;> omega)
      (by rw [hv03, hv23]; split_ifs <;> omega)
      (by rw [hv23, hv12]; split_ifs <;> omega)
      (by rw [hv12, hv14]; split_ifs <;> omega)
  refine ⟨finishT1ToAltAlloc ap.hlen hnext t4 hc4' hsub4 ?_⟩
  intro i hi
  rw [hg4, ap.hprev i hi, hl4]
  have heq : ∀ j < 5, altVert N i = altVert N (pos + j) ↔ i = pos + j := fun j hj =>
    ⟨fun h => altVert_inj hN (by have := ap.hlen; omega) (by have := ap.hlen; omega) h, fun h => by rw [h]⟩
  have e0 : (altVert N i = v0) ↔ i = pos := by simpa [v0] using heq 0 (by omega)
  have e1 : (altVert N i = v1) ↔ i = pos + 1 := heq 1 (by omega)
  have e2 : (altVert N i = v2) ↔ i = pos + 2 := heq 2 (by omega)
  have e3 : (altVert N i = v3) ↔ i = pos + 3 := heq 3 (by omega)
  have htail := (drop_sum_zero_iff (l := counts) (k := pos + 5)).mp hrem0
  rw [show counts.length + counts.sum = N from rfl]
  simp only [e0, e1, e2, e3]
  by_cases h0 : i = pos
  · subst h0
    have n0 : ¬ i < i := by omega
    have n1 : ¬ i = i + 1 := by omega
    have n2 : ¬ i = i + 2 := by omega
    have n3 : ¬ i = i + 3 := by omega
    have n4 : ¬ i = i + 4 := by omega
    simp only [n0, n1, n2, n3, n4, if_false, if_true, Nat.zero_add, Nat.add_zero]
  · by_cases h1 : i = pos + 1
    · subst h1
      have n0 : ¬ pos + 1 < pos := by omega
      have n2 : ¬ pos + 1 = pos + 2 := by omega
      have n3 : ¬ pos + 1 = pos + 3 := by omega
      have n4 : ¬ pos + 1 = pos + 4 := by omega
      simp only [n0, h0, n2, n3, n4, if_false, if_true, Nat.zero_add, Nat.add_zero]
    · by_cases h2 : i = pos + 2
      · subst h2
        have n0 : ¬ pos + 2 < pos := by omega
        have n3 : ¬ pos + 2 = pos + 3 := by omega
        have n4 : ¬ pos + 2 = pos + 4 := by omega
        simp only [n0, h0, h1, n3, n4, if_false, if_true, Nat.zero_add, Nat.add_zero]
      · by_cases h3 : i = pos + 3
        · subst h3
          have n0 : ¬ pos + 3 < pos := by omega
          have n4 : ¬ pos + 3 = pos + 4 := by omega
          simp only [n0, h0, h1, h2, n4, if_false, if_true, Nat.zero_add, Nat.add_zero]
        · by_cases h4 : i = pos + 4
          · subst h4
            have n0 : ¬ pos + 4 < pos := by omega
            simp only [n0, h0, h1, h2, h3, if_false, if_true, Nat.zero_add, Nat.add_zero]
          · simp only [h0, h1, h2, h3, h4, if_false, Nat.add_zero]
            by_cases hlt : i < pos
            · simp only [hlt, if_true]
            · simp only [hlt, if_false]; have := htail i hi (by omega); omega

lemma walk_S7_first4 {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (v0 v1 v2 v3 v6 S0 c2 c3 : ℕ)
    (hm0 : v0 ∈ vs) (hm1 : v1 ∈ vs) (hm2 : v2 ∈ vs) (hm3 : v3 ∈ vs)
    (hcur0 : t0.st.cur = v0) (hS0 : 2 * t0.a + t0.len - 1 = S0)
    (hlen0 : 2 + c2 + c3 < t0.len)
    (hc2 : c2 % 2 = 1) (hc3 : 2 ≤ c3 ∧ c3 % 2 = 0)
    (hd1 : v0 + v1 = S0 + 1 ∨ S0 = v0 + v1 + 1)
    (hd2 : v1 + v2 = (v0 + v1) + 1 ∨ v0 + v1 = (v1 + v2) + 1)
    (hd3 : v2 + v3 = (v1 + v2) + 1 ∨ v1 + v2 = (v2 + v3) + 1)
    (hd4 : v3 + v6 = (v2 + v3) + 2 ∨ v2 + v3 = (v3 + v6) + 2) :
    ∃ t4 : T1State L₀ len₀ u₀,
      t4.st.cur = v6 ∧
      t4.len = t0.len - (2 + c2 + c3) ∧
      2 * t4.a + t4.len - 1 = v3 + v6 ∧
      (∀ p ∈ t4.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t4.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = v0 then 1 else 0) + (if x = v1 then 1 else 0) +
        (if x = v2 then c2 else 0) + (if x = v3 then c3 else 0)) := by
  obtain ⟨t1, hc1', hl1, hs1, hsub1, hg1⟩ :=
    t0.step_delta hsub0 hcur0 hm0 hS0 v1 1 1 (by omega) hd1 (by omega) (by omega)
  obtain ⟨t2, hc2', hl2, hs2, hsub2, hg2⟩ :=
    t1.step_delta hsub1 hc1' hm1 hs1 v2 1 1 (by omega) hd2 (by omega) (by omega)
  obtain ⟨t3, hc3', hl3, hs3, hsub3, hg3⟩ :=
    t2.step_delta hsub2 hc2' hm2 hs2 v3 c2 1 (by omega) hd3 (by omega) (by omega)
  obtain ⟨t4, hc4', hl4, hs4, hsub4, hg4⟩ :=
    t3.step_delta hsub3 hc3' hm3 hs3 v6 c3 2 (by omega) hd4 (by omega) (by omega)
  refine ⟨t4, hc4', by omega, hs4, hsub4, fun x => ?_⟩
  rw [hg4, hg3, hg2, hg1]

lemma walk_S7_last4 {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t4 : T1State L₀ len₀ u₀) (hsub4 : ∀ p ∈ t4.st.alloc, p.1 ∈ vs)
    (v0 v1 v3 v4 v5 v6 c0 c1 c4 c5 c6 : ℕ)
    (hm1 : v1 ∈ vs) (hm4 : v4 ∈ vs) (hm5 : v5 ∈ vs) (hm6 : v6 ∈ vs)
    (hcur4 : t4.st.cur = v6) (hS4 : 2 * t4.a + t4.len - 1 = v3 + v6)
    (hlen4 : t4.len = (c0 - 1) + (c1 - 1) + c4 + c5 + c6)
    (hc0 : 2 ≤ c0) (hc1 : 2 ≤ c1 ∧ c1 % 2 = 0)
    (hc4 : 2 ≤ c4 ∧ c4 % 2 = 0) (hc5 : 2 ≤ c5 ∧ c5 % 2 = 0) (hc6 : c6 % 2 = 1)
    (hd5 : v1 + v6 = (v3 + v6) + 1 ∨ v3 + v6 = (v1 + v6) + 1)
    (hd6 : v1 + v4 = (v1 + v6) + 1 ∨ v1 + v6 = (v1 + v4) + 1)
    (hd7 : v4 + v5 = (v1 + v4) + 2 ∨ v1 + v4 = (v4 + v5) + 2)
    (hd8 : v0 + v5 = (v4 + v5) + 2 ∨ v4 + v5 = (v0 + v5) + 2) :
    ∃ t8 : T1State L₀ len₀ u₀,
      t8.st.cur = v0 ∧ t8.len = c0 - 1 ∧
      (∀ p ∈ t8.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t8.st.alloc).length =
        (gather x t4.st.alloc).length +
        (if x = v6 then c6 else 0) + (if x = v1 then c1 - 1 else 0) +
        (if x = v4 then c4 else 0) + (if x = v5 then c5 else 0)) := by
  obtain ⟨t5, hc5', hl5, hs5, hsub5, hg5⟩ :=
    t4.step_delta hsub4 hcur4 hm6 hS4 v1 c6 1 (by omega) (by rwa [Nat.add_comm v6 v1]) (by omega) (by omega)
  have hs5' : 2 * t5.a + t5.len - 1 = v1 + v6 := by rw [hs5, Nat.add_comm]
  obtain ⟨t6, hc6', hl6, hs6, hsub6, hg6⟩ :=
    t5.step_delta hsub5 hc5' hm1 hs5' v4 (c1 - 1) 1 (by omega) hd6 (by omega) (by omega)
  obtain ⟨t7, hc7', hl7, hs7, hsub7, hg7⟩ :=
    t6.step_delta hsub6 hc6' hm4 hs6 v5 c4 2 (by omega) hd7 (by omega) (by omega)
  obtain ⟨t8, hc8', hl8, _, hsub8, hg8⟩ :=
    t7.step_delta hsub7 hc7' hm5 hs7 v0 c5 2 (by omega) (by rwa [Nat.add_comm v5 v0]) (by omega) (by omega)
  refine ⟨t8, hc8', by omega, hsub8, fun x => ?_⟩
  rw [hg8, hg7, hg6, hg5]

lemma walk_S7_generic {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (v0 v1 v2 v3 v4 v5 v6 S0 c0 c1 c2 c3 c4 c5 c6 : ℕ)
    (hm0 : v0 ∈ vs) (hm1 : v1 ∈ vs) (hm2 : v2 ∈ vs) (hm3 : v3 ∈ vs)
    (hm4 : v4 ∈ vs) (hm5 : v5 ∈ vs) (hm6 : v6 ∈ vs)
    (hcur0 : t0.st.cur = v0) (hS0 : 2 * t0.a + t0.len - 1 = S0)
    (hlen0 : t0.len = c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hc0 : 2 ≤ c0 ∧ c0 % 2 = 0) (hc1 : 2 ≤ c1 ∧ c1 % 2 = 0) (hc2 : c2 % 2 = 1)
    (hc3 : 2 ≤ c3 ∧ c3 % 2 = 0) (hc4 : 2 ≤ c4 ∧ c4 % 2 = 0) (hc5 : 2 ≤ c5 ∧ c5 % 2 = 0)
    (hc6 : c6 % 2 = 1)
    (hd1 : v0 + v1 = S0 + 1 ∨ S0 = v0 + v1 + 1)
    (hd2 : v1 + v2 = (v0 + v1) + 1 ∨ v0 + v1 = (v1 + v2) + 1)
    (hd3 : v2 + v3 = (v1 + v2) + 1 ∨ v1 + v2 = (v2 + v3) + 1)
    (hd4 : v3 + v6 = (v2 + v3) + 2 ∨ v2 + v3 = (v3 + v6) + 2)
    (hd5 : v1 + v6 = (v3 + v6) + 1 ∨ v3 + v6 = (v1 + v6) + 1)
    (hd6 : v1 + v4 = (v1 + v6) + 1 ∨ v1 + v6 = (v1 + v4) + 1)
    (hd7 : v4 + v5 = (v1 + v4) + 2 ∨ v1 + v4 = (v4 + v5) + 2)
    (hd8 : v0 + v5 = (v4 + v5) + 2 ∨ v4 + v5 = (v0 + v5) + 2) :
    ∃ t8 : T1State L₀ len₀ u₀,
      t8.st.cur = v0 ∧ t8.len = c0 - 1 ∧
      (∀ p ∈ t8.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t8.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = v0 then 1 else 0) + (if x = v1 then 1 else 0) +
        (if x = v2 then c2 else 0) + (if x = v3 then c3 else 0) +
        (if x = v6 then c6 else 0) + (if x = v1 then c1 - 1 else 0) +
        (if x = v4 then c4 else 0) + (if x = v5 then c5 else 0)) := by
  obtain ⟨t4, hc4', hl4, hs4, hsub4, hg4⟩ :=
    walk_S7_first4 t0 hsub0 v0 v1 v2 v3 v6 S0 c2 c3 hm0 hm1 hm2 hm3 hcur0 hS0 (by omega)
      hc2 hc3 hd1 hd2 hd3 hd4
  obtain ⟨t8, hc8', hl8, hsub8, hg8⟩ :=
    walk_S7_last4 t4 hsub4 v0 v1 v3 v4 v5 v6 c0 c1 c4 c5 c6 hm1 hm4 hm5 hm6 hc4' hs4 (by omega)
      hc0.1 hc1 hc4 hc5 hc6 hd5 hd6 hd7 hd8
  refine ⟨t8, hc8', hl8, hsub8, fun x => ?_⟩
  rw [hg8, hg4]

lemma finishS7_count_eq (i pos c0 c1 c2 c3 c4 c5 c6 ci : ℕ)
    (hc0 : 2 ≤ c0) (hc1 : 2 ≤ c1)
    (h0 : i = pos → ci = c0) (h1 : i = pos + 1 → ci = c1) (h2 : i = pos + 2 → ci = c2)
    (h3 : i = pos + 3 → ci = c3) (h4 : i = pos + 4 → ci = c4) (h5 : i = pos + 5 → ci = c5)
    (h6 : i = pos + 6 → ci = c6) (hgt : pos + 7 ≤ i → ci = 0) :
    (if i < pos then ci else 0) +
      (if i = pos then 1 else 0) + (if i = pos + 1 then 1 else 0) +
      (if i = pos + 2 then c2 else 0) + (if i = pos + 3 then c3 else 0) +
      (if i = pos + 6 then c6 else 0) + (if i = pos + 1 then c1 - 1 else 0) +
      (if i = pos + 4 then c4 else 0) + (if i = pos + 5 then c5 else 0) +
      (if i = pos then c0 - 1 else 0) = ci := by
  by_cases hi0 : i = pos
  · have := h0 hi0; subst hi0
    have n1 : ¬ i = i + 1 := by omega
    have n2 : ¬ i = i + 2 := by omega
    have n3 : ¬ i = i + 3 := by omega
    have n4 : ¬ i = i + 4 := by omega
    have n5 : ¬ i = i + 5 := by omega
    have n6 : ¬ i = i + 6 := by omega
    simp only [lt_self_iff_false, n1, n2, n3, n4, n5, n6, if_false, if_true]; omega
  · by_cases hi1 : i = pos + 1
    · have := h1 hi1; subst hi1
      have n0 : ¬ pos + 1 < pos := by omega
      have n2 : ¬ pos + 1 = pos + 2 := by omega
      have n3 : ¬ pos + 1 = pos + 3 := by omega
      have n4 : ¬ pos + 1 = pos + 4 := by omega
      have n5 : ¬ pos + 1 = pos + 5 := by omega
      have n6 : ¬ pos + 1 = pos + 6 := by omega
      simp only [n0, hi0, n2, n3, n4, n5, n6, if_false, if_true]; omega
    · by_cases hi2 : i = pos + 2
      · have := h2 hi2; subst hi2
        have n0 : ¬ pos + 2 < pos := by omega
        have n3 : ¬ pos + 2 = pos + 3 := by omega
        have n4 : ¬ pos + 2 = pos + 4 := by omega
        have n5 : ¬ pos + 2 = pos + 5 := by omega
        have n6 : ¬ pos + 2 = pos + 6 := by omega
        simp only [n0, hi0, hi1, n3, n4, n5, n6, if_false, if_true]; omega
      · by_cases hi3 : i = pos + 3
        · have := h3 hi3; subst hi3
          have n0 : ¬ pos + 3 < pos := by omega
          have n4 : ¬ pos + 3 = pos + 4 := by omega
          have n5 : ¬ pos + 3 = pos + 5 := by omega
          have n6 : ¬ pos + 3 = pos + 6 := by omega
          simp only [n0, hi0, hi1, hi2, n4, n5, n6, if_false, if_true]; omega
        · by_cases hi4 : i = pos + 4
          · have := h4 hi4; subst hi4
            have n0 : ¬ pos + 4 < pos := by omega
            have n5 : ¬ pos + 4 = pos + 5 := by omega
            have n6 : ¬ pos + 4 = pos + 6 := by omega
            simp only [n0, hi0, hi1, hi2, hi3, n5, n6, if_false, if_true]; omega
          · by_cases hi5 : i = pos + 5
            · have := h5 hi5; subst hi5
              have n0 : ¬ pos + 5 < pos := by omega
              have n6 : ¬ pos + 5 = pos + 6 := by omega
              simp only [n0, hi0, hi1, hi2, hi3, hi4, n6, if_false, if_true]; omega
            · by_cases hi6 : i = pos + 6
              · have := h6 hi6; subst hi6
                have n0 : ¬ pos + 6 < pos := by omega
                simp only [n0, hi0, hi1, hi2, hi3, hi4, hi5, if_false, if_true]; omega
              · simp only [hi0, hi1, hi2, hi3, hi4, hi5, hi6, if_false, Nat.add_zero]
                by_cases hlt : i < pos
                · simp only [hlt, if_true]
                · simp only [hlt, if_false]; have := hgt (by omega); omega

lemma AltPrefix.finishS7 {counts : List ℕ} {s pos : ℕ} (ap : AltPrefix counts s pos)
    (hnext : pos + 6 < counts.length)
    (hc0 : 2 ≤ counts[pos]'(by omega) ∧ counts[pos]'(by omega) % 2 = 0)
    (hc1 : 2 ≤ counts[pos + 1]'(by omega) ∧ counts[pos + 1]'(by omega) % 2 = 0)
    (hc2 : counts[pos + 2]'(by omega) % 2 = 1)
    (hc3 : 2 ≤ counts[pos + 3]'(by omega) ∧ counts[pos + 3]'(by omega) % 2 = 0)
    (hc4 : 2 ≤ counts[pos + 4]'(by omega) ∧ counts[pos + 4]'(by omega) % 2 = 0)
    (hc5 : 2 ≤ counts[pos + 5]'(by omega) ∧ counts[pos + 5]'(by omega) % 2 = 0)
    (hc6 : counts[pos + 6]'(by omega) % 2 = 1)
    (hrem0 : (counts.drop (pos + 7)).sum = 0) :
    Nonempty (AltAlloc counts s) := by
  let N := counts.length + counts.sum
  have hN : 2 * s + 1 ≤ N := by have := ap.hlen; omega
  have hdrop := drop_sum_7 (l := counts) (pos := pos) (by omega)
  let v0 := altVert N pos
  let v1 := altVert N (pos + 1)
  let v2 := altVert N (pos + 2)
  let v3 := altVert N (pos + 3)
  let v4 := altVert N (pos + 4)
  let v5 := altVert N (pos + 5)
  let v6 := altVert N (pos + 6)
  have hv01 : v0 + v1 = if pos % 2 = 0 then N + 1 else N := altVert_sum_adj hN (by have := ap.hlen; omega)
  have hv12 : v1 + v2 = if pos % 2 = 0 then N else N + 1 := by
    have := altVert_sum_adj hN (i := pos + 1) (by have := ap.hlen; omega)
    change v1 + v2 = _ at this; rw [this]; split_ifs <;> omega
  have hv23 : v2 + v3 = if pos % 2 = 0 then N + 1 else N := by
    have := altVert_sum_adj hN (i := pos + 2) (by have := ap.hlen; omega)
    change v2 + v3 = _ at this; rw [this]; split_ifs <;> omega
  have hv36 : v3 + v6 = if pos % 2 = 0 then N - 1 else N + 2 := by
    have := altVert_sum_three hN (i := pos + 3) (by have := ap.hlen; omega)
    change v3 + v6 = _ at this; rw [this]; split_ifs <;> omega
  have hv16 : v1 + v6 = if pos % 2 = 0 then N - 2 else N + 3 := by
    have := altVert_sum_five hN (i := pos + 1) (by have := ap.hlen; omega)
    change v1 + v6 = _ at this; rw [this]; split_ifs <;> omega
  have hv14 : v1 + v4 = if pos % 2 = 0 then N - 1 else N + 2 := by
    have := altVert_sum_three hN (i := pos + 1) (by have := ap.hlen; omega)
    change v1 + v4 = _ at this; rw [this]; split_ifs <;> omega
  have hv45 : v4 + v5 = if pos % 2 = 0 then N + 1 else N := by
    have := altVert_sum_adj hN (i := pos + 4) (by have := ap.hlen; omega)
    change v4 + v5 = _ at this; rw [this]; split_ifs <;> omega
  have hv05 : v0 + v5 = if pos % 2 = 0 then N + 3 else N - 2 := altVert_sum_five hN (by have := ap.hlen; omega)
  obtain ⟨t8, hc8', hl8, hsub8, hg8⟩ :=
    walk_S7_generic ap.t ap.hsub v0 v1 v2 v3 v4 v5 v6
      (if pos % 2 = 0 then N else N + 1)
      counts[pos] counts[pos + 1] counts[pos + 2] counts[pos + 3] counts[pos + 4] counts[pos + 5] counts[pos + 6]
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      (altVert_mem_list (by have := ap.hlen; omega))
      ap.hcur ap.hsum (by have := ap.htlen; omega) hc0 hc1 hc2 hc3 hc4 hc5 hc6
      (by rw [hv01]; split_ifs <;> omega)
      (by rw [hv01, hv12]; split_ifs <;> omega)
      (by rw [hv12, hv23]; split_ifs <;> omega)
      (by rw [hv23, hv36]; split_ifs <;> omega)
      (by rw [hv36, hv16]; split_ifs <;> omega)
      (by rw [hv16, hv14]; split_ifs <;> omega)
      (by rw [hv14, hv45]; split_ifs <;> omega)
      (by rw [hv45, hv05]; split_ifs <;> omega)
  refine ⟨finishT1ToAltAlloc ap.hlen ap.hpos t8 hc8' hsub8 ?_⟩
  intro i hi
  rw [hg8, ap.hprev i hi, hl8]
  have heq : ∀ j < 7, altVert N i = altVert N (pos + j) ↔ i = pos + j := fun j hj =>
    ⟨fun h => altVert_inj hN (by have := ap.hlen; omega) (by have := ap.hlen; omega) h, fun h => by rw [h]⟩
  have e0 : (altVert N i = v0) ↔ i = pos := by simpa [v0] using heq 0 (by omega)
  have e1 : (altVert N i = v1) ↔ i = pos + 1 := heq 1 (by omega)
  have e2 : (altVert N i = v2) ↔ i = pos + 2 := heq 2 (by omega)
  have e3 : (altVert N i = v3) ↔ i = pos + 3 := heq 3 (by omega)
  have e4 : (altVert N i = v4) ↔ i = pos + 4 := heq 4 (by omega)
  have e5 : (altVert N i = v5) ↔ i = pos + 5 := heq 5 (by omega)
  have e6 : (altVert N i = v6) ↔ i = pos + 6 := heq 6 (by omega)
  have htail := (drop_sum_zero_iff (l := counts) (k := pos + 7)).mp hrem0
  rw [show counts.length + counts.sum = N from rfl]
  simp only [e0, e1, e2, e3, e4, e5, e6]
  exact finishS7_count_eq i pos counts[pos] counts[pos + 1] counts[pos + 2] counts[pos + 3]
    counts[pos + 4] counts[pos + 5] counts[pos + 6] counts[i] hc0.1 hc1.1
    (fun h => by subst h; rfl) (fun h => by subst h; rfl) (fun h => by subst h; rfl)
    (fun h => by subst h; rfl) (fun h => by subst h; rfl) (fun h => by subst h; rfl)
    (fun h => by subst h; rfl) (fun h => htail i hi h)

def D5.addLeavesB {A B : List ℕ} (d : D5 A B) (hr1 : d.r₁ = 0) (z : ℕ) :
    D5 A (List.replicate z 0 ++ B) :=
  (d.swap.addLeavesA hr1 z).swap

lemma D5.addLeavesB_r1 {A B : List ℕ} (d : D5 A B) (hr1 : d.r₁ = 0) (z : ℕ) :
    (d.addLeavesB hr1 z).r₁ = 0 := rfl

def D5.attachBranchB {A B : List ℕ} (d : D5 A B) (hr1 : d.r₁ = 0) (b : ℕ) : D5 A (b :: B) :=
  (d.swap.attachBranchA hr1 b).swap

def diam4_6even_case1 (e6 : ℕ) (he6 : 2 ≤ e6 ∧ e6 % 2 = 0) : D4 [2, 2, 2, 2, 2, e6] :=
  let D := e6 - 2
  let N := 18 + D
  { N := N
    ch :=
      [ (1, [5, 14 + D]),
        (2, [8, 12 + D]),
        (15 + D, [3, 6]),
        (16 + D, [11 + D, 13 + D]),
        (18 + D, [4, 7]),
        (17 + D, List.range' 9 (2 + D)) ]
    hLen := by
      simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.length_range']
      have h2D : 2 + D = e6 := by omega
      rw [h2D]
    hVerts := by
      have hr : List.range (N + 1) =
          List.range' 0 9 ++ List.range' 9 (2 + D) ++ List.range' (11 + D) 8 := by
        rw [← range'_zero]
        have h1 := range'_succ_split 0 9 (2 + D)
        have h2 := range'_succ_split 0 (9 + (2 + D)) 8
        have ha : 0 + 9 = 9 := rfl
        have hb : 0 + (9 + (2 + D)) = 11 + D := by omega
        have hc : 9 + (2 + D) + 8 = N + 1 := by omega
        rw [ha] at h1; rw [hb, hc] at h2
        rw [h2, h1]
      rw [hr]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.range'_succ, List.range'_zero]
      have hnorm : ∀ k, (List.range' 9 (2 + D) ++ k).Perm (List.range' 9 (2 + D) ++ k) :=
        fun _ => Perm.refl _
      have hL : (0 :: 1 :: 5 :: (14 + D) :: 2 :: 8 :: (12 + D) :: (15 + D) :: 3 :: 6 ::
          (16 + D) :: (11 + D) :: (13 + D) :: (18 + D) :: 4 :: 7 :: (17 + D) ::
          List.range' 9 (2 + D)).Perm
          ([0, 1, 2, 3, 4, 5, 6, 7, 8, 11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] ++
            List.range' 9 (2 + D)) := by
        have hidx : ([0, 1, 5, 14, 2, 8, 12, 15, 3, 6, 16, 11, 13, 18, 4, 7, 17] : List ℕ).Perm
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] := by decide
        have hfin := hidx.map (fun x => if x < 10 then x else x + D)
        simpa [List.cons_append] using hfin.append_right (List.range' 9 (2 + D))
      have hR : ([0, 1, 2, 3, 4, 5, 6, 7, 8] ++
          [11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] ++
          List.range' 9 (2 + D)).Perm
          ([0, 1, 2, 3, 4, 5, 6, 7, 8] ++ List.range' 9 (2 + D) ++
          [11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D]) := by
        simp only [List.append_assoc]
        exact Perm.append_left _ List.perm_append_comm
      have heq1 : [0, 1, 2, 3, 4, 5, 6, 7, 8] ++
          [11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] =
          [0, 1, 2, 3, 4, 5, 6, 7, 8, 11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] := rfl
      have htail : [11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] =
          [11 + D, 11 + D + 1, 11 + D + 1 + 1, 11 + D + 1 + 1 + 1, 11 + D + 1 + 1 + 1 + 1,
           11 + D + 1 + 1 + 1 + 1 + 1, 11 + D + 1 + 1 + 1 + 1 + 1 + 1,
           11 + D + 1 + 1 + 1 + 1 + 1 + 1 + 1] := by
        simp only [List.cons.injEq, and_true, true_and]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      rw [← htail]
      simpa [List.cons_append, heq1] using hL.trans hR
    hWeights := by
      have hr : List.range' 1 N =
          List.range' 1 6 ++ List.range' 7 (2 + D) ++ List.range' (9 + D) 10 := by
        have h1 := range'_succ_split 1 6 (2 + D)
        have h2 := range'_succ_split 1 (6 + (2 + D)) 10
        have ha : 1 + 6 = 7 := rfl
        have hb : 1 + (6 + (2 + D)) = 9 + D := by omega
        have hc : 6 + (2 + D) + 10 = N := by omega
        rw [ha] at h1; rw [hb, hc] at h2
        rw [h2, h1]
      rw [hr]
      have hmap : ((List.range' 9 (2 + D)).map (distNat (17 + D))).Perm (List.range' 7 (2 + D)) := by
        have h := range'_map_distNat_high (u := 17 + D) (L := 9) (len := 2 + D) (by omega)
        have hlo : 17 + D + 1 - (9 + (2 + D)) = 7 := by omega
        rwa [hlo] at h
      have d1 : distNat 1 5 = 4 := rfl
      have d2 : distNat 1 (14 + D) = 13 + D := by simp [distNat]; omega
      have d3 : distNat 2 8 = 6 := rfl
      have d4 : distNat 2 (12 + D) = 10 + D := by simp [distNat]; omega
      have d5 : distNat (15 + D) 3 = 12 + D := by simp [distNat]; omega
      have d6 : distNat (15 + D) 6 = 9 + D := by simp [distNat]; omega
      have d7 : distNat (16 + D) (11 + D) = 5 := by simp [distNat]
      have d8 : distNat (16 + D) (13 + D) = 3 := by simp [distNat]
      have d9 : distNat (18 + D) 4 = 14 + D := by simp [distNat]; omega
      have d10 : distNat (18 + D) 7 = 11 + D := by simp [distNat]; omega
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
        List.map_nil, List.cons_append, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10]
      have hL : ([1, 4, 13 + D, 2, 6, 10 + D, 15 + D, 12 + D, 9 + D, 16 + D, 5, 3,
          18 + D, 14 + D, 11 + D, 17 + D] ++ (List.range' 9 (2 + D)).map (distNat (17 + D))).Perm
          ([1, 2, 3, 4, 5, 6, 9 + D, 10 + D, 11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] ++
            List.range' 7 (2 + D)) := by
        have hidx : ([1, 4, 13, 2, 6, 10, 15, 12, 9, 16, 5, 3, 18, 14, 11, 17] : List ℕ).Perm
            [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by decide
        have hfin : ([1, 4, 13 + D, 2, 6, 10 + D, 15 + D, 12 + D, 9 + D, 16 + D, 5, 3,
            18 + D, 14 + D, 11 + D, 17 + D] : List ℕ).Perm
            [1, 2, 3, 4, 5, 6, 9 + D, 10 + D, 11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] := by
          simpa using hidx.map (fun x => if x < 8 then x else x + D)
        exact hfin.append hmap
      have hR : ([1, 2, 3, 4, 5, 6] ++
          [9 + D, 10 + D, 11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] ++
          List.range' 7 (2 + D)).Perm
          ([1, 2, 3, 4, 5, 6] ++ List.range' 7 (2 + D) ++
          [9 + D, 10 + D, 11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D]) := by
        simp only [List.append_assoc]
        exact Perm.append_left _ List.perm_append_comm
      have hr1 : List.range' 1 6 = [1, 2, 3, 4, 5, 6] := rfl
      have hr2 : List.range' (9 + D) 10 =
          [9 + D, 10 + D, 11 + D, 12 + D, 13 + D, 14 + D, 15 + D, 16 + D, 17 + D, 18 + D] := by
        simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true, true_and]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      rw [hr1, hr2]
      simpa [List.cons_append] using hL.trans hR }

lemma walk_6even_first3 (N e1 e2 e3 e4 e5 e6 : ℕ)
    (hN : N = 6 + (e1 + e2 + e3 + e4 + e5 + e6))
    (he1 : 2 ≤ e1 ∧ e1 % 2 = 0) (he2 : 2 ≤ e2 ∧ e2 % 2 = 0)
    (he3 : 2 ≤ e3 ∧ e3 % 2 = 0) (he4 : 2 ≤ e4 ∧ e4 % 2 = 0)
    (he5 : 4 ≤ e5 ∧ e5 % 2 = 0) (he6 : 4 ≤ e6 ∧ e6 % 2 = 0) :
    let vs : List ℕ := [1, 2, N - 3, N - 2, N - 1, N]
    ∃ t3 : T2State 3 (N - 6) (N - 1),
      t3.st.cur = 2 ∧
      2 * t3.H = e3 + e4 + (e5 - 2) + e6 ∧
      t3.a + t3.d + t3.H - 1 = N + 2 ∧
      (∀ p ∈ t3.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t3.st.alloc).length =
        (if x = N - 1 then e1 else 0) + (if x = 1 then 2 else 0) + (if x = N then e2 else 0)) := by
  intro vs
  have hlen : 1 ≤ N - 6 := by omega
  let t0 : T1State 3 (N - 6) (N - 1) := T1State.init 3 (N - 6) (N - 1) hlen
  have hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs := by simp [t0, T1State.init, WalkState.init]
  have hm1 : 1 ∈ vs := by simp [vs]
  have hmNm1 : N - 1 ∈ vs := by simp [vs]
  have hmN : N ∈ vs := by simp [vs]
  obtain ⟨t1, hc1, hH1, hS1, hsub1, hg1⟩ :=
    t0.toT2_exists hsub0 (u := N - 1) (S := N - 1) rfl hmNm1 (by dsimp [t0, T1State.init]; omega)
      1 e1 (by omega) (by dsimp [t0, T1State.init]; omega) (by dsimp [t0, T1State.init]; omega)
      (by omega) (by omega)
  obtain ⟨t2, hc2, hH2, hS2, hsub2, hg2⟩ :=
    t1.step_exists hsub1 hc1 hm1 (by omega) N 2 (by omega) (by dsimp [t0, T1State.init] at hH1; omega)
      (by omega) (by omega)
  obtain ⟨t3, hc3, hH3, hS3, hsub3, hg3⟩ :=
    t2.step_exists hsub2 hc2 hmN (by omega) 2 e2 he2.2 (by dsimp [t0, T1State.init] at hH1; omega)
      (by omega) (by omega)
  refine ⟨t3, hc3, by dsimp [t0, T1State.init] at hH1; omega, by omega, hsub3, fun x => ?_⟩
  rw [hg3, hg2, hg1]
  simp [t0, T1State.init, WalkState.init, gather]

lemma walk_6even_last3 (N e1 e2 e3 e4 e5 e6 : ℕ)
    (hN : N = 6 + (e1 + e2 + e3 + e4 + e5 + e6))
    (he3 : 2 ≤ e3 ∧ e3 % 2 = 0) (he4 : 2 ≤ e4 ∧ e4 % 2 = 0)
    (he5 : 4 ≤ e5 ∧ e5 % 2 = 0) (he6 : 4 ≤ e6 ∧ e6 % 2 = 0)
    (t3 : T2State 3 (N - 6) (N - 1))
    (hc3 : t3.st.cur = 2)
    (hH3 : 2 * t3.H = e3 + e4 + (e5 - 2) + e6)
    (hS3 : t3.a + t3.d + t3.H - 1 = N + 2)
    (hsub3 : ∀ p ∈ t3.st.alloc, p.1 ∈ [1, 2, N - 3, N - 2, N - 1, N]) :
    ∃ t6 : T2State 3 (N - 6) (N - 1),
      t6.st.cur = N - 3 ∧
      2 * t6.H = e4 ∧
      (∀ p ∈ t6.st.alloc, p.1 ∈ [1, 2, N - 3, N - 2, N - 1, N]) ∧
      (∀ x, (gather x t6.st.alloc).length =
        (gather x t3.st.alloc).length +
        (if x = 2 then e6 else 0) + (if x = N - 2 then e3 else 0) + (if x = 1 then e5 - 2 else 0)) := by
  let vs : List ℕ := [1, 2, N - 3, N - 2, N - 1, N]
  have hm1 : 1 ∈ vs := by simp [vs]
  have hm2 : 2 ∈ vs := by simp [vs]
  have hmNm2 : N - 2 ∈ vs := by simp [vs]
  obtain ⟨t4, hc4, hH4, hS4, hsub4, hg4⟩ :=
    t3.step_exists hsub3 hc3 hm2 hS3 (N - 2) e6 he6.2 (by omega) (by omega) (by omega)
  obtain ⟨t5, hc5, hH5, hS5, hsub5, hg5⟩ :=
    t4.step_exists hsub4 hc4 hmNm2 (by omega) 1 e3 he3.2 (by omega) (by omega) (by omega)
  obtain ⟨t6, hc6, hH6, _, hsub6, hg6⟩ :=
    t5.step_exists hsub5 hc5 hm1 (by omega) (N - 3) (e5 - 2) (by omega) (by omega) (by omega) (by omega)
  refine ⟨t6, hc6, by omega, hsub6, fun x => ?_⟩
  rw [hg6, hg5, hg4]

lemma diam4_6even_case2 (e1 e2 e3 e4 e5 e6 : ℕ)
    (he1 : 2 ≤ e1 ∧ e1 % 2 = 0) (he2 : 2 ≤ e2 ∧ e2 % 2 = 0)
    (he3 : 2 ≤ e3 ∧ e3 % 2 = 0) (he4 : 2 ≤ e4 ∧ e4 % 2 = 0)
    (he5 : 4 ≤ e5 ∧ e5 % 2 = 0) (he6 : 4 ≤ e6 ∧ e6 % 2 = 0) :
    Nonempty (D4 [e1, e2, e3, e4, e5, e6]) := by
  let N := 6 + (e1 + e2 + e3 + e4 + e5 + e6)
  let vs : List ℕ := [1, 2, N - 3, N - 2, N - 1, N]
  obtain ⟨t3, hc3, hH3, hS3, hsub3, hg3⟩ :=
    walk_6even_first3 N e1 e2 e3 e4 e5 e6 rfl he1 he2 he3 he4 he5 he6
  obtain ⟨t6, hc6, hH6, hsub6, hg6⟩ :=
    walk_6even_last3 N e1 e2 e3 e4 e5 e6 rfl he3 he4 he5 he6 t3 hc3 hH3 hS3 hsub3
  let alloc := t6.st.finish
  have hsubF : ∀ p ∈ alloc, p.1 ∈ vs := by
    intro p hp
    simp only [alloc, WalkState.finish, List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact hsub6 p h
    · rw [hc6]; simp [vs]
  have hrem_len : t6.st.rem.length = e4 := by
    rw [t6.hrem, List.length_append, List.length_range', List.length_range']; omega
  have hcnt : ∀ x, (gather x alloc).length =
      (if x = N - 1 then e1 else 0) + (if x = 1 then 2 else 0) + (if x = N then e2 else 0) +
      (if x = 2 then e6 else 0) + (if x = N - 2 then e3 else 0) +
      (if x = 1 then e5 - 2 else 0) + (if x = N - 3 then e4 else 0) := by
    intro x
    have hfin : (gather x alloc).length =
        (gather x t6.st.alloc).length + if x = N - 3 then e4 else 0 := by
      dsimp [alloc, WalkState.finish]
      rw [gather_append, List.length_append]
      by_cases hx : x = N - 3
      · subst hx; rw [← hc6, gather_singleton_eq, hrem_len, if_pos rfl]
      · have hne : t6.st.cur ≠ x := by rw [hc6]; exact Ne.symm hx
        rw [gather_singleton_ne hne, List.length_nil, if_neg hx]
    rw [hfin, hg6, hg3]
  have hnodup : vs.Nodup := by
    simp only [vs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega⟩, by omega⟩
  have hD4_perm : D4 [e5, e6, e4, e3, e1, e2] :=
    { N := N
      ch := vs.map (fun v => (v, gather v alloc))
      hLen := by
        apply Perm.of_eq
        simp only [vs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        have n12 : (1 : ℕ) ≠ 2 := by omega
        have n13 : 1 ≠ N - 3 := by omega
        have n14 : 1 ≠ N - 2 := by omega
        have n15 : 1 ≠ N - 1 := by omega
        have n16 : 1 ≠ N := by omega
        have n23 : 2 ≠ N - 3 := by omega
        have n24 : 2 ≠ N - 2 := by omega
        have n25 : 2 ≠ N - 1 := by omega
        have n26 : 2 ≠ N := by omega
        have n34 : N - 3 ≠ N - 2 := by omega
        have n35 : N - 3 ≠ N - 1 := by omega
        have n36 : N - 3 ≠ N := by omega
        have n45 : N - 2 ≠ N - 1 := by omega
        have n46 : N - 2 ≠ N := by omega
        have n56 : N - 1 ≠ N := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcnt 1]; simp only [n12, n13, n14, n15, n16, if_false, if_true]; omega
        · rw [hcnt 2]; simp only [n12.symm, n23, n24, n25, n26, if_false, if_true]; omega
        · rw [hcnt (N - 3)]; simp only [n13.symm, n23.symm, n34, n35, n36, if_false, if_true]; omega
        · rw [hcnt (N - 2)]; simp only [n14.symm, n24.symm, n34.symm, n45, n46, if_false, if_true]; omega
        · rw [hcnt (N - 1)]; simp only [n15.symm, n25.symm, n35.symm, n45.symm, n56, if_false, if_true]; omega
        · rw [hcnt N]; simp only [n16.symm, n26.symm, n36.symm, n46.symm, n56.symm, if_false, if_true]; omega
      hVerts := by
        have hfm : (vs.map (fun v => (v, gather v alloc))).flatMap (fun p => p.1 :: p.2) =
            vs.flatMap (fun v => v :: gather v alloc) := List.flatMap_map ..
        rw [hfm]
        refine Perm.trans (Perm.cons 0 (flatMap_cons_perm vs id (fun v => gather v alloc))) ?_
        simp only [List.map_id]
        have hg := flatMap_gather_verts vs hnodup alloc hsubF
        have hv : (alloc.flatMap Prod.snd).Perm (List.range' 3 (N - 6)) := t6.st.finish_verts
        refine Perm.trans (Perm.cons 0 (Perm.append_left vs (hg.trans hv))) ?_
        have hr : List.range (N + 1) =
            [0, 1, 2] ++ List.range' 3 (N - 6) ++ [N - 3, N - 2, N - 1, N] := by
          rw [← range'_zero]
          have h1 := range'_succ_split 0 3 (N - 6)
          have h2 := range'_succ_split 0 (3 + (N - 6)) 4
          have h3 : 3 + (N - 6) = N - 3 := by omega
          have h4 : N - 3 + 4 = N + 1 := by omega
          rw [Nat.zero_add] at h1 h2
          rw [h3, h4] at h2
          rw [h2, ← h3, h1]
          have r0 : List.range' 0 3 = [0, 1, 2] := rfl
          have r1 : List.range' (N - 3) 4 = [N - 3, N - 2, N - 1, N] := by
            simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true, true_and]
            exact ⟨by omega, by omega, by omega⟩
          rw [r0, h3, r1]
        rw [hr]
        simp only [vs, List.cons_append, List.nil_append]
        apply Perm.cons; apply Perm.cons; apply Perm.cons
        simpa [List.cons_append] using
          (List.perm_append_comm : ([N - 3, N - 2, N - 1, N] ++ List.range' 3 (N - 6)).Perm _)
      hWeights := by
        have hfm : (vs.map (fun v => (v, gather v alloc))).flatMap
            (fun p => p.1 :: p.2.map (distNat p.1)) =
            vs.flatMap (fun v => v :: (gather v alloc).map (distNat v)) := List.flatMap_map ..
        rw [hfm]
        refine Perm.trans (flatMap_cons_perm vs id (fun v => (gather v alloc).map (distNat v))) ?_
        simp only [List.map_id]
        have hg := flatMap_gather_weights vs hnodup alloc hsubF
        have hw0 : (alloc.flatMap (fun p => p.2.map (distNat p.1))).Perm
            ((List.range' 3 (N - 6)).map (distNat (N - 1))) := t6.st.finish_weights
        have hmap : ((List.range' 3 (N - 6)).map (distNat (N - 1))).Perm (List.range' 3 (N - 6)) := by
          have h := range'_map_distNat_high (u := N - 1) (L := 3) (len := N - 6) (by omega)
          have hlo : N - 1 + 1 - (3 + (N - 6)) = 3 := by omega
          rwa [hlo] at h
        refine Perm.trans (Perm.append_left vs ((hg.trans hw0).trans hmap)) ?_
        have hr : List.range' 1 N =
            [1, 2] ++ List.range' 3 (N - 6) ++ [N - 3, N - 2, N - 1, N] := by
          have h1 := range'_succ_split 1 2 (N - 6)
          have h2 := range'_succ_split 1 (2 + (N - 6)) 4
          have h3 : 1 + (2 + (N - 6)) = N - 3 := by omega
          have h4 : 2 + (N - 6) + 4 = N := by omega
          rw [h3, h4] at h2
          rw [h2, h1]
          have r0 : List.range' 1 2 = [1, 2] := rfl
          have r1 : List.range' (N - 3) 4 = [N - 3, N - 2, N - 1, N] := by
            simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true, true_and]
            exact ⟨by omega, by omega, by omega⟩
          rw [r0, r1]
        rw [hr]
        simp only [vs, List.cons_append, List.nil_append]
        apply Perm.cons; apply Perm.cons
        simpa [List.cons_append] using
          (List.perm_append_comm : ([N - 3, N - 2, N - 1, N] ++ List.range' 3 (N - 6)).Perm _) }
  have hp : ([e5, e6, e4, e3, e1, e2] : List ℕ).Perm [e1, e2, e3, e4, e5, e6] := by
    have hidx : ([4, 5, 3, 2, 0, 1] : List ℕ).Perm [0, 1, 2, 3, 4, 5] := by decide
    simpa using hidx.map (fun i => [e1, e2, e3, e4, e5, e6][i]!)
  exact ⟨hD4_perm.perm hp⟩

lemma six_pos_even_split {L : List ℕ} (hlen : L.length = 6)
    (he : ∀ x ∈ L, 2 ≤ x ∧ x % 2 = 0) :
    (∃ e', 2 ≤ e' ∧ e' % 2 = 0 ∧ L.Perm [2, 2, 2, 2, 2, e']) ∨
    (∃ a b c d e5 e6,
      (2 ≤ a ∧ a % 2 = 0) ∧ (2 ≤ b ∧ b % 2 = 0) ∧ (2 ≤ c ∧ c % 2 = 0) ∧
      (2 ≤ d ∧ d % 2 = 0) ∧ (4 ≤ e5 ∧ e5 % 2 = 0) ∧ (4 ≤ e6 ∧ e6 % 2 = 0) ∧
      L.Perm [a, b, c, d, e5, e6]) := by
  let big := L.filter (fun x => decide (4 ≤ x))
  let small := L.filter (fun x => !decide (4 ≤ x))
  have hperm : (small ++ big).Perm L := perm_filter_not_append_filter (fun x => decide (4 ≤ x)) L
  have hlen_sum : small.length + big.length = 6 := by
    have := hperm.length_eq; rw [List.length_append] at this; omega
  have hsmall_eq : ∀ x ∈ small, x = 2 := by
    intro x hx
    simp only [small, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    have := he x hx.1; omega
  have hsmall_rep : small = List.replicate small.length 2 := by
    apply List.eq_replicate_iff.mpr; exact ⟨rfl, hsmall_eq⟩
  have hbig_ge : ∀ x ∈ big, 4 ≤ x ∧ x % 2 = 0 := by
    intro x hx
    simp only [big, List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2, (he x hx.1).2⟩
  by_cases hb : big.length ≤ 1
  · left
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb0 | hb1
    · have hs6 : small.length = 6 := by omega
      have hbig_nil : big = [] := List.eq_nil_of_length_eq_zero hb0
      refine ⟨2, by omega, by omega, hperm.symm.trans ?_⟩
      rw [hsmall_rep, hs6, hbig_nil]; simp
    · have hs5 : small.length = 5 := by omega
      rcases List.length_eq_one_iff.mp hb1 with ⟨e', heq⟩
      have he' := hbig_ge e' (by rw [heq]; simp)
      refine ⟨e', by omega, he'.2, hperm.symm.trans ?_⟩
      rw [hsmall_rep, hs5, heq]; simp
  · right
    have hb2 : 2 ≤ big.length := by omega
    let rev := small ++ big
    have hrev_len : rev.length = 6 := by simp [rev, hlen_sum]
    have hrev_perm : L.Perm rev := hperm.symm
    have hex6 : ∃ a b c d e5 e6, rev = [a, b, c, d, e5, e6] := by
      rcases rev with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e5, _ | ⟨e6, _ | _⟩⟩⟩⟩⟩⟩
      all_goals first | exact ⟨a, b, c, d, e5, e6, rfl⟩ | (simp at hrev_len)
    rcases hex6 with ⟨a, b, c, d, e5, e6, hrev_eq⟩
    have hmem : ∀ x ∈ ([a, b, c, d, e5, e6] : List ℕ), x ∈ L := fun x hx =>
      hrev_perm.symm.subset (by rw [hrev_eq]; exact hx)
    have h4_e5 : 4 ≤ e5 := by
      have hi : rev[4]'(by omega) = e5 := by simp [hrev_eq]
      have hget : rev[4]'(by omega) ∈ big := by
        have hlt : small.length ≤ 4 := by omega
        dsimp [rev]
        rw [List.getElem_append_right hlt]
        exact List.getElem_mem _
      rw [hi] at hget; exact (hbig_ge e5 hget).1
    have h4_e6 : 4 ≤ e6 := by
      have hi : rev[5]'(by omega) = e6 := by simp [hrev_eq]
      have hget : rev[5]'(by omega) ∈ big := by
        have hlt : small.length ≤ 5 := by omega
        dsimp [rev]
        rw [List.getElem_append_right hlt]
        exact List.getElem_mem _
      rw [hi] at hget; exact (hbig_ge e6 hget).1
    refine ⟨a, b, c, d, e5, e6,
      he a (hmem a (by simp)), he b (hmem b (by simp)),
      he c (hmem c (by simp)), he d (hmem d (by simp)),
      ⟨h4_e5, (he e5 (hmem e5 (by simp))).2⟩,
      ⟨h4_e6, (he e6 (hmem e6 (by simp))).2⟩,
      hrev_eq ▸ hrev_perm⟩

lemma diam4_6even {L : List ℕ} (hlen : L.length = 6)
    (he : ∀ x ∈ L, 2 ≤ x ∧ x % 2 = 0) : Nonempty (D4 L) := by
  rcases six_pos_even_split hlen he with ⟨e', he2, hev, hperm⟩ |
    ⟨a, b, c, d, e5, e6, ha, hb, hc, hd, he5, he6, hperm⟩
  · exact ⟨(diam4_6even_case1 e' ⟨he2, hev⟩).perm hperm.symm⟩
  · obtain ⟨d4⟩ := diam4_6even_case2 a b c d e5 e6 ha hb hc hd he5 he6
    exact ⟨d4.perm hperm.symm⟩

lemma perm_interleave_evens_odds (n : ℕ) :
    ((List.range n).flatMap (fun i => [2 * i + 3, 2 * i + 4])).Perm (List.range' 3 (2 * n)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hsplit := range'_succ_split 3 (2 * k) 2
    have ha : 3 + 2 * k = 2 * k + 3 := by omega
    have hb : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [ha, hb] at hsplit
    rw [hsplit]
    have hr2 : List.range' (2 * k + 3) 2 = [2 * k + 3, 2 * k + 4] := by
      simp [List.range'_succ]
    rw [hr2]
    exact ih.append_right _

lemma perm_interleave_odd_even_weights (n : ℕ) :
    ((List.range n).flatMap (fun i => [2 * i + 2, 2 * i + 1])).Perm (List.range' 1 (2 * n)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hsplit := range'_succ_split 1 (2 * k) 2
    have ha : 1 + 2 * k = 2 * k + 1 := by omega
    have hb : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [ha, hb] at hsplit
    rw [hsplit]
    have hr2 : List.range' (2 * k + 1) 2 = [2 * k + 1, 2 * k + 2] := by
      simp [List.range'_succ]
    rw [hr2]
    exact ih.append (Perm.swap _ _ _)

lemma microgap2_leaf_verts_perm (k : ℕ) :
    ((List.range (2 * k + 1)).map (fun i => 4 * k + 4 - 2 * i)).Perm
      ((List.range (2 * k + 1)).map (fun i => 2 * i + 4)) := by
  have hrev := List.reverse_perm ((List.range (2 * k + 1)).map (fun i => 2 * i + 4))
  refine Perm.trans ?_ hrev
  apply Perm.of_eq
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_map, List.length_range] at h1 h2 ⊢
    omega

lemma microgap2_leaf_weights_perm (k : ℕ) :
    ((List.range (2 * k + 1)).map (fun i => distNat (2 * i + 3) (4 * k + 4 - 2 * i))).Perm
      ((List.range (2 * k + 1)).map (fun i => 2 * i + 1)) := by
  induction k with
  | zero => simp [distNat]
  | succ m ih =>
    have hr : List.range (2 * (m + 1) + 1) =
        0 :: ((List.range (2 * m + 1)).map (· + 1) ++ [2 * m + 2]) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, List.range_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, List.range_succ_eq_map]
      simp
    have hrR : List.range (2 * (m + 1) + 1) = List.range (2 * m + 1) ++ [2 * m + 1, 2 * m + 2] := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    conv_lhs => rw [hr]
    conv_rhs => rw [hrR]
    rw [List.map_cons, List.map_append, List.map_map, List.map_singleton,
      List.map_append, List.map_cons, List.map_singleton]
    have hmid : (List.range (2 * m + 1)).map ((fun i => distNat (2 * i + 3) (4 * (m + 1) + 4 - 2 * i)) ∘ (· + 1)) =
        (List.range (2 * m + 1)).map (fun i => distNat (2 * i + 3) (4 * m + 4 - 2 * i)) := by
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp only [Function.comp_def, distNat]
      omega
    rw [hmid]
    have h0 : distNat (2 * 0 + 3) (4 * (m + 1) + 4 - 2 * 0) = 4 * m + 5 := by
      simp [distNat]; omega
    have hlast : distNat (2 * (2 * m + 2) + 3) (4 * (m + 1) + 4 - 2 * (2 * m + 2)) = 4 * m + 3 := by
      simp [distNat]; omega
    rw [h0, hlast]
    have h1 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
    have h2 : 2 * (2 * m + 2) + 1 = 4 * m + 5 := by omega
    rw [h1, h2]
    have hswap : ((4 * m + 5) :: ((List.range (2 * m + 1)).map
        (fun i => distNat (2 * i + 3) (4 * m + 4 - 2 * i)) ++ [4 * m + 3])).Perm
        ((List.range (2 * m + 1)).map (fun i => distNat (2 * i + 3) (4 * m + 4 - 2 * i)) ++
          [4 * m + 3, 4 * m + 5]) := by
      refine Perm.trans (List.perm_append_singleton _ _).symm ?_
      simp only [List.append_assoc, List.singleton_append]
      exact Perm.append_left _ (Perm.refl _)
    exact hswap.trans (ih.append_right _)

def diam5_microgap2 (k a b : ℕ) :
    D5 (List.replicate (2 * k + 1) 1) [2 * a, 2 * b] :=
  let mT := 4 * k + 2
  let M := mT + 2 * a + 2 * b + 3
  { M := M
    r₀ := 1
    r₁ := mT + 2 * b + 3
    chA := (List.range (2 * k + 1)).map (fun i => (2 * i + 3, [4 * k + 4 - 2 * i]))
    chB := [(0, List.range' (mT + 2 * b + 4) (2 * a)), (2, List.range' (mT + 3) (2 * b))]
    hLenA := by
      rw [List.map_map]
      have : (List.range (2 * k + 1)).map (fun _ => 1) = List.replicate (2 * k + 1) 1 := by
        apply List.ext_getElem <;> simp
      exact Perm.of_eq (by simp [Function.comp_def, this])
    hLenB := by simp
    hVerts := by
      have hfm_sing : ∀ (f : ℕ → ℕ) (l : List ℕ), l.flatMap (fun x => [f x]) = l.map f := by
        intro f l; induction l with | nil => rfl | cons x t ih => simp [ih]
      have hfmA : (((List.range (2 * k + 1)).map (fun i => (2 * i + 3, [4 * k + 4 - 2 * i]))).flatMap
          (fun p => p.1 :: p.2)).Perm (List.range' 3 mT) := by
        rw [List.flatMap_map]
        have h1 : ((List.range (2 * k + 1)).flatMap (fun i => [2 * i + 3, 4 * k + 4 - 2 * i])).Perm
            ((List.range (2 * k + 1)).map (fun i => 2 * i + 3) ++
              (List.range (2 * k + 1)).map (fun i => 4 * k + 4 - 2 * i)) := by
          have := flatMap_cons_perm (List.range (2 * k + 1)) (fun i => 2 * i + 3)
            (fun i => [4 * k + 4 - 2 * i])
          rwa [hfm_sing] at this
        have h2 : ((List.range (2 * k + 1)).map (fun i => 2 * i + 3) ++
              (List.range (2 * k + 1)).map (fun i => 2 * i + 4)).Perm
            ((List.range (2 * k + 1)).flatMap (fun i => [2 * i + 3, 2 * i + 4])) := by
          have := flatMap_cons_perm (List.range (2 * k + 1)) (fun i => 2 * i + 3)
            (fun i => [2 * i + 4])
          rw [hfm_sing] at this; exact this.symm
        have h3 := perm_interleave_evens_odds (2 * k + 1)
        rw [show 2 * (2 * k + 1) = mT by omega] at h3
        exact (h1.trans ((Perm.refl _).append (microgap2_leaf_verts_perm k))).trans (h2.trans h3)
      have hchB : ([(0, List.range' (mT + 2 * b + 4) (2 * a)),
          (2, List.range' (mT + 3) (2 * b))]).flatMap (fun p => p.1 :: p.2) =
          0 :: (List.range' (mT + 2 * b + 4) (2 * a) ++ 2 :: List.range' (mT + 3) (2 * b)) := by
        simp
      rw [hchB]
      have hr : List.range (M + 1) =
          [0, 1, 2] ++ List.range' 3 mT ++ List.range' (mT + 3) (2 * b) ++
          [mT + 2 * b + 3] ++ List.range' (mT + 2 * b + 4) (2 * a) := by
        rw [← range'_zero]
        have s1 := range'_succ_split 0 3 mT
        have s2 := range'_succ_split 0 (3 + mT) (2 * b)
        have s3 := range'_succ_split 0 (3 + mT + 2 * b) 1
        have s4 := range'_succ_split 0 (3 + mT + 2 * b + 1) (2 * a)
        simp only [Nat.zero_add] at s1 s2 s3 s4
        rw [show M + 1 = 3 + mT + 2 * b + 1 + 2 * a by omega, s4, s3, s2, s1]
        have r0 : List.range' 0 3 = [0, 1, 2] := rfl
        have r1 : List.range' (3 + mT + 2 * b) 1 = [mT + 2 * b + 3] := by
          simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]; omega
        rw [r0, r1, show 3 + mT = mT + 3 by omega, show mT + 3 + 2 * b + 1 = mT + 2 * b + 4 by omega]
      rw [hr]
      have hstep1 : (1 :: (mT + 2 * b + 3) ::
          (((List.range (2 * k + 1)).map (fun i => (2 * i + 3, [4 * k + 4 - 2 * i]))).flatMap
            (fun p => p.1 :: p.2) ++
          0 :: (List.range' (mT + 2 * b + 4) (2 * a) ++ 2 :: List.range' (mT + 3) (2 * b)))).Perm
          (1 :: (mT + 2 * b + 3) ::
          (List.range' 3 mT ++
          0 :: (List.range' (mT + 2 * b + 4) (2 * a) ++ 2 :: List.range' (mT + 3) (2 * b)))) :=
        Perm.cons _ (Perm.cons _ (hfmA.append_right _))
      refine hstep1.trans ?_
      have hA : (1 :: (mT + 2 * b + 3) :: (List.range' 3 mT ++
          0 :: (List.range' (mT + 2 * b + 4) (2 * a) ++ 2 :: List.range' (mT + 3) (2 * b)))).Perm
          (([1, mT + 2 * b + 3] ++ [0, 2]) ++
            (List.range' 3 mT ++ (List.range' (mT + 2 * b + 4) (2 * a) ++ List.range' (mT + 3) (2 * b)))) := by
        have p1 : (List.range' 3 mT ++ 0 :: (List.range' (mT + 2 * b + 4) (2 * a) ++
            2 :: List.range' (mT + 3) (2 * b))).Perm
            (0 :: 2 :: (List.range' 3 mT ++ (List.range' (mT + 2 * b + 4) (2 * a) ++
              List.range' (mT + 3) (2 * b)))) := by
          refine Perm.trans List.perm_middle ?_
          apply Perm.cons
          rw [← List.append_assoc]
          exact List.perm_middle.trans (Perm.cons _ (by rw [List.append_assoc]))
        simpa [List.cons_append] using Perm.cons 1 (Perm.cons (mT + 2 * b + 3) p1)
      refine hA.trans ?_
      have hB : (([1, mT + 2 * b + 3] ++ [0, 2]) ++
          (List.range' 3 mT ++ (List.range' (mT + 2 * b + 4) (2 * a) ++ List.range' (mT + 3) (2 * b)))).Perm
          (([0, 1, 2] ++ [mT + 2 * b + 3]) ++
            (List.range' 3 mT ++ (List.range' (mT + 3) (2 * b) ++ List.range' (mT + 2 * b + 4) (2 * a)))) := by
        have hidx : ([1, 3, 0, 2] : List ℕ).Perm [0, 1, 2, 3] := by decide
        have hf : ([1, mT + 2 * b + 3, 0, 2] : List ℕ).Perm [0, 1, 2, mT + 2 * b + 3] := by
          simpa using hidx.map (fun i => [0, 1, 2, mT + 2 * b + 3][i]!)
        exact hf.append (Perm.append_left _ List.perm_append_comm)
      refine hB.trans ?_
      simp only [List.append_assoc]
      apply Perm.append_left
      refine Perm.trans List.perm_append_comm ?_
      simp only [List.append_assoc]
      apply Perm.append_left; apply Perm.append_left
      exact List.perm_append_comm
    hWeights := by
      have hfm_sing : ∀ (f : ℕ → ℕ) (l : List ℕ), l.flatMap (fun x => [f x]) = l.map f := by
        intro f l; induction l with | nil => rfl | cons x t ih => simp [ih]
      have hfmA : (((List.range (2 * k + 1)).map (fun i => (2 * i + 3, [4 * k + 4 - 2 * i]))).flatMap
          (fun p => distNat 1 p.1 :: p.2.map (distNat p.1))).Perm (List.range' 1 mT) := by
        rw [List.flatMap_map]
        have heq : (List.range (2 * k + 1)).flatMap
            (fun i => [distNat 1 (2 * i + 3), distNat (2 * i + 3) (4 * k + 4 - 2 * i)]) =
            (List.range (2 * k + 1)).flatMap
            (fun i => [2 * i + 2, distNat (2 * i + 3) (4 * k + 4 - 2 * i)]) := by
          apply List.flatMap_congr; intro i _
          have : distNat 1 (2 * i + 3) = 2 * i + 2 := by simp [distNat]; omega
          simp [this]
        have h1 : ((List.range (2 * k + 1)).flatMap
            (fun i => [2 * i + 2, distNat (2 * i + 3) (4 * k + 4 - 2 * i)])).Perm
            ((List.range (2 * k + 1)).map (fun i => 2 * i + 2) ++
              (List.range (2 * k + 1)).map (fun i => distNat (2 * i + 3) (4 * k + 4 - 2 * i))) := by
          have := flatMap_cons_perm (List.range (2 * k + 1)) (fun i => 2 * i + 2)
            (fun i => [distNat (2 * i + 3) (4 * k + 4 - 2 * i)])
          rwa [hfm_sing] at this
        have h2 : ((List.range (2 * k + 1)).map (fun i => 2 * i + 2) ++
              (List.range (2 * k + 1)).map (fun i => 2 * i + 1)).Perm
            ((List.range (2 * k + 1)).flatMap (fun i => [2 * i + 2, 2 * i + 1])) := by
          have := flatMap_cons_perm (List.range (2 * k + 1)) (fun i => 2 * i + 2)
            (fun i => [2 * i + 1])
          rw [hfm_sing] at this; exact this.symm
        have h3 := perm_interleave_odd_even_weights (2 * k + 1)
        rw [show 2 * (2 * k + 1) = mT by omega] at h3
        simpa [Function.comp_def, heq] using
          (h1.trans ((Perm.refl _).append (microgap2_leaf_weights_perm k))).trans (h2.trans h3)
      have dr : distNat 1 (mT + 2 * b + 3) = mT + 2 * b + 2 := by simp [distNat]; omega
      have d0 : distNat (mT + 2 * b + 3) 0 = mT + 2 * b + 3 := distNat_zero_right _
      have d2 : distNat (mT + 2 * b + 3) 2 = mT + 2 * b + 1 := by simp [distNat]; omega
      have hL1 : (List.range' (mT + 2 * b + 4) (2 * a)).map (distNat 0) =
          List.range' (mT + 2 * b + 4) (2 * a) := by
        apply List.map_id'' (fun x => distNat_zero_left x)
      have hL2 : (List.range' (mT + 3) (2 * b)).map (distNat 2) =
          List.range' (mT + 1) (2 * b) := by
        have h := range'_map_distNat_low (u := 2) (L := mT + 3) (len := 2 * b) (by omega)
        have hsub : mT + 3 - 2 = mT + 1 := by omega
        rwa [hsub] at h
      have hchB : ([(0, List.range' (mT + 2 * b + 4) (2 * a)),
          (2, List.range' (mT + 3) (2 * b))]).flatMap
          (fun p => distNat (mT + 2 * b + 3) p.1 :: p.2.map (distNat p.1)) =
          (mT + 2 * b + 3) :: (List.range' (mT + 2 * b + 4) (2 * a) ++
            (mT + 2 * b + 1) :: List.range' (mT + 1) (2 * b)) := by
        simp [d0, d2, hL1, hL2]
      rw [dr, hchB]
      have hr : List.range' 1 M =
          List.range' 1 mT ++ List.range' (mT + 1) (2 * b) ++
          [mT + 2 * b + 1, mT + 2 * b + 2, mT + 2 * b + 3] ++
          List.range' (mT + 2 * b + 4) (2 * a) := by
        have s1 := range'_succ_split 1 mT (2 * b)
        have s2 := range'_succ_split 1 (mT + 2 * b) 3
        have s3 := range'_succ_split 1 (mT + 2 * b + 3) (2 * a)
        rw [show M = mT + 2 * b + 3 + 2 * a by omega, s3, s2, s1]
        have r3 : List.range' (1 + (mT + 2 * b)) 3 =
            [mT + 2 * b + 1, mT + 2 * b + 2, mT + 2 * b + 3] := by
          simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]
          exact ⟨by omega, by omega, by omega⟩
        rw [r3, show 1 + mT = mT + 1 by omega, show 1 + (mT + 2 * b + 3) = mT + 2 * b + 4 by omega]
      rw [hr]
      refine Perm.trans (Perm.cons _ (hfmA.append_right _)) ?_
      have hmid1 : (List.range' 1 mT ++ (mT + 2 * b + 3) ::
          (List.range' (mT + 2 * b + 4) (2 * a) ++ (mT + 2 * b + 1) :: List.range' (mT + 1) (2 * b))).Perm
          ((mT + 2 * b + 3) :: (mT + 2 * b + 1) ::
            (List.range' 1 mT ++ (List.range' (mT + 2 * b + 4) (2 * a) ++ List.range' (mT + 1) (2 * b)))) := by
        refine Perm.trans List.perm_middle ?_
        apply Perm.cons
        rw [← List.append_assoc]
        exact List.perm_middle.trans (Perm.cons _ (by rw [List.append_assoc]))
      refine Perm.trans (Perm.cons _ hmid1) ?_
      have hswap3 : ((mT + 2 * b + 2) :: (mT + 2 * b + 3) :: (mT + 2 * b + 1) ::
          (List.range' 1 mT ++ (List.range' (mT + 2 * b + 4) (2 * a) ++ List.range' (mT + 1) (2 * b)))).Perm
          ([mT + 2 * b + 1, mT + 2 * b + 2, mT + 2 * b + 3] ++
            (List.range' 1 mT ++ (List.range' (mT + 1) (2 * b) ++ List.range' (mT + 2 * b + 4) (2 * a)))) := by
        have hidx : ([1, 2, 0] : List ℕ).Perm [0, 1, 2] := by decide
        have hf : ([mT + 2 * b + 2, mT + 2 * b + 3, mT + 2 * b + 1] : List ℕ).Perm
            [mT + 2 * b + 1, mT + 2 * b + 2, mT + 2 * b + 3] := by
          simpa using hidx.map (fun i => [mT + 2 * b + 1, mT + 2 * b + 2, mT + 2 * b + 3][i]!)
        simpa [List.cons_append] using hf.append (Perm.append_left _ List.perm_append_comm)
      refine hswap3.trans ?_
      rw [← List.append_assoc]
      have hcomm : ([mT + 2 * b + 1, mT + 2 * b + 2, mT + 2 * b + 3] ++
          (List.range' 1 mT ++ List.range' (mT + 1) (2 * b))).Perm
          ((List.range' 1 mT ++ List.range' (mT + 1) (2 * b)) ++
            [mT + 2 * b + 1, mT + 2 * b + 2, mT + 2 * b + 3]) := List.perm_append_comm
      simpa [List.append_assoc] using hcomm.append_right (List.range' (mT + 2 * b + 4) (2 * a)) }

def altR0Vert (M₀ i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 + 1 else M₀ - 1 - (i + 1) / 2

def altR0List (M₀ k : ℕ) : List ℕ :=
  (List.range (2 * k + 1)).map (altR0Vert M₀)

lemma altR0Vert_inj {M₀ k i j : ℕ} (hM : 2 * k + 3 ≤ M₀)
    (hi : i < 2 * k + 1) (hj : j < 2 * k + 1)
    (heq : altR0Vert M₀ i = altR0Vert M₀ j) : i = j := by
  unfold altR0Vert at heq; split_ifs at heq <;> omega

lemma altR0Vert_ne_M0 {M₀ k i : ℕ} (hM : 2 * k + 3 ≤ M₀) (hi : i < 2 * k + 1) :
    altR0Vert M₀ i ≠ M₀ := by
  unfold altR0Vert; split_ifs <;> omega

lemma altR0List_nodup {M₀ k : ℕ} (hM : 2 * k + 3 ≤ M₀) :
    (M₀ :: altR0List M₀ k).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hm
    simp only [altR0List, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨i, hi, heq⟩
    exact altR0Vert_ne_M0 hM hi heq
  · rw [altR0List, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    simp only [List.mem_range] at hi hj
    exact altR0Vert_inj hM hi hj heq

lemma altR0List_perm_ranges {M₀ k : ℕ} (hM : 2 * k + 3 ≤ M₀) :
    (altR0List M₀ k).Perm (List.range' 1 (k + 1) ++ List.range' (M₀ - 1 - k) k) := by
  induction k with
  | zero => simp [altR0List, altR0Vert]
  | succ m ih =>
    have hM' : 2 * m + 3 ≤ M₀ := by omega
    have hr : List.range (2 * (m + 1) + 1) = List.range (2 * m + 1) ++ [2 * m + 1, 2 * m + 2] := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    have h1 : altR0Vert M₀ (2 * m + 1) = M₀ - 1 - (m + 1) := by
      unfold altR0Vert; have : (2 * m + 1) % 2 ≠ 0 := by omega
      rw [if_neg this]; omega
    have h2 : altR0Vert M₀ (2 * m + 2) = m + 2 := by
      unfold altR0Vert; have : (2 * m + 2) % 2 = 0 := by omega
      rw [if_pos this]; omega
    rw [altR0List, hr, List.map_append, List.map_cons, List.map_singleton, h1, h2]
    refine Perm.trans ((ih hM').append_right _) ?_
    have hr1 : List.range' 1 (m + 1 + 1) = List.range' 1 (m + 1) ++ [m + 2] := by
      have s := range'_succ_split 1 (m + 1) 1
      have ha : 1 + (m + 1) = m + 2 := by omega
      rw [ha] at s; simpa using s
    have hr2 : List.range' (M₀ - 1 - (m + 1)) (m + 1) =
        (M₀ - 1 - (m + 1)) :: List.range' (M₀ - 1 - m) m := by
      rw [List.range'_succ]
      have ha : M₀ - 1 - (m + 1) + 1 = M₀ - 1 - m := by omega
      rw [ha]
    rw [hr1, hr2]
    simp only [List.append_assoc]
    apply Perm.append_left
    have hsw : ([M₀ - 1 - (m + 1), m + 2] : List ℕ).Perm [m + 2, M₀ - 1 - (m + 1)] :=
      Perm.swap _ _ _
    refine Perm.trans (Perm.append_left _ hsw) ?_
    refine Perm.trans List.perm_append_comm ?_
    simp

lemma altR0List_weights_perm {M₀ k : ℕ} (hM : 2 * k + 3 ≤ M₀) :
    ((altR0List M₀ k).map (distNat (M₀ - 1))).Perm
      (List.range' 1 k ++ List.range' (M₀ - 2 - k) (k + 1)) := by
  have hp := (altR0List_perm_ranges hM).map (distNat (M₀ - 1))
  rw [List.map_append] at hp
  have hm1 : ((List.range' 1 (k + 1)).map (distNat (M₀ - 1))).Perm
      (List.range' (M₀ - 2 - k) (k + 1)) := by
    have h := range'_map_distNat_high (u := M₀ - 1) (L := 1) (len := k + 1) (by omega)
    have hlo : M₀ - 1 + 1 - (1 + (k + 1)) = M₀ - 2 - k := by omega
    rwa [hlo] at h
  have hm2 : ((List.range' (M₀ - 1 - k) k).map (distNat (M₀ - 1))).Perm
      (List.range' 1 k) := by
    have h := range'_map_distNat_high (u := M₀ - 1) (L := M₀ - 1 - k) (len := k) (by omega)
    have hlo : M₀ - 1 + 1 - (M₀ - 1 - k + k) = 1 := by omega
    rwa [hlo] at h
  exact hp.trans ((hm1.append hm2).trans List.perm_append_comm)

def finishToD5R1Zero {A : List ℕ} {k cB : ℕ}
    (hlenA : A.length = 2 * k + 1)
    (st : WalkState (k + 2) (A.sum + cB) 1)
    (hsub : ∀ p ∈ st.finish, p.1 ∈ (2 * k + 3 + A.sum + cB) :: altR0List (2 * k + 3 + A.sum + cB) k)
    (hB : (gather (2 * k + 3 + A.sum + cB) st.finish).length = cB)
    (hA : ∀ (i : ℕ) (hi : i < A.length),
      (gather (altR0Vert (2 * k + 3 + A.sum + cB) i) st.finish).length = A[i]) :
    { d : D5 A [cB] // d.r₁ = 0 } :=
  let M₀ := 2 * k + 3 + A.sum + cB
  let vs := M₀ :: altR0List M₀ k
  let alloc := st.finish
  have hM : 2 * k + 3 ≤ M₀ := by omega
  ⟨{ M := M₀
     r₀ := M₀ - 1
     r₁ := 0
     chA := (altR0List M₀ k).map (fun v => (v, gather v alloc))
     chB := [(M₀, gather M₀ alloc)]
     hLenA := by
       have heq : ((altR0List M₀ k).map (fun v => (v, gather v alloc))).map (fun p => p.2.length) = A := by
         apply List.ext_getElem
         · simp [altR0List, hlenA]
         · intro i h1 h2
           simp only [List.getElem_map, altR0List, List.getElem_range]
           exact hA i h2
       rw [heq]
     hLenB := by exact Perm.of_eq (by simp [M₀, alloc, hB])
     hVerts := by
       have hfmA : ((altR0List M₀ k).map (fun v => (v, gather v alloc))).flatMap (fun p => p.1 :: p.2) =
           (altR0List M₀ k).flatMap (fun v => v :: gather v alloc) := List.flatMap_map ..
       have hfmAll : ((M₀ - 1) :: 0 ::
           (((altR0List M₀ k).map (fun v => (v, gather v alloc))).flatMap (fun p => p.1 :: p.2) ++
             [(M₀, gather M₀ alloc)].flatMap (fun p => p.1 :: p.2))).Perm
           (0 :: (M₀ - 1) :: (vs.flatMap (fun v => v :: gather v alloc))) := by
         rw [hfmA]
         simp only [vs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
         refine Perm.trans (Perm.swap _ _ _) ?_
         apply Perm.cons; apply Perm.cons
         exact List.perm_append_comm
       refine hfmAll.trans ?_
       refine Perm.trans (Perm.cons 0 (Perm.cons (M₀ - 1)
         (flatMap_cons_perm vs id (fun v => gather v alloc)))) ?_
       simp only [List.map_id]
       have hg := flatMap_gather_verts vs (altR0List_nodup hM) alloc hsub
       have hv := st.finish_verts
       refine Perm.trans (Perm.cons 0 (Perm.cons (M₀ - 1)
         (Perm.append_left vs (hg.trans hv)))) ?_
       have hpvs : vs.Perm (M₀ :: (List.range' 1 (k + 1) ++ List.range' (M₀ - 1 - k) k)) :=
         Perm.cons M₀ (altR0List_perm_ranges hM)
       refine Perm.trans (Perm.cons 0 (Perm.cons (M₀ - 1) (hpvs.append_right _))) ?_
       have hr : List.range (M₀ + 1) =
           (0 :: List.range' 1 (k + 1)) ++ List.range' (k + 2) (A.sum + cB) ++
           (List.range' (M₀ - 1 - k) k ++ [M₀ - 1, M₀]) := by
         rw [← range'_zero]
         have s1 := range'_succ_split 0 1 (k + 1)
         have s2 := range'_succ_split 0 (1 + (k + 1)) (A.sum + cB)
         have s3 := range'_succ_split 0 (1 + (k + 1) + (A.sum + cB)) k
         have s4 := range'_succ_split 0 (1 + (k + 1) + (A.sum + cB) + k) 2
         simp only [Nat.zero_add] at s1 s2 s3 s4
         rw [show M₀ + 1 = 1 + (k + 1) + (A.sum + cB) + k + 2 by omega, s4, s3, s2, s1]
         have r0 : List.range' 0 1 = [0] := rfl
         have r2 : List.range' (1 + (k + 1) + (A.sum + cB) + k) 2 = [M₀ - 1, M₀] := by
           simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]
           exact ⟨by omega, by omega⟩
         rw [r0, r2, show 1 + (k + 1) = k + 2 by omega,
           show k + 2 + (A.sum + cB) = M₀ - 1 - k by omega]
         simp [List.append_assoc]
       rw [hr]
       simp only [List.cons_append, List.append_assoc]
       apply Perm.cons
       have hpull : ((M₀ - 1) :: M₀ :: (List.range' 1 (k + 1) ++
           (List.range' (M₀ - 1 - k) k ++ List.range' (k + 2) (A.sum + cB)))).Perm
           (List.range' 1 (k + 1) ++ (List.range' (k + 2) (A.sum + cB) ++
             (List.range' (M₀ - 1 - k) k ++ [M₀ - 1, M₀]))) := by
         have h1 : ([M₀ - 1, M₀] ++ (List.range' 1 (k + 1) ++
             (List.range' (M₀ - 1 - k) k ++ List.range' (k + 2) (A.sum + cB)))).Perm
             ((List.range' 1 (k + 1) ++ (List.range' (k + 2) (A.sum + cB) ++
               List.range' (M₀ - 1 - k) k)) ++ [M₀ - 1, M₀]) :=
           List.perm_append_comm.trans
             ((Perm.append_left _ List.perm_append_comm).append_right _)
         simpa [List.append_assoc] using h1
       exact hpull
     hWeights := by
       have dr : distNat (M₀ - 1) 0 = M₀ - 1 := by simp [distNat]
       have dB : distNat 0 M₀ = M₀ := by simp [distNat]
       have hfmA : ((altR0List M₀ k).map (fun v => (v, gather v alloc))).flatMap
           (fun p => distNat (M₀ - 1) p.1 :: p.2.map (distNat p.1)) =
           (altR0List M₀ k).flatMap (fun v => distNat (M₀ - 1) v :: (gather v alloc).map (distNat v)) :=
         List.flatMap_map ..
       rw [dr, hfmA]
       simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dB]
       have h1 : ((M₀ - 1) :: ((altR0List M₀ k).flatMap
           (fun v => distNat (M₀ - 1) v :: (gather v alloc).map (distNat v)) ++
           M₀ :: (gather M₀ alloc).map (distNat M₀))).Perm
           ((M₀ - 1) :: M₀ :: ((altR0List M₀ k).map (distNat (M₀ - 1)) ++
             vs.flatMap (fun v => (gather v alloc).map (distNat v)))) := by
         apply Perm.cons
         have ha := flatMap_cons_perm (altR0List M₀ k) (distNat (M₀ - 1))
           (fun v => (gather v alloc).map (distNat v))
         refine Perm.trans (ha.append_right _) ?_
         simp only [vs, List.flatMap_cons]
         refine Perm.trans List.perm_middle ?_
         apply Perm.cons
         simp only [List.append_assoc]
         apply Perm.append_left
         exact List.perm_append_comm
       refine h1.trans ?_
       have hg := flatMap_gather_weights vs (altR0List_nodup hM) alloc hsub
       have hw0 := st.finish_weights
       have hmap1 : ((List.range' (k + 2) (A.sum + cB)).map (distNat 1)).Perm
           (List.range' (k + 1) (A.sum + cB)) := by
         have h := range'_map_distNat_low (u := 1) (L := k + 2) (len := A.sum + cB) (by omega)
         have hs : k + 2 - 1 = k + 1 := by omega
         exact Perm.of_eq (by rwa [hs] at h)
       have hwa := altR0List_weights_perm hM
       refine Perm.trans (Perm.cons _ (Perm.cons _
         (hwa.append ((hg.trans hw0).trans hmap1)))) ?_
       have hr : List.range' 1 M₀ =
           List.range' 1 k ++ List.range' (k + 1) (A.sum + cB) ++
           List.range' (M₀ - 2 - k) (k + 1) ++ [M₀ - 1, M₀] := by
         have s1 := range'_succ_split 1 k (A.sum + cB)
         have s2 := range'_succ_split 1 (k + (A.sum + cB)) (k + 1)
         have s3 := range'_succ_split 1 (k + (A.sum + cB) + (k + 1)) 2
         conv_lhs => rw [show M₀ = k + (A.sum + cB) + (k + 1) + 2 by omega, s3, s2, s1]
         have r2 : List.range' (1 + (k + (A.sum + cB) + (k + 1))) 2 = [M₀ - 1, M₀] := by
           simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]
           exact ⟨by omega, by omega⟩
         rw [r2, show 1 + k = k + 1 by omega, show 1 + (k + (A.sum + cB)) = M₀ - 2 - k by omega]
       rw [hr]
       have hpull : ([M₀ - 1, M₀] ++ ((List.range' 1 k ++ List.range' (M₀ - 2 - k) (k + 1)) ++
           List.range' (k + 1) (A.sum + cB))).Perm
           ((List.range' 1 k ++ List.range' (k + 1) (A.sum + cB) ++
             List.range' (M₀ - 2 - k) (k + 1)) ++ [M₀ - 1, M₀]) := by
         refine List.perm_append_comm.trans (Perm.append_right _ ?_)
         simp only [List.append_assoc]
         exact Perm.append_left _ List.perm_append_comm
       simpa [List.cons_append, List.append_assoc] using hpull }, rfl⟩

lemma diam5_r1_zero_single (o₁ cB : ℕ) (ho : o₁ % 2 = 1) (hcB : 1 ≤ cB) :
    ∃ d : D5 [o₁] [cB], d.r₁ = 0 := by
  let M₀ := 2 * 0 + 3 + [o₁].sum + cB
  have hM : M₀ = 3 + o₁ + cB := by simp [M₀]
  let vs := M₀ :: altR0List M₀ 0
  let t0 : T1State 2 ([o₁].sum + cB) 1 := T1State.init 2 ([o₁].sum + cB) 1 (by simp; omega)
  have hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs := by simp [t0, T1State.init, WalkState.init]
  have hm1 : 1 ∈ vs := by simp [vs, altR0List, altR0Vert]
  obtain ⟨t1, hc1, hl1, _, hsub1, hg1⟩ :=
    t0.step_delta hsub0 (u := 1) (S := M₀) rfl hm1 (by dsimp [t0, T1State.init]; omega)
      M₀ o₁ 1 (by dsimp [t0, T1State.init]; omega) (Or.inl (by omega)) (by omega) (by omega)
  have hsubF : ∀ p ∈ t1.st.finish, p.1 ∈ vs := by
    intro p hp
    simp only [WalkState.finish, List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact hsub1 p h
    · rw [hc1]; simp [vs]
  have hrem : t1.st.rem.length = cB := by
    rw [t1.hrem, List.length_range']; dsimp [t0, T1State.init] at hl1; simp at hl1; omega
  have hB : (gather M₀ t1.st.finish).length = cB := by
    dsimp [WalkState.finish]
    rw [gather_append, ← hc1, gather_singleton_eq, List.length_append, hrem, hg1]
    have hne : t1.st.cur ≠ 1 := by rw [hc1]; omega
    simp [t0, T1State.init, WalkState.init, gather, hne]
  have hA : ∀ (i : ℕ) (hi : i < [o₁].length), (gather (altR0Vert M₀ i) t1.st.finish).length = [o₁][i] := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hv : altR0Vert M₀ 0 = 1 := rfl
    rw [hv]
    dsimp [WalkState.finish]
    have hne : t1.st.cur ≠ 1 := by rw [hc1]; omega
    rw [gather_append, gather_singleton_ne hne, List.append_nil, hg1]
    simp [t0, T1State.init, WalkState.init, gather]
  obtain ⟨d, hd⟩ := finishToD5R1Zero (A := [o₁]) (k := 0) (cB := cB) rfl t1.st hsubF hB hA
  exact ⟨d, hd⟩

lemma diam5_o1_o1e1 (o₁ o₂ e₁ : ℕ) (ho1 : o₁ % 2 = 1) (ho2 : o₂ % 2 = 1) :
    Nonempty (D5 [o₁] [e₁, o₂]) := by
  obtain ⟨d, hd⟩ := diam5_r1_zero_single o₁ o₂ ho1 (by omega)
  exact ⟨d.attachBranchB hd e₁⟩

lemma altR0Vert_sum_adj {M₀ k i : ℕ} (hM : 2 * k + 3 ≤ M₀) (hi : i + 1 < 2 * k + 1) :
    altR0Vert M₀ i + altR0Vert M₀ (i + 1) = if i % 2 = 0 then M₀ - 1 else M₀ := by
  unfold altR0Vert
  have hmod : (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 := by omega
  split_ifs <;> omega

lemma walk_altR0_odd_chain {A : List ℕ} {k cB : ℕ} (hlenA : A.length = 2 * k + 1)
    (hodd : ∀ i (hi : i < A.length), A[i] % 2 = 1) :
    let M₀ := 2 * k + 3 + A.sum + cB
    let vs := M₀ :: altR0List M₀ k
    ∀ (r : ℕ), r ≤ 2 * k - 1 →
      let pos := 2 * k - r
      ∀ (t : T1State (k + 2) (A.sum + cB) 1),
        t.st.cur = altR0Vert M₀ pos →
        t.len = (A.drop pos).sum →
        2 * t.a + t.len - 1 = (if pos % 2 = 1 then M₀ - 1 else M₀) →
        (∀ p ∈ t.st.alloc, p.1 ∈ vs) →
        ∃ t' : T1State (k + 2) (A.sum + cB) 1,
          t'.st.cur = altR0Vert M₀ (2 * k) ∧
          t'.len = A[2 * k]'(by omega) ∧
          (∀ p ∈ t'.st.alloc, p.1 ∈ vs) ∧
          (gather M₀ t'.st.alloc).length = (gather M₀ t.st.alloc).length ∧
          (∀ i (hi : i < A.length),
            (gather (altR0Vert M₀ i) t'.st.alloc).length =
              (gather (altR0Vert M₀ i) t.st.alloc).length +
                if pos ≤ i ∧ i < 2 * k then A[i] else 0) := by
  intro M₀ vs r
  have hM : 2 * k + 3 ≤ M₀ := by omega
  induction r with
  | zero =>
    intro hr pos t hcur hlen _ hsub
    have hpos : pos = 2 * k := rfl
    have hdrop : (A.drop (2 * k)).sum = A[2 * k]'(by omega) := by
      have hd := drop_sum_eq_add (l := A) (i := 2 * k) (by omega)
      have hnil : A.drop (2 * k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil, List.sum_nil] at hd; omega
    refine ⟨t, by rwa [← hpos], by rw [hlen, hpos, hdrop], hsub, rfl, fun i hi => ?_⟩
    have hn : ¬ (pos ≤ i ∧ i < 2 * k) := by omega
    simp [hn]
  | succ m ih =>
    intro hr pos t hcur hlen hS hsub
    have hpos_lt : pos < 2 * k := by dsimp [pos]; omega
    have hpos_next : pos + 1 = 2 * k - m := by dsimp [pos]; omega
    have hdrop := drop_sum_eq_add (l := A) (i := pos) (by omega)
    have hrem_pos : 1 ≤ (A.drop (pos + 1)).sum := by
      have hd := drop_sum_eq_add (l := A) (i := pos + 1) (by omega)
      have ho := hodd (pos + 1) (by omega)
      omega
    have hvmem : altR0Vert M₀ pos ∈ vs := by
      simp only [vs, altR0List, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨pos, by omega, rfl⟩
    have hadj := altR0Vert_sum_adj hM (i := pos) (by omega)
    have hcur_odd : A[pos]'(by omega) % 2 = 1 := hodd pos (by omega)
    obtain ⟨t1, hc1, hl1, hS1, hsub1, hg1⟩ :=
      t.step_delta hsub hcur hvmem hS (altR0Vert M₀ (pos + 1)) (A[pos]'(by omega)) 1
        (by omega)
        (by rw [hadj]; split_ifs <;> omega)
        (by omega) (by omega)
    have hS1' : 2 * t1.a + t1.len - 1 = if (pos + 1) % 2 = 1 then M₀ - 1 else M₀ := by
      rw [hS1, hadj]; split_ifs <;> omega
    obtain ⟨t', hc', hl', hsub', hgM, hgA⟩ :=
      ih (by omega) t1 (by rw [← hpos_next]; exact hc1)
        (by rw [← hpos_next]; omega)
        (by rw [← hpos_next]; exact hS1')
        hsub1
    refine ⟨t', hc', hl', hsub', ?_, ?_⟩
    · rw [hgM, hg1]
      have hne : M₀ ≠ altR0Vert M₀ pos := Ne.symm (altR0Vert_ne_M0 hM (by omega))
      simp [hne]
    · intro i hi
      rw [hgA i hi, hg1]
      have heq : altR0Vert M₀ i = altR0Vert M₀ pos ↔ i = pos :=
        ⟨fun h => altR0Vert_inj hM (by omega) (by omega) h, fun h => by rw [h]⟩
      simp only [heq]
      by_cases h0 : i = pos
      · have hAi : A[i] = A[pos]'(by omega) := by simp [h0]
        have n1 : ¬ (2 * k - m ≤ i ∧ i < 2 * k) := by omega
        have p1 : pos ≤ i ∧ i < 2 * k := by omega
        rw [if_pos h0, if_neg n1, if_pos p1, hAi, Nat.add_zero]
      · simp only [h0, if_false, Nat.add_zero]
        have hiff : (2 * k - m ≤ i ∧ i < 2 * k) ↔ (pos ≤ i ∧ i < 2 * k) := by omega
        simp only [hiff]

lemma walk_oddA_2evenB_init {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (M₀ e₂ a0 : ℕ) (hcur0 : t0.st.cur = 1) (hS0 : 2 * t0.a + t0.len - 1 = M₀)
    (ha0 : 3 ≤ a0 ∧ a0 % 2 = 1) (he2 : 2 ≤ e₂ ∧ e₂ % 2 = 0)
    (hlen0 : a0 + e₂ < t0.len) (hM : 4 ≤ M₀) (hm1 : 1 ∈ vs) (hmM : M₀ ∈ vs) :
    ∃ t3 : T1State L₀ len₀ u₀,
      t3.st.cur = M₀ - 2 ∧
      t3.len = t0.len - (a0 + e₂) ∧
      2 * t3.a + t3.len - 1 = M₀ - 1 ∧
      (∀ p ∈ t3.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t3.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = 1 then 1 else 0) + (if x = M₀ then e₂ else 0) +
        (if x = 1 then a0 - 1 else 0)) := by
  obtain ⟨t1, hc1, hl1, hS1, hsub1, hg1⟩ :=
    t0.step_delta hsub0 hcur0 hm1 hS0 M₀ 1 1 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨t2, hc2, hl2, hS2, hsub2, hg2⟩ :=
    t1.step_delta hsub1 hc1 hmM hS1 1 e₂ 0 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  have hS2' : 2 * t2.a + t2.len - 1 = M₀ + 1 := by omega
  obtain ⟨t3, hc3, hl3, hS3, hsub3, hg3⟩ :=
    t2.step_delta hsub2 hc2 hm1 hS2' (M₀ - 2) (a0 - 1) 2 (by omega)
      (Or.inr (by omega)) (by omega) (by omega)
  refine ⟨t3, hc3, by omega, by omega, hsub3, fun x => ?_⟩
  rw [hg3, hg2, hg1]

lemma diam5_oddA_2evenB_ge3 {A : List ℕ} {k e₁ e₂ : ℕ}
    (hk : 1 ≤ k) (hlenA : A.length = 2 * k + 1)
    (hodd : ∀ i (hi : i < A.length), A[i] % 2 = 1)
    (hA0 : 3 ≤ A[0]'(by omega))
    (he2 : 2 ≤ e₂ ∧ e₂ % 2 = 0) :
    Nonempty (D5 A [e₁, e₂]) := by
  let M₀ := 2 * k + 3 + A.sum + e₂
  have hM : 2 * k + 3 ≤ M₀ := by omega
  let vs := M₀ :: altR0List M₀ k
  have hsum_drop : A.sum = A[0]'(by omega) + (A.drop 1).sum := by
    have := drop_sum_eq_add (l := A) (i := 0) (by omega); simpa using this
  have hdrop1_pos : 1 ≤ (A.drop 1).sum := by
    have hd := drop_sum_eq_add (l := A) (i := 1) (by omega)
    have ho := hodd 1 (by omega)
    omega
  have hm1 : 1 ∈ vs := by
    simp only [vs, altR0List, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr ⟨0, by omega, rfl⟩
  have hmM : M₀ ∈ vs := by simp [vs]
  have hv0 : altR0Vert M₀ 0 = 1 := rfl
  have hv1 : altR0Vert M₀ 1 = M₀ - 2 := by unfold altR0Vert; simp; omega
  let t0 : T1State (k + 2) (A.sum + e₂) 1 := T1State.init (k + 2) (A.sum + e₂) 1 (by omega)
  have hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs := by simp [t0, T1State.init, WalkState.init]
  obtain ⟨t3, hc3, hl3, hS3, hsub3, hg3⟩ :=
    walk_oddA_2evenB_init t0 hsub0 M₀ e₂ (A[0]'(by omega)) rfl
      (by dsimp [t0, T1State.init]; omega) ⟨hA0, hodd 0 (by omega)⟩ he2
      (by dsimp [t0, T1State.init]; omega) (by omega) hm1 hmM
  have hS3' : 2 * t3.a + t3.len - 1 = if 1 % 2 = 1 then M₀ - 1 else M₀ := by simpa using hS3
  have hl3' : t3.len = (A.drop 1).sum := by dsimp [t0, T1State.init] at hl3; omega
  obtain ⟨tf, hcf, hlf, hsubf, hgMf, hgAf⟩ :=
    walk_altR0_odd_chain (cB := e₂) hlenA hodd (2 * k - 1) (le_refl _) t3
      (by rw [show 2 * k - (2 * k - 1) = 1 by omega, hv1]; exact hc3)
      (by rw [show 2 * k - (2 * k - 1) = 1 by omega]; exact hl3')
      (by rw [show 2 * k - (2 * k - 1) = 1 by omega]; exact hS3')
      hsub3
  have hsubF : ∀ p ∈ tf.st.finish, p.1 ∈ vs := by
    intro p hp
    simp only [WalkState.finish, List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact hsubf p h
    · rw [hcf]
      simp only [vs, altR0List, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨2 * k, by omega, rfl⟩
  have hrem_len : tf.st.rem.length = A[2 * k]'(by omega) := by
    rw [tf.hrem, List.length_range', hlf]
  have hB : (gather M₀ tf.st.finish).length = e₂ := by
    dsimp [WalkState.finish]
    have hne : tf.st.cur ≠ M₀ := by rw [hcf]; exact altR0Vert_ne_M0 hM (by omega)
    rw [gather_append, gather_singleton_ne hne, List.append_nil, hgMf, hg3]
    have hbase : (gather M₀ t0.st.alloc).length = 0 := by simp [t0, T1State.init, WalkState.init, gather]
    have hMne1 : M₀ ≠ 1 := by omega
    rw [show 2 * k + 3 + A.sum + e₂ = M₀ from rfl, hbase]
    simp only [hMne1, if_false, if_true]; omega
  have hA : ∀ (i : ℕ) (hi : i < A.length), (gather (altR0Vert M₀ i) tf.st.finish).length = A[i] := by
    intro i hi
    have hfin : (gather (altR0Vert M₀ i) tf.st.finish).length =
        (gather (altR0Vert M₀ i) tf.st.alloc).length + if i = 2 * k then A[2 * k]'(by omega) else 0 := by
      dsimp [WalkState.finish]
      rw [gather_append, List.length_append]
      by_cases h2k : i = 2 * k
      · subst h2k; rw [← hcf, gather_singleton_eq, hrem_len, if_pos rfl]
      · have hne : tf.st.cur ≠ altR0Vert M₀ i := by
          rw [hcf]; intro heq; exact h2k (altR0Vert_inj hM (by omega) (by omega) heq.symm)
        rw [gather_singleton_ne hne, List.length_nil, if_neg h2k]
    rw [hfin, hgAf i hi, hg3]
    have hbase : (gather (altR0Vert M₀ i) t0.st.alloc).length = 0 := by
      simp [t0, T1State.init, WalkState.init, gather]
    have hneM : altR0Vert M₀ i ≠ M₀ := altR0Vert_ne_M0 hM (by omega)
    have heq0 : altR0Vert M₀ i = 1 ↔ i = 0 := by
      rw [← hv0]
      exact ⟨fun h => altR0Vert_inj hM (by omega) (by omega) h, fun h => by rw [h]⟩
    rw [show 2 * k + 3 + A.sum + e₂ = M₀ from rfl, hbase, if_neg hneM]
    simp only [heq0]
    have hpos1 : 2 * k - (2 * k - 1) = 1 := by omega
    rw [hpos1]
    by_cases h0 : i = 0
    · have hAi : A[i] = A[0]'(by omega) := by simp [h0]
      have n1 : ¬ (1 ≤ i ∧ i < 2 * k) := by omega
      have n2 : ¬ i = 2 * k := by omega
      rw [if_pos h0, if_pos h0, if_neg n1, if_neg n2, hAi]; omega
    · by_cases h2k : i = 2 * k
      · have hAi : A[i] = A[2 * k]'(by omega) := by simp [h2k]
        have n1 : ¬ (1 ≤ i ∧ i < 2 * k) := by omega
        rw [if_neg h0, if_neg h0, if_neg n1, if_pos h2k, hAi]; omega
      · have p1 : 1 ≤ i ∧ i < 2 * k := by omega
        simp only [h0, h2k, p1.1, p1.2, and_self, if_false, if_true]; omega
  obtain ⟨d, hd⟩ := finishToD5R1Zero hlenA tf.st hsubF hB hA
  exact ⟨d.attachBranchB hd e₁⟩

lemma diam5_oddA_2evenB {A : List ℕ} {e₁ e₂ : ℕ}
    (hlen : A.length % 2 = 1) (hodd : ∀ x ∈ A, x % 2 = 1)
    (he1 : 2 ≤ e₁ ∧ e₁ % 2 = 0) (he2 : 2 ≤ e₂ ∧ e₂ % 2 = 0) :
    Nonempty (D5 A [e₁, e₂]) := by
  let k := A.length / 2
  have hlenA : A.length = 2 * k + 1 := by omega
  by_cases hk0 : k = 0
  · have hlen1 : A.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨o₁, rfl⟩
    obtain ⟨d, hd⟩ := diam5_r1_zero_single o₁ e₂ (hodd o₁ (by simp)) (by omega)
    exact ⟨d.attachBranchB hd e₁⟩
  · by_cases hall1 : ∀ x ∈ A, x = 1
    · have hrep : A = List.replicate (2 * k + 1) 1 :=
        List.eq_replicate_iff.mpr ⟨hlenA, hall1⟩
      rw [hrep]
      have he1' : 2 * (e₁ / 2) = e₁ := by omega
      have he2' : 2 * (e₂ / 2) = e₂ := by omega
      rw [← he1', ← he2']
      exact ⟨diam5_microgap2 k (e₁ / 2) (e₂ / 2)⟩
    · push Not at hall1
      rcases hall1 with ⟨x, hxA, hxne1⟩
      have hxodd : x % 2 = 1 := hodd x hxA
      have hx3 : 3 ≤ x := by omega
      have hperm : (x :: A.erase x).Perm A := (List.perm_cons_erase hxA).symm
      have hlenR : (x :: A.erase x).length = 2 * k + 1 := by
        rw [hperm.length_eq]; exact hlenA
      have hoddR : ∀ i (hi : i < (x :: A.erase x).length), (x :: A.erase x)[i] % 2 = 1 := fun i hi =>
        hodd _ (hperm.subset (List.getElem_mem hi))
      obtain ⟨d⟩ := diam5_oddA_2evenB_ge3 (k := k) (e₁ := e₁) (e₂ := e₂)
        (by omega) hlenR hoddR (by simpa using hx3) he2
      exact ⟨d.perm hperm (Perm.refl _)⟩

def balVert (M₀ i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then M₀ - 2
  else if i = 2 then M₀
  else if i % 2 = 1 then (i + 1) / 2
  else M₀ - 1 - i / 2

def balVertList (M₀ p : ℕ) : List ℕ :=
  (List.range (2 * p + 2)).map (balVert M₀)

lemma balVert_inj {M₀ p i j : ℕ} (hp : 1 ≤ p) (hM : 2 * p + 3 ≤ M₀)
    (hi : i < 2 * p + 2) (hj : j < 2 * p + 2)
    (heq : balVert M₀ i = balVert M₀ j) : i = j := by
  unfold balVert at heq; split_ifs at heq <;> omega

lemma balVert_mem_list {M₀ p i : ℕ} (hi : i < 2 * p + 2) :
    balVert M₀ i ∈ balVertList M₀ p := by
  simp only [balVertList, List.mem_map, List.mem_range]
  exact ⟨i, hi, rfl⟩

lemma balVertList_nodup {M₀ p : ℕ} (hp : 1 ≤ p) (hM : 2 * p + 3 ≤ M₀) :
    (balVertList M₀ p).Nodup := by
  rw [balVertList, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  simp only [List.mem_range] at hi hj
  exact balVert_inj hp hM hi hj heq

lemma balPairs_perm_ranges {M₀ p : ℕ} (hp : 1 ≤ p) (hM : 2 * p + 3 ≤ M₀) :
    ((List.range' 2 (p - 1)).flatMap (fun j => [j, M₀ - 1 - j])).Perm
      (List.range' 2 (p - 1) ++ List.range' (M₀ - 1 - p) (p - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]; clear hsub hp
  induction m with
  | zero => simp
  | succ q ih =>
    have hM' : 2 * (q + 1) + 3 ≤ M₀ := by omega
    have h1 := range'_succ_split 2 q 1
    have hq2 : 2 + q = q + 2 := by omega
    rw [hq2] at h1
    have hr1 : List.range' 2 (q + 1) = List.range' 2 q ++ [q + 2] := by simpa using h1
    rw [hr1, List.flatMap_append, List.flatMap_singleton]
    refine Perm.trans ((ih hM').append_right _) ?_
    have hr2 : List.range' (M₀ - 1 - (q + 1 + 1)) (q + 1) =
        (M₀ - 1 - (q + 2)) :: List.range' (M₀ - 1 - (q + 1)) q := by
      rw [List.range'_succ]
      have he1 : M₀ - 1 - (q + 1 + 1) = M₀ - 1 - (q + 2) := by omega
      have he2 : M₀ - 1 - (q + 2) + 1 = M₀ - 1 - (q + 1) := by omega
      rw [he1, he2]
    rw [hr2]
    simp only [List.append_assoc]
    apply Perm.append_left
    exact List.perm_append_comm

lemma balVertList_perm_split {M₀ p : ℕ} (hp : 1 ≤ p) :
    (balVertList M₀ p).Perm
      ([1, M₀ - 2, M₀] ++ (List.range' 2 (p - 1)).flatMap (fun j => [j, M₀ - 1 - j]) ++ [p + 1]) := by
  have hrange : List.range (2 * p + 2) =
      [0, 1, 2] ++ (List.range' 2 (p - 1)).flatMap (fun j => [2 * j - 1, 2 * j]) ++ [2 * p + 1] := by
    have haux : ∀ m, List.range (2 * (m + 1) + 1) =
        [0, 1, 2] ++ (List.range' 2 m).flatMap (fun j => [2 * j - 1, 2 * j]) := by
      intro m
      induction m with
      | zero => rfl
      | succ q ih =>
        have hr1 : List.range (2 * (q + 1 + 1) + 1) =
            List.range (2 * (q + 1) + 1) ++ [2 * (q + 2) - 1, 2 * (q + 2)] := by
          have h1 : 2 * (q + 1 + 1) + 1 = (2 * (q + 1) + 1) + 1 + 1 := by omega
          have h2 : 2 * (q + 1) + 1 = 2 * (q + 2) - 1 := by omega
          have h3 : (2 * (q + 1) + 1) + 1 = 2 * (q + 2) := by omega
          rw [h1, List.range_succ, List.range_succ, List.append_assoc, List.singleton_append, h3, h2]
        have hr2 : List.range' 2 (q + 1) = List.range' 2 q ++ [q + 2] := by
          have s := range'_succ_split 2 q 1
          rw [show 2 + q = q + 2 by omega] at s; simpa using s
        rw [hr1, ih, hr2, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rw [show 2 * p + 2 = (2 * ((p - 1) + 1) + 1) + 1 by omega, List.range_succ, haux (p - 1)]
    congr 2; omega
  rw [balVertList, hrange, List.map_append, List.map_append]
  have hm0 : ([0, 1, 2] : List ℕ).map (balVert M₀) = [1, M₀ - 2, M₀] := rfl
  have hm2 : ([2 * p + 1] : List ℕ).map (balVert M₀) = [p + 1] := by
    simp only [List.map_singleton, balVert]
    have n0 : ¬ 2 * p + 1 = 0 := by omega
    have n1 : ¬ 2 * p + 1 = 1 := by omega
    have n2 : ¬ 2 * p + 1 = 2 := by omega
    have m1 : (2 * p + 1) % 2 = 1 := by omega
    simp only [n0, n1, n2, m1, if_false, if_true]
    congr 1; omega
  have hm1 : ((List.range' 2 (p - 1)).flatMap (fun j => [2 * j - 1, 2 * j])).map (balVert M₀) =
      (List.range' 2 (p - 1)).flatMap (fun j => [j, M₀ - 1 - j]) := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro j hj
    simp only [List.mem_range'] at hj
    simp only [List.map_cons, List.map_nil, balVert]
    have a0 : ¬ 2 * j - 1 = 0 := by omega
    have a1 : ¬ 2 * j - 1 = 1 := by omega
    have a2 : ¬ 2 * j - 1 = 2 := by omega
    have am : (2 * j - 1) % 2 = 1 := by omega
    have b0 : ¬ 2 * j = 0 := by omega
    have b1 : ¬ 2 * j = 1 := by omega
    have b2 : ¬ 2 * j = 2 := by omega
    have bm : ¬ (2 * j) % 2 = 1 := by omega
    simp only [a0, a1, a2, am, b0, b1, b2, bm, if_false, if_true, List.cons.injEq, and_true]
    exact ⟨by omega, by omega⟩
  rw [hm0, hm1, hm2]

lemma perm_interchange4 {α : Type*} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  apply Perm.append_left
  refine Perm.trans List.perm_append_comm ?_
  simp only [List.append_assoc]
  apply Perm.append_left
  exact List.perm_append_comm

def finishBalToD5R1Zero {p len : ℕ} (hp : 1 ≤ p)
    (isR0 : ℕ → Bool)
    (st : WalkState (p + 2) len 1)
    (hsub : ∀ x ∈ st.finish, x.1 ∈ balVertList (2 * p + 3 + len) p) :
    let M₀ := 2 * p + 3 + len
    let vsA := ((List.range' 2 (p - 1)).filter isR0).flatMap (fun j => [j, M₀ - 1 - j]) ++ [p + 1]
    let vsB := [1, M₀ - 2, M₀] ++
      ((List.range' 2 (p - 1)).filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j])
    { d : D5 (vsA.map (fun v => (gather v st.finish).length))
             (vsB.map (fun v => (gather v st.finish).length)) // d.r₁ = 0 } :=
  let M₀ := 2 * p + 3 + len
  let pairs := List.range' 2 (p - 1)
  let vsA := (pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j]) ++ [p + 1]
  let vsB := [1, M₀ - 2, M₀] ++
    (pairs.filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j])
  let alloc := st.finish
  have hM : 2 * p + 3 ≤ M₀ := by omega
  have hpairs : ((pairs.filter (fun j => !isR0 j)) ++ (pairs.filter isR0)).Perm pairs :=
    perm_filter_not_append_filter isR0 pairs
  have hvsPerm : (vsA ++ vsB).Perm (balVertList M₀ p) := by
    have h1 : (vsA ++ vsB).Perm
        ([1, M₀ - 2, M₀] ++
          ((pairs.filter (fun j => !isR0 j) ++ pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j])) ++
          [p + 1]) := by
      rw [List.flatMap_append]
      dsimp only [vsA, vsB]
      have hcomm1 : (((pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j]) ++ [p + 1]) ++
          ([1, M₀ - 2, M₀] ++ (pairs.filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j]))).Perm
          (([1, M₀ - 2, M₀] ++ (pairs.filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j])) ++
            ((pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j]) ++ [p + 1])) := List.perm_append_comm
      simpa [List.append_assoc] using hcomm1
    have h2 : ((pairs.filter (fun j => !isR0 j) ++ pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j])).Perm
        (pairs.flatMap (fun j => [j, M₀ - 1 - j])) := hpairs.flatMap_right _
    exact (h1.trans ((Perm.append_left _ h2).append_right _)).trans
      (balVertList_perm_split hp).symm
  have hnodup : (vsA ++ vsB).Nodup := (balVertList_nodup hp hM).perm hvsPerm.symm
  have hsubAB : ∀ x ∈ alloc, x.1 ∈ vsA ++ vsB := fun x hx =>
    hvsPerm.symm.subset (hsub x hx)
  ⟨{ M := M₀
     r₀ := M₀ - 1
     r₁ := 0
     chA := vsA.map (fun v => (v, gather v alloc))
     chB := vsB.map (fun v => (v, gather v alloc))
     hLenA := by
       rw [List.map_map]; exact Perm.refl _
     hLenB := by
       rw [List.map_map]; exact Perm.refl _
     hVerts := by
       have hfmA : (vsA.map (fun v => (v, gather v alloc))).flatMap (fun q => q.1 :: q.2) =
           vsA.flatMap (fun v => v :: gather v alloc) := List.flatMap_map ..
       have hfmB : (vsB.map (fun v => (v, gather v alloc))).flatMap (fun q => q.1 :: q.2) =
           vsB.flatMap (fun v => v :: gather v alloc) := List.flatMap_map ..
       rw [hfmA, hfmB, ← List.flatMap_append]
       refine Perm.trans (Perm.cons _ (Perm.cons _
         (flatMap_cons_perm (vsA ++ vsB) id (fun v => gather v alloc)))) ?_
       simp only [List.map_id]
       have hg := flatMap_gather_verts (vsA ++ vsB) hnodup alloc hsubAB
       have hv := st.finish_verts
       have hbv : (balVertList M₀ p).Perm
           ([1, M₀ - 2, M₀] ++ (List.range' 2 (p - 1) ++ List.range' (M₀ - 1 - p) (p - 1)) ++ [p + 1]) :=
         (balVertList_perm_split hp).trans
           ((Perm.append_left _ (balPairs_perm_ranges hp hM)).append_right _)
       refine Perm.trans (Perm.cons _ (Perm.cons _
         ((hvsPerm.trans hbv).append (hg.trans hv)))) ?_
       have hr : List.range (M₀ + 1) =
           [0, 1] ++ List.range' 2 (p - 1) ++ [p + 1] ++
           List.range' (p + 2) len ++ List.range' (M₀ - 1 - p) (p - 1) ++ [M₀ - 2, M₀ - 1, M₀] := by
         rw [← range'_zero]
         have s1 := range'_succ_split 0 2 (p - 1)
         have s2 := range'_succ_split 0 (2 + (p - 1)) 1
         have s3 := range'_succ_split 0 (2 + (p - 1) + 1) len
         have s4 := range'_succ_split 0 (2 + (p - 1) + 1 + len) (p - 1)
         have s5 := range'_succ_split 0 (2 + (p - 1) + 1 + len + (p - 1)) 3
         simp only [Nat.zero_add] at s1 s2 s3 s4 s5
         rw [show M₀ + 1 = 2 + (p - 1) + 1 + len + (p - 1) + 3 by omega, s5, s4, s3, s2, s1]
         have r0 : List.range' 0 2 = [0, 1] := rfl
         have r1 : List.range' (2 + (p - 1)) 1 = [p + 1] := by
           simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]; omega
         have r3 : List.range' (2 + (p - 1) + 1 + len + (p - 1)) 3 = [M₀ - 2, M₀ - 1, M₀] := by
           simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]
           exact ⟨by omega, by omega, by omega⟩
         rw [r0, r1, r3, show 2 + (p - 1) + 1 = p + 2 by omega,
           show p + 2 + len = M₀ - 1 - p by omega]
       rw [hr]
       have hfront : ((M₀ - 1) :: 0 :: (([1, M₀ - 2, M₀] ++
           (List.range' 2 (p - 1) ++ List.range' (M₀ - 1 - p) (p - 1)) ++ [p + 1]) ++
           List.range' (p + 2) len)).Perm
           ([0, 1] ++ [M₀ - 2, M₀ - 1, M₀] ++
             (List.range' 2 (p - 1) ++ (List.range' (M₀ - 1 - p) (p - 1) ++ ([p + 1] ++ List.range' (p + 2) len)))) := by
         have hidx : ([3, 0, 1, 2, 4] : List ℕ).Perm [0, 1, 2, 3, 4] := by decide
         have hf : ([M₀ - 1, 0, 1, M₀ - 2, M₀] : List ℕ).Perm [0, 1, M₀ - 2, M₀ - 1, M₀] := by
           simpa using hidx.map (fun i => [0, 1, M₀ - 2, M₀ - 1, M₀][i]!)
         simpa [List.cons_append, List.append_assoc] using
           hf.append (Perm.refl (List.range' 2 (p - 1) ++
             List.range' (M₀ - 1 - p) (p - 1) ++ [p + 1] ++ List.range' (p + 2) len))
       refine hfront.trans ?_
       simp only [List.append_assoc]
       apply Perm.append_left
       refine Perm.trans List.perm_append_comm ?_
       simp only [List.append_assoc]
       apply Perm.append_left
       have hmid : (List.range' (M₀ - 1 - p) (p - 1) ++
           ([p + 1] ++ (List.range' (p + 2) len ++ [M₀ - 2, M₀ - 1, M₀]))).Perm
           ([p + 1] ++ (List.range' (p + 2) len ++
             (List.range' (M₀ - 1 - p) (p - 1) ++ [M₀ - 2, M₀ - 1, M₀]))) := by
         have h1 : (List.range' (M₀ - 1 - p) (p - 1) ++ ([p + 1] ++ List.range' (p + 2) len)).Perm
             (([p + 1] ++ List.range' (p + 2) len) ++ List.range' (M₀ - 1 - p) (p - 1)) :=
           List.perm_append_comm
         simpa [List.append_assoc] using h1.append_right [M₀ - 2, M₀ - 1, M₀]
       exact hmid
     hWeights := by
       have dr : distNat (M₀ - 1) 0 = M₀ - 1 := distNat_zero_right _
       have hfmA : (vsA.map (fun v => (v, gather v alloc))).flatMap
           (fun q => distNat (M₀ - 1) q.1 :: q.2.map (distNat q.1)) =
           vsA.flatMap (fun v => distNat (M₀ - 1) v :: (gather v alloc).map (distNat v)) :=
         List.flatMap_map ..
       have hfmB : (vsB.map (fun v => (v, gather v alloc))).flatMap
           (fun q => distNat 0 q.1 :: q.2.map (distNat q.1)) =
           vsB.flatMap (fun v => distNat 0 v :: (gather v alloc).map (distNat v)) :=
         List.flatMap_map ..
       rw [dr, hfmA, hfmB]
       have ha := flatMap_cons_perm vsA (distNat (M₀ - 1)) (fun v => (gather v alloc).map (distNat v))
       have hb := flatMap_cons_perm vsB (distNat 0) (fun v => (gather v alloc).map (distNat v))
       refine Perm.trans (Perm.cons _ (ha.append hb)) ?_
       have hre : ((vsA.map (distNat (M₀ - 1)) ++ vsA.flatMap (fun v => (gather v alloc).map (distNat v))) ++
           (vsB.map (distNat 0) ++ vsB.flatMap (fun v => (gather v alloc).map (distNat v)))).Perm
           ((vsA.map (distNat (M₀ - 1)) ++ vsB.map (distNat 0)) ++
             (vsA ++ vsB).flatMap (fun v => (gather v alloc).map (distNat v))) := by
         conv_rhs => rw [List.flatMap_append]
         exact perm_interchange4 _ _ _ _
       refine Perm.trans (Perm.cons _ hre) ?_
       have hpairW_A : (((pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j])).map (distNat (M₀ - 1))).Perm
           ((pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j])) := by
         rw [List.map_flatMap]
         have hper : ∀ l : List ℕ, (∀ j ∈ l, j ≤ M₀ - 1) →
             (l.flatMap (fun j => [distNat (M₀ - 1) j, distNat (M₀ - 1) (M₀ - 1 - j)])).Perm
               (l.flatMap (fun j => [j, M₀ - 1 - j])) := by
           intro l hl
           induction l with
           | nil => simp
           | cons j t ih =>
             simp only [List.flatMap_cons]
             have hj : j ≤ M₀ - 1 := hl j (by simp)
             have d1 : distNat (M₀ - 1) j = M₀ - 1 - j := by simp [distNat]; omega
             have d2 : distNat (M₀ - 1) (M₀ - 1 - j) = j := by simp [distNat]; omega
             rw [d1, d2]
             exact (Perm.swap _ _ _).append (ih (fun x hx => hl x (by simp [hx])))
         have hle : ∀ j ∈ pairs.filter isR0, j ≤ M₀ - 1 := by
           intro j hj
           simp only [pairs, List.mem_filter, List.mem_range'] at hj; omega
         simpa using hper (pairs.filter isR0) hle
       have hpairW_B : (((pairs.filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j])).map (distNat 0)) =
           (pairs.filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j]) :=
         List.map_id'' (fun x => distNat_zero_left x) _
       have hrootW : (vsA.map (distNat (M₀ - 1)) ++ vsB.map (distNat 0)).Perm
           ([1, M₀ - 2, M₀] ++ (List.range' 2 (p - 1) ++ List.range' (M₀ - 1 - p) (p - 1)) ++ [M₀ - 2 - p]) := by
         dsimp only [vsA, vsB]
         rw [List.map_append, List.map_append, hpairW_B]
         have hsing : ([p + 1] : List ℕ).map (distNat (M₀ - 1)) = [M₀ - 2 - p] := by
           simp only [List.map_singleton, distNat]; congr 1; omega
         have hfix : ([1, M₀ - 2, M₀] : List ℕ).map (distNat 0) = [1, M₀ - 2, M₀] := by
           simp [distNat_zero_left]
         rw [hsing, hfix]
         refine Perm.trans ((hpairW_A.append_right _).append_right _) ?_
         have hswap : (((pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j]) ++ [M₀ - 2 - p]) ++
             ([1, M₀ - 2, M₀] ++ (pairs.filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j]))).Perm
             ([1, M₀ - 2, M₀] ++
               ((pairs.filter (fun j => !isR0 j) ++ pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j])) ++
               [M₀ - 2 - p]) := by
           rw [List.flatMap_append]
           simpa [List.append_assoc] using
             (List.perm_append_comm : (((pairs.filter isR0).flatMap (fun j => [j, M₀ - 1 - j]) ++ [M₀ - 2 - p]) ++
               ([1, M₀ - 2, M₀] ++ (pairs.filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j]))).Perm _)
         exact hswap.trans
           ((Perm.append_left _ ((hpairs.flatMap_right _).trans (balPairs_perm_ranges hp hM))).append_right _)
       have hg := flatMap_gather_weights (vsA ++ vsB) hnodup alloc hsubAB
       have hw0 := st.finish_weights
       have hmap1 : ((List.range' (p + 2) len).map (distNat 1)).Perm (List.range' (p + 1) len) := by
         have h := range'_map_distNat_low (u := 1) (L := p + 2) (len := len) (by omega)
         have hs : p + 2 - 1 = p + 1 := by omega
         exact Perm.of_eq (by rwa [hs] at h)
       refine Perm.trans (Perm.cons _ (hrootW.append ((hg.trans hw0).trans hmap1))) ?_
       have hr : List.range' 1 M₀ =
           [1] ++ List.range' 2 (p - 1) ++ List.range' (p + 1) len ++
           [M₀ - 2 - p] ++ List.range' (M₀ - 1 - p) (p - 1) ++ [M₀ - 2, M₀ - 1, M₀] := by
         have s1 := range'_succ_split 1 1 (p - 1)
         have s2 := range'_succ_split 1 (1 + (p - 1)) len
         have s3 := range'_succ_split 1 (1 + (p - 1) + len) 1
         have s4 := range'_succ_split 1 (1 + (p - 1) + len + 1) (p - 1)
         have s5 := range'_succ_split 1 (1 + (p - 1) + len + 1 + (p - 1)) 3
         conv_lhs => rw [show M₀ = 1 + (p - 1) + len + 1 + (p - 1) + 3 by omega, s5, s4, s3, s2, s1]
         have r0 : List.range' 1 1 = [1] := rfl
         have r1 : List.range' (1 + (1 + (p - 1) + len)) 1 = [M₀ - 2 - p] := by
           simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]; omega
         have r3 : List.range' (1 + (1 + (p - 1) + len + 1 + (p - 1))) 3 = [M₀ - 2, M₀ - 1, M₀] := by
           simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]
           exact ⟨by omega, by omega, by omega⟩
         rw [r0, r1, r3, show 1 + (1 + (p - 1)) = p + 1 by omega,
           show 1 + (1 + (p - 1) + len + 1) = M₀ - 1 - p by omega]
       rw [hr]
       have hfront : ((M₀ - 1) :: (([1, M₀ - 2, M₀] ++
           (List.range' 2 (p - 1) ++ List.range' (M₀ - 1 - p) (p - 1)) ++ [M₀ - 2 - p]) ++
           List.range' (p + 1) len)).Perm
           ([1] ++ [M₀ - 2, M₀ - 1, M₀] ++
             (List.range' 2 (p - 1) ++ (List.range' (M₀ - 1 - p) (p - 1) ++ ([M₀ - 2 - p] ++ List.range' (p + 1) len)))) := by
         have hidx : ([2, 0, 1, 3] : List ℕ).Perm [0, 1, 2, 3] := by decide
         have hf : ([M₀ - 1, 1, M₀ - 2, M₀] : List ℕ).Perm [1, M₀ - 2, M₀ - 1, M₀] := by
           simpa using hidx.map (fun i => [1, M₀ - 2, M₀ - 1, M₀][i]!)
         simpa [List.cons_append, List.append_assoc] using
           hf.append (Perm.refl (List.range' 2 (p - 1) ++
             List.range' (M₀ - 1 - p) (p - 1) ++ [M₀ - 2 - p] ++ List.range' (p + 1) len))
       refine hfront.trans ?_
       simp only [List.append_assoc]
       apply Perm.append_left
       refine Perm.trans List.perm_append_comm ?_
       simp only [List.append_assoc]
       apply Perm.append_left
       have hmid : (List.range' (M₀ - 1 - p) (p - 1) ++
           ([M₀ - 2 - p] ++ (List.range' (p + 1) len ++ [M₀ - 2, M₀ - 1, M₀]))).Perm
           (List.range' (p + 1) len ++ ([M₀ - 2 - p] ++
             (List.range' (M₀ - 1 - p) (p - 1) ++ [M₀ - 2, M₀ - 1, M₀]))) := by
         have h1 : (List.range' (M₀ - 1 - p) (p - 1) ++ ([M₀ - 2 - p] ++ List.range' (p + 1) len)).Perm
             ((List.range' (p + 1) len ++ [M₀ - 2 - p]) ++ List.range' (M₀ - 1 - p) (p - 1)) := by
           refine List.perm_append_comm.trans ?_
           exact List.perm_append_comm.append_right _
         simpa [List.append_assoc] using h1.append_right [M₀ - 2, M₀ - 1, M₀]
       exact hmid }, rfl⟩

lemma walk_bal1_first4 {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (M₀ b1 b2 b3 : ℕ) (hM : 10 ≤ M₀)
    (hcur0 : t0.st.cur = 1) (hS0 : 2 * t0.a + t0.len - 1 = M₀)
    (hlen0 : 1 + b1 + b2 + b3 < t0.len)
    (hb1 : 2 ≤ b1 ∧ b1 % 2 = 0) (hb2 : 2 ≤ b2 ∧ b2 % 2 = 0) (hb3 : 2 ≤ b3 ∧ b3 % 2 = 0)
    (hm1 : 1 ∈ vs) (hmM : M₀ ∈ vs) (hm3 : 3 ∈ vs) (hmM2 : M₀ - 2 ∈ vs) :
    ∃ t4 : T1State L₀ len₀ u₀,
      t4.st.cur = 1 ∧
      t4.len = t0.len - (1 + b1 + b2 + b3) ∧
      2 * t4.a + t4.len - 1 = M₀ - 1 ∧
      (∀ p ∈ t4.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t4.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = 1 then 1 else 0) + (if x = M₀ then b2 else 0) +
        (if x = 3 then b3 else 0) + (if x = M₀ - 2 then b1 else 0)) := by
  obtain ⟨t1, hc1, hl1, hS1, hsub1, hg1⟩ :=
    t0.step_delta hsub0 hcur0 hm1 hS0 M₀ 1 1 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨t2, hc2, hl2, hS2, hsub2, hg2⟩ :=
    t1.step_delta hsub1 hc1 hmM hS1 3 b2 2 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨t3, hc3, hl3, hS3, hsub3, hg3⟩ :=
    t2.step_delta hsub2 hc2 hm3 hS2 (M₀ - 2) b3 2 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t4, hc4, hl4, hS4, hsub4, hg4⟩ :=
    t3.step_delta hsub3 hc3 hmM2 hS3 1 b1 2 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  refine ⟨t4, hc4, by omega, by omega, hsub4, fun x => ?_⟩
  rw [hg4, hg3, hg2, hg1]

lemma walk_bal1_last4 {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t4 : T1State L₀ len₀ u₀) (hsub4 : ∀ p ∈ t4.st.alloc, p.1 ∈ vs)
    (M₀ b0 b4 a0 a1 : ℕ) (hM : 10 ≤ M₀)
    (hcur4 : t4.st.cur = 1) (hS4 : 2 * t4.a + t4.len - 1 = M₀ - 1)
    (hlen4 : (b0 - 1) + a1 + a0 + b4 < t4.len)
    (hb0 : 2 ≤ b0 ∧ b0 % 2 = 0) (hb4 : 2 ≤ b4 ∧ b4 % 2 = 0)
    (ha0 : a0 % 2 = 1) (ha1 : a1 % 2 = 1)
    (hm1 : 1 ∈ vs) (hmM3 : M₀ - 3 ∈ vs) (hm2 : 2 ∈ vs) (hmM4 : M₀ - 4 ∈ vs) :
    ∃ t8 : T1State L₀ len₀ u₀,
      t8.st.cur = 4 ∧
      t8.len = t4.len - ((b0 - 1) + a1 + a0 + b4) ∧
      2 * t8.a + t8.len - 1 = M₀ ∧
      (∀ p ∈ t8.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t8.st.alloc).length =
        (gather x t4.st.alloc).length +
        (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 3 then a1 else 0) +
        (if x = 2 then a0 else 0) + (if x = M₀ - 4 then b4 else 0)) := by
  obtain ⟨t5, hc5, hl5, hS5, hsub5, hg5⟩ :=
    t4.step_delta hsub4 hcur4 hm1 hS4 (M₀ - 3) (b0 - 1) 1 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t6, hc6, hl6, hS6, hsub6, hg6⟩ :=
    t5.step_delta hsub5 hc5 hmM3 hS5 2 a1 1 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨t7, hc7, hl7, hS7, hsub7, hg7⟩ :=
    t6.step_delta hsub6 hc6 hm2 hS6 (M₀ - 4) a0 1 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t8, hc8, hl8, hS8, hsub8, hg8⟩ :=
    t7.step_delta hsub7 hc7 hmM4 hS7 4 b4 2 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  refine ⟨t8, hc8, by omega, by omega, hsub8, fun x => ?_⟩
  rw [hg8, hg7, hg6, hg5]

lemma walk_bal2_c1 {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ p ∈ t0.st.alloc, p.1 ∈ vs)
    (M₀ b2 b3 : ℕ) (hM : 12 ≤ M₀)
    (hcur0 : t0.st.cur = 1) (hS0 : 2 * t0.a + t0.len - 1 = M₀)
    (hlen0 : 2 + b2 + b3 < t0.len)
    (hb2 : 2 ≤ b2 ∧ b2 % 2 = 0) (hb3 : 2 ≤ b3 ∧ b3 % 2 = 0)
    (hm1 : 1 ∈ vs) (hmM2 : M₀ - 2 ∈ vs) (hm2 : 2 ∈ vs) (hmM : M₀ ∈ vs) :
    ∃ t4 : T1State L₀ len₀ u₀,
      t4.st.cur = 4 ∧
      t4.len = t0.len - (2 + b2 + b3) ∧
      2 * t4.a + t4.len - 1 = M₀ + 4 ∧
      (∀ p ∈ t4.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t4.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = 1 then 1 else 0) + (if x = M₀ - 2 then 1 else 0) +
        (if x = 2 then b3 else 0) + (if x = M₀ then b2 else 0)) := by
  obtain ⟨t1, hc1, hl1, hS1, hsub1, hg1⟩ :=
    t0.step_delta hsub0 hcur0 hm1 hS0 (M₀ - 2) 1 1 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t2, hc2, hl2, hS2, hsub2, hg2⟩ :=
    t1.step_delta hsub1 hc1 hmM2 hS1 2 1 1 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨t3, hc3, hl3, hS3, hsub3, hg3⟩ :=
    t2.step_delta hsub2 hc2 hm2 hS2 M₀ b3 2 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨t4, hc4, hl4, hS4, hsub4, hg4⟩ :=
    t3.step_delta hsub3 hc3 hmM hS3 4 b2 2 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  refine ⟨t4, hc4, by omega, by omega, hsub4, fun x => ?_⟩
  rw [hg4, hg3, hg2, hg1]

lemma walk_bal2_c2 {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t4 : T1State L₀ len₀ u₀) (hsub4 : ∀ p ∈ t4.st.alloc, p.1 ∈ vs)
    (M₀ b1 b4 b7 : ℕ) (hM : 12 ≤ M₀)
    (hcur4 : t4.st.cur = 4) (hS4 : 2 * t4.a + t4.len - 1 = M₀ + 4)
    (hlen4 : b7 + (b1 - 1) + 1 + b4 < t4.len)
    (hb1 : 2 ≤ b1 ∧ b1 % 2 = 0) (hb4 : 2 ≤ b4 ∧ b4 % 2 = 0) (hb7 : 2 ≤ b7 ∧ b7 % 2 = 0)
    (hm4 : 4 ∈ vs) (hmM2 : M₀ - 2 ∈ vs) (hm3 : 3 ∈ vs) (hmM3 : M₀ - 3 ∈ vs) :
    ∃ t8 : T1State L₀ len₀ u₀,
      t8.st.cur = 1 ∧
      t8.len = t4.len - (b7 + (b1 - 1) + 1 + b4) ∧
      2 * t8.a + t8.len - 1 = M₀ - 2 ∧
      (∀ p ∈ t8.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t8.st.alloc).length =
        (gather x t4.st.alloc).length +
        (if x = 4 then b7 else 0) + (if x = M₀ - 2 then b1 - 1 else 0) +
        (if x = 3 then 1 else 0) + (if x = M₀ - 3 then b4 else 0)) := by
  obtain ⟨t5, hc5, hl5, hS5, hsub5, hg5⟩ :=
    t4.step_delta hsub4 hcur4 hm4 hS4 (M₀ - 2) b7 2 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t6, hc6, hl6, hS6, hsub6, hg6⟩ :=
    t5.step_delta hsub5 hc5 hmM2 hS5 3 (b1 - 1) 1 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t7, hc7, hl7, hS7, hsub7, hg7⟩ :=
    t6.step_delta hsub6 hc6 hm3 hS6 (M₀ - 3) 1 1 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t8, hc8, hl8, hS8, hsub8, hg8⟩ :=
    t7.step_delta hsub7 hc7 hmM3 hS7 1 b4 2 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  refine ⟨t8, hc8, by omega, by omega, hsub8, fun x => ?_⟩
  rw [hg8, hg7, hg6, hg5]

lemma walk_bal2_c3 {L₀ len₀ u₀ : ℕ} {vs : List ℕ}
    (t8 : T1State L₀ len₀ u₀) (hsub8 : ∀ p ∈ t8.st.alloc, p.1 ∈ vs)
    (M₀ b0 b5 b6 b8 : ℕ) (hM : 12 ≤ M₀)
    (hcur8 : t8.st.cur = 1) (hS8 : 2 * t8.a + t8.len - 1 = M₀ - 2)
    (hlen8 : (b0 - 1) + b6 + (b5 - 1) + b8 < t8.len)
    (hb0 : 2 ≤ b0 ∧ b0 % 2 = 0) (hb5 : 2 ≤ b5 ∧ b5 % 2 = 0)
    (hb6 : 2 ≤ b6 ∧ b6 % 2 = 0) (hb8 : 2 ≤ b8 ∧ b8 % 2 = 0)
    (hm1 : 1 ∈ vs) (hmM4 : M₀ - 4 ∈ vs) (hm3 : 3 ∈ vs) (hmM5 : M₀ - 5 ∈ vs) :
    ∃ t12 : T1State L₀ len₀ u₀,
      t12.st.cur = 5 ∧
      t12.len = t8.len - ((b0 - 1) + b6 + (b5 - 1) + b8) ∧
      2 * t12.a + t12.len - 1 = M₀ ∧
      (∀ p ∈ t12.st.alloc, p.1 ∈ vs) ∧
      (∀ x, (gather x t12.st.alloc).length =
        (gather x t8.st.alloc).length +
        (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 4 then b6 else 0) +
        (if x = 3 then b5 - 1 else 0) + (if x = M₀ - 5 then b8 else 0)) := by
  obtain ⟨t9, hc9, hl9, hS9, hsub9, hg9⟩ :=
    t8.step_delta hsub8 hcur8 hm1 hS8 (M₀ - 4) (b0 - 1) 1 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t10, hc10, hl10, hS10, hsub10, hg10⟩ :=
    t9.step_delta hsub9 hc9 hmM4 hS9 3 b6 2 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨t11, hc11, hl11, hS11, hsub11, hg11⟩ :=
    t10.step_delta hsub10 hc10 hm3 hS10 (M₀ - 5) (b5 - 1) 1 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨t12, hc12, hl12, hS12, hsub12, hg12⟩ :=
    t11.step_delta hsub11 hc11 hmM5 hS11 5 b8 2 (by omega) (Or.inl (by omega)) (by omega) (by omega)
  refine ⟨t12, hc12, by omega, by omega, hsub12, fun x => ?_⟩
  rw [hg12, hg11, hg10, hg9]

lemma walk_bal_b4_loop {L₀ len₀ u₀ : ℕ} {M₀ p : ℕ} (hM : 2 * p + 3 ≤ M₀) :
    ∀ (m j₀ : ℕ) (Brem : List ℕ) (t : T1State L₀ len₀ u₀),
      2 ≤ j₀ → j₀ + 2 * m ≤ p + 1 →
      Brem.length = 4 * m →
      (∀ x ∈ Brem, 2 ≤ x ∧ x % 2 = 0) →
      t.st.cur = j₀ →
      Brem.sum < t.len →
      2 * t.a + t.len - 1 = M₀ →
      (∀ q ∈ t.st.alloc, q.1 ∈ balVertList M₀ p) →
      ∃ t' : T1State L₀ len₀ u₀,
        t'.st.cur = j₀ + 2 * m ∧
        t'.len = t.len - Brem.sum ∧
        2 * t'.a + t'.len - 1 = M₀ ∧
        (∀ q ∈ t'.st.alloc, q.1 ∈ balVertList M₀ p) ∧
        (∀ x, (gather x t'.st.alloc).length = (gather x t.st.alloc).length +
          if ∃ i < 2 * m, x = j₀ + i ∨ x = M₀ - 1 - (j₀ + i) then
            let idx := if x ≤ p then 2 * (x - j₀) else 2 * (M₀ - 1 - x - j₀) + 1
            Brem.getD idx 0
          else 0) := by
  intro m
  induction m with
  | zero =>
    intro j₀ Brem t _ _ hlen _ hcur _ hS hsub
    have hnil : Brem = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨t, by simpa using hcur, by simp, hS, hsub, fun x => ?_⟩
    simp
  | succ q ih =>
    intro j₀ Brem t hj₀ hjp hlen hev hcur hsum hS hsub
    have hex : ∃ c0 c1 c2 c3 rest, Brem = c0 :: c1 :: c2 :: c3 :: rest := by
      rcases Brem with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩⟩
      all_goals first | exact ⟨c0, c1, c2, c3, rest, rfl⟩ | (simp at hlen; try omega)
    rcases hex with ⟨c0, c1, c2, c3, rest, rfl⟩
    have hmem : ∀ i < 2 * p + 2, balVert M₀ i ∈ balVertList M₀ p := fun i hi => balVert_mem_list hi
    have hj_mem : ∀ j, 2 ≤ j → j ≤ p → j ∈ balVertList M₀ p ∧ M₀ - 1 - j ∈ balVertList M₀ p := by
      intro j hj1 hj2
      constructor
      · have h1 : balVert M₀ (2 * j - 1) = j := by
          unfold balVert
          have a0 : ¬ 2 * j - 1 = 0 := by omega
          have a1 : ¬ 2 * j - 1 = 1 := by omega
          have a2 : ¬ 2 * j - 1 = 2 := by omega
          have am : (2 * j - 1) % 2 = 1 := by omega
          simp only [a0, a1, a2, am, if_false, if_true]; omega
        rw [← h1]; exact hmem (2 * j - 1) (by omega)
      · have h2 : balVert M₀ (2 * j) = M₀ - 1 - j := by
          unfold balVert
          have b0 : ¬ 2 * j = 0 := by omega
          have b1 : ¬ 2 * j = 1 := by omega
          have b2 : ¬ 2 * j = 2 := by omega
          have bm : ¬ (2 * j) % 2 = 1 := by omega
          simp only [b0, b1, b2, bm, if_false]; omega
        rw [← h2]; exact hmem (2 * j) (by omega)
    have hsum' : c0 + c1 + c2 + c3 + rest.sum < t.len := by simpa [Nat.add_assoc] using hsum
    obtain ⟨t6, hc6, hl6, hS6, hsub6, hg6⟩ :=
      walk_B4_generic t hsub j₀ (M₀ - 1 - j₀) (j₀ + 1) (M₀ - 2 - j₀) (j₀ + 2) M₀ c0 c1 c2 c3
        (hj_mem j₀ hj₀ (by omega)).1 (hj_mem j₀ hj₀ (by omega)).2
        (hj_mem (j₀ + 1) (by omega) (by omega)).1
        (by simpa [show M₀ - 1 - (j₀ + 1) = M₀ - 2 - j₀ by omega] using (hj_mem (j₀ + 1) (by omega) (by omega)).2)
        hcur hS (by omega)
        (hev c0 (by simp)) (hev c1 (by simp)).2 (hev c2 (by simp)).2 (hev c3 (by simp))
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    have hS6' : 2 * t6.a + t6.len - 1 = M₀ := by omega
    obtain ⟨tf, hcf, hlf, hSf, hsubf, hgf⟩ :=
      ih (j₀ + 2) rest t6 (by omega) (by omega) (by simp at hlen; omega)
        (fun x hx => hev x (by simp [hx])) hc6 (by omega) hS6' hsub6
    refine ⟨tf, by rw [hcf]; omega, by simp [hlf, hl6]; omega, hSf, hsubf, fun x => ?_⟩
    rw [hgf x, hg6 x]
    have h0 := (hev c0 (by simp)).1
    have h3 := (hev c3 (by simp)).1
    by_cases hx0 : x = j₀
    · subst hx0
      have n1 : ¬ x = M₀ - 1 - x := by omega
      have n2 : ¬ x = x + 1 := by omega
      have n3 : ¬ x = M₀ - 2 - x := by omega
      have hn : ¬ ∃ i < 2 * q, x = x + 2 + i ∨ x = M₀ - 1 - (x + 2 + i) := by
        intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have hp : ∃ i < 2 * (q + 1), x = x + i ∨ x = M₀ - 1 - (x + i) := ⟨0, by omega, Or.inl (by omega)⟩
      have hle : x ≤ p := by omega
      simp only [n1, n2, n3, hn, hp, hle, if_false, if_true, Nat.sub_self,
        Nat.mul_zero, List.getD_cons_zero]
      omega
    · by_cases hx1 : x = M₀ - 1 - j₀
      · subst hx1
        have n2 : ¬ M₀ - 1 - j₀ = j₀ + 1 := by omega
        have n3 : ¬ M₀ - 1 - j₀ = M₀ - 2 - j₀ := by omega
        have hn : ¬ ∃ i < 2 * q, M₀ - 1 - j₀ = j₀ + 2 + i ∨ M₀ - 1 - j₀ = M₀ - 1 - (j₀ + 2 + i) := by
          intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
        have hp : ∃ i < 2 * (q + 1), M₀ - 1 - j₀ = j₀ + i ∨ M₀ - 1 - j₀ = M₀ - 1 - (j₀ + i) :=
          ⟨0, by omega, Or.inr (by omega)⟩
        have hgt : ¬ M₀ - 1 - j₀ ≤ p := by omega
        have hidx : 2 * (M₀ - 1 - (M₀ - 1 - j₀) - j₀) + 1 = 1 := by omega
        simp only [hx0, n2, n3, hn, hp, hgt, hidx, if_false, if_true,
          List.getD_cons_succ, List.getD_cons_zero]
        omega
      · by_cases hx2 : x = j₀ + 1
        · subst hx2
          have n3 : ¬ j₀ + 1 = M₀ - 2 - j₀ := by omega
          have hn : ¬ ∃ i < 2 * q, j₀ + 1 = j₀ + 2 + i ∨ j₀ + 1 = M₀ - 1 - (j₀ + 2 + i) := by
            intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
          have hp : ∃ i < 2 * (q + 1), j₀ + 1 = j₀ + i ∨ j₀ + 1 = M₀ - 1 - (j₀ + i) :=
            ⟨1, by omega, Or.inl (by omega)⟩
          have hle : j₀ + 1 ≤ p := by omega
          have hidx : 2 * (j₀ + 1 - j₀) = 2 := by omega
          simp only [hx0, hx1, n3, hn, hp, hle, hidx, if_false, if_true,
            List.getD_cons_succ, List.getD_cons_zero]
          omega
        · by_cases hx3 : x = M₀ - 2 - j₀
          · subst hx3
            have hn : ¬ ∃ i < 2 * q, M₀ - 2 - j₀ = j₀ + 2 + i ∨ M₀ - 2 - j₀ = M₀ - 1 - (j₀ + 2 + i) := by
              intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
            have hp : ∃ i < 2 * (q + 1), M₀ - 2 - j₀ = j₀ + i ∨ M₀ - 2 - j₀ = M₀ - 1 - (j₀ + i) :=
              ⟨1, by omega, Or.inr (by omega)⟩
            have hgt : ¬ M₀ - 2 - j₀ ≤ p := by omega
            have hidx : 2 * (M₀ - 1 - (M₀ - 2 - j₀) - j₀) + 1 = 3 := by omega
            simp only [hx0, hx1, hx2, hn, hp, hgt, hidx, if_false, if_true,
              List.getD_cons_succ, List.getD_cons_zero]
            omega
          · simp only [hx0, hx1, hx2, hx3, if_false, Nat.add_zero]
            by_cases hrem : ∃ i < 2 * q, x = j₀ + 2 + i ∨ x = M₀ - 1 - (j₀ + 2 + i)
            · have hp : ∃ i < 2 * (q + 1), x = j₀ + i ∨ x = M₀ - 1 - (j₀ + i) := by
                rcases hrem with ⟨i, hi, h⟩; refine ⟨i + 2, by omega, ?_⟩
                rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
              simp only [hrem, hp, if_true]
              rcases hrem with ⟨i, hi, h | h⟩
              · have hle : x ≤ p := by omega
                have hge : j₀ + 2 ≤ x := by omega
                simp only [hle, if_true]
                have hs : 2 * (x - j₀) = 2 * (x - (j₀ + 2)) + 4 := by omega
                rw [hs]; simp
              · have hgt : ¬ x ≤ p := by omega
                simp only [hgt, if_false]
                have hs : 2 * (M₀ - 1 - x - j₀) + 1 = (2 * (M₀ - 1 - x - (j₀ + 2)) + 1) + 4 := by omega
                rw [hs]; simp
            · have hn : ¬ ∃ i < 2 * (q + 1), x = j₀ + i ∨ x = M₀ - 1 - (j₀ + i) := by
                intro ⟨i, hi, h⟩
                have hi2 : 2 ≤ i := by
                  by_contra hlt
                  have h01 : i = 0 ∨ i = 1 := by omega
                  rcases h01 with rfl | rfl
                  · rcases h with h | h <;> omega
                  · rcases h with h | h <;> omega
                exact hrem ⟨i - 2, by omega, by rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega)⟩
              simp only [hrem, hn, if_false]

lemma walk_bal_odd_tail {L₀ len₀ u₀ : ℕ} {M₀ p : ℕ} (hM : 2 * p + 3 ≤ M₀) :
    ∀ (m j₁ : ℕ) (Arem : List ℕ) (t : T1State L₀ len₀ u₀),
      2 ≤ j₁ → j₁ + m = p + 1 →
      (hlen : Arem.length = 2 * m + 1) →
      (∀ x ∈ Arem, x % 2 = 1) →
      t.st.cur = j₁ →
      t.len = Arem.sum →
      2 * t.a + t.len - 1 = M₀ →
      (∀ q ∈ t.st.alloc, q.1 ∈ balVertList M₀ p) →
      ∃ t' : T1State L₀ len₀ u₀,
        t'.st.cur = p + 1 ∧
        t'.len = Arem[2 * m]'(by omega) ∧
        (∀ q ∈ t'.st.alloc, q.1 ∈ balVertList M₀ p) ∧
        (∀ x, (gather x t'.st.alloc).length = (gather x t.st.alloc).length +
          if ∃ i < m, x = j₁ + i ∨ x = M₀ - 1 - (j₁ + i) then
            let idx := if x ≤ p then 2 * (x - j₁) else 2 * (M₀ - 1 - x - j₁) + 1
            Arem.getD idx 0
          else 0) := by
  intro m
  induction m with
  | zero =>
    intro j₁ Arem t _ hjp hlen _ hcur hsum _ hsub
    rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
    refine ⟨t, by rw [hcur]; omega, by simpa using hsum, hsub, fun x => ?_⟩
    simp
  | succ q ih =>
    intro j₁ Arem t hj₁ hjp hlen hodd hcur hsum hS hsub
    have hex : ∃ a0 a1 rest, Arem = a0 :: a1 :: rest := by
      rcases Arem with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
      all_goals first | exact ⟨a0, a1, rest, rfl⟩ | (simp at hlen; try omega)
    rcases hex with ⟨a0, a1, rest, rfl⟩
    have hrest_pos : 1 ≤ rest.sum := by
      rcases rest with _ | ⟨a2, rt⟩
      · simp at hlen
      · have := hodd a2 (by simp); simp; omega
    have hm_j : j₁ ∈ balVertList M₀ p := by
      have h1 : balVert M₀ (2 * j₁ - 1) = j₁ := by
        unfold balVert
        have a0 : ¬ 2 * j₁ - 1 = 0 := by omega
        have a1 : ¬ 2 * j₁ - 1 = 1 := by omega
        have a2 : ¬ 2 * j₁ - 1 = 2 := by omega
        have am : (2 * j₁ - 1) % 2 = 1 := by omega
        simp only [a0, a1, a2, am, if_false, if_true]; omega
      rw [← h1]; exact balVert_mem_list (by omega)
    have hm_Mj : M₀ - 1 - j₁ ∈ balVertList M₀ p := by
      have h2 : balVert M₀ (2 * j₁) = M₀ - 1 - j₁ := by
        unfold balVert
        have b0 : ¬ 2 * j₁ = 0 := by omega
        have b1 : ¬ 2 * j₁ = 1 := by omega
        have b2 : ¬ 2 * j₁ = 2 := by omega
        have bm : ¬ (2 * j₁) % 2 = 1 := by omega
        simp only [b0, b1, b2, bm, if_false]; omega
      rw [← h2]; exact balVert_mem_list (by omega)
    have ha0 := hodd a0 (by simp)
    have ha1 := hodd a1 (by simp)
    have hsum' : t.len = a0 + a1 + rest.sum := by simpa [Nat.add_assoc] using hsum
    obtain ⟨t1, hc1, hl1, hS1, hsub1, hg1⟩ :=
      t.step_delta hsub hcur hm_j hS (M₀ - 1 - j₁) a0 1 (by omega) (Or.inr (by omega)) (by omega) (by omega)
    have hS1' : 2 * t1.a + t1.len - 1 = M₀ - 1 := by omega
    obtain ⟨t2, hc2, hl2, hS2, hsub2, hg2⟩ :=
      t1.step_delta hsub1 hc1 hm_Mj hS1' (j₁ + 1) a1 1 (by omega) (Or.inl (by omega)) (by omega) (by omega)
    have hS2' : 2 * t2.a + t2.len - 1 = M₀ := by omega
    obtain ⟨tf, hcf, hlf, hsubf, hgf⟩ :=
      ih (j₁ + 1) rest t2 (by omega) (by omega) (by simp at hlen; omega)
        (fun x hx => hodd x (by simp [hx])) hc2 (by omega) hS2' hsub2
    refine ⟨tf, hcf, ?_, hsubf, fun x => ?_⟩
    · rw [hlf]; simp [show 2 * (q + 1) = (2 * q) + 2 by omega]
    · rw [hgf x, hg2 x, hg1 x]
      by_cases hx0 : x = j₁
      · subst hx0
        have n1 : ¬ x = M₀ - 1 - x := by omega
        have hn : ¬ ∃ i < q, x = x + 1 + i ∨ x = M₀ - 1 - (x + 1 + i) := by
          intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
        have hp : ∃ i < q + 1, x = x + i ∨ x = M₀ - 1 - (x + i) := ⟨0, by omega, Or.inl (by omega)⟩
        have hle : x ≤ p := by omega
        simp only [n1, hn, hp, hle, if_false, if_true, Nat.sub_self,
          Nat.mul_zero, List.getD_cons_zero]
        omega
      · by_cases hx1 : x = M₀ - 1 - j₁
        · subst hx1
          have hn : ¬ ∃ i < q, M₀ - 1 - j₁ = j₁ + 1 + i ∨ M₀ - 1 - j₁ = M₀ - 1 - (j₁ + 1 + i) := by
            intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
          have hp : ∃ i < q + 1, M₀ - 1 - j₁ = j₁ + i ∨ M₀ - 1 - j₁ = M₀ - 1 - (j₁ + i) :=
            ⟨0, by omega, Or.inr (by omega)⟩
          have hgt : ¬ M₀ - 1 - j₁ ≤ p := by omega
          have hidx : 2 * (M₀ - 1 - (M₀ - 1 - j₁) - j₁) + 1 = 1 := by omega
          simp only [hx0, hn, hp, hgt, hidx, if_false, if_true,
            List.getD_cons_succ, List.getD_cons_zero]
          omega
        · simp only [hx0, hx1, if_false, Nat.add_zero]
          by_cases hrem : ∃ i < q, x = j₁ + 1 + i ∨ x = M₀ - 1 - (j₁ + 1 + i)
          · have hp : ∃ i < q + 1, x = j₁ + i ∨ x = M₀ - 1 - (j₁ + i) := by
              rcases hrem with ⟨i, hi, h⟩; refine ⟨i + 1, by omega, ?_⟩
              rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
            simp only [hrem, hp, if_true]
            rcases hrem with ⟨i, hi, h | h⟩
            · have hle : x ≤ p := by omega
              simp only [hle, if_true]
              have hs : 2 * (x - j₁) = 2 * (x - (j₁ + 1)) + 2 := by omega
              rw [hs]; simp
            · have hgt : ¬ x ≤ p := by omega
              simp only [hgt, if_false]
              have hs : 2 * (M₀ - 1 - x - j₁) + 1 = (2 * (M₀ - 1 - x - (j₁ + 1)) + 1) + 2 := by omega
              rw [hs]; simp
          · have hn : ¬ ∃ i < q + 1, x = j₁ + i ∨ x = M₀ - 1 - (j₁ + i) := by
              intro ⟨i, hi, h⟩
              have hi1 : 1 ≤ i := by
                by_contra hlt
                have h0 : i = 0 := by omega
                subst h0; rcases h with h | h <;> omega
              exact hrem ⟨i - 1, by omega, by rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega)⟩
            simp only [hrem, hn, if_false]

lemma filter_range'_lt_ge (a n b : ℕ) (h1 : a ≤ b) (h2 : b ≤ a + n) :
    (List.range' a n).filter (fun j => decide (j < b)) = List.range' a (b - a) ∧
    (List.range' a n).filter (fun j => decide (b ≤ j)) = List.range' b (a + n - b) := by
  have hsp := range'_succ_split a (b - a) (a + n - b)
  rw [show b - a + (a + n - b) = n by omega, show a + (b - a) = b by omega] at hsp
  rw [hsp, List.filter_append, List.filter_append]
  have f1 : (List.range' a (b - a)).filter (fun j => decide (j < b)) = List.range' a (b - a) := by
    rw [List.filter_eq_self]; intro j hj; simp only [List.mem_range'] at hj; simp; omega
  have f2 : (List.range' b (a + n - b)).filter (fun j => decide (j < b)) = [] := by
    rw [List.filter_eq_nil_iff]; intro j hj; simp only [List.mem_range'] at hj; simp; omega
  have f3 : (List.range' a (b - a)).filter (fun j => decide (b ≤ j)) = [] := by
    rw [List.filter_eq_nil_iff]; intro j hj; simp only [List.mem_range'] at hj; simp; omega
  have f4 : (List.range' b (a + n - b)).filter (fun j => decide (b ≤ j)) = List.range' b (a + n - b) := by
    rw [List.filter_eq_self]; intro j hj; simp only [List.mem_range'] at hj; simp; omega
  rw [f1, f2, f3, f4]; simp

lemma getD_eq_getElem_nat (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

lemma map_pairs_eq_list {M₀ a m : ℕ} {L : List ℕ} {g : ℕ → ℕ}
    (hlen : L.length = 2 * m)
    (h0 : ∀ i (hi : i < m), g (a + i) = L[2 * i]'(by omega))
    (h1 : ∀ i (hi : i < m), g (M₀ - 1 - (a + i)) = L[2 * i + 1]'(by omega)) :
    ((List.range' a m).flatMap (fun j => [j, M₀ - 1 - j])).map g = L := by
  induction m generalizing a L with
  | zero =>
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; rfl
  | succ q ih =>
    rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · rw [List.range'_succ, List.flatMap_cons, List.map_append]
      have hx : g a = x := by simpa using h0 0 (by omega)
      have hy : g (M₀ - 1 - a) = y := by simpa using h1 0 (by omega)
      simp only [List.map_cons, List.map_nil, hx, hy, List.cons_append, List.nil_append,
        List.cons.injEq, true_and]
      apply ih (a := a + 1) (L := rest) (by simp at hlen; omega)
      · intro i hi
        have := h0 (i + 1) (by omega)
        simpa [show a + (i + 1) = a + 1 + i by omega, show 2 * (i + 1) = 2 * i + 2 by omega] using this
      · intro i hi
        have := h1 (i + 1) (by omega)
        simpa [show a + (i + 1) = a + 1 + i by omega, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega] using this

lemma bal1_eval_A {M₀ p k r a0 a1 b0 b1 b2 b3 b4 : ℕ} {Arest Brest : List ℕ} {g : ℕ → ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hp : p = 2 * r + k) (hM : 2 * p + 3 ≤ M₀)
    (hlenA : Arest.length = 2 * (k - 1) + 1)
    (hcnt : ∀ x, g x =
      (if x = 1 then 1 else 0) + (if x = M₀ then b2 else 0) +
      (if x = 3 then b3 else 0) + (if x = M₀ - 2 then b1 else 0) +
      (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 3 then a1 else 0) +
      (if x = 2 then a0 else 0) + (if x = M₀ - 4 then b4 else 0) +
      (if ∃ i < 2 * (r - 1), x = 4 + i ∨ x = M₀ - 1 - (4 + i) then
        Brest.getD (if x ≤ p then 2 * (x - 4) else 2 * (M₀ - 1 - x - 4) + 1) 0 else 0) +
      (if ∃ i < k - 1, x = 2 * r + 2 + i ∨ x = M₀ - 1 - (2 * r + 2 + i) then
        Arest.getD (if x ≤ p then 2 * (x - (2 * r + 2)) else 2 * (M₀ - 1 - x - (2 * r + 2)) + 1) 0 else 0) +
      (if x = p + 1 then Arest[2 * (k - 1)]'(by omega) else 0)) :
    let isR0 : ℕ → Bool := fun j => decide (j = 2 ∨ 2 * r + 2 ≤ j)
    (((List.range' 2 (p - 1)).filter isR0).flatMap (fun j => [j, M₀ - 1 - j]) ++ [p + 1]).map g =
      a0 :: a1 :: Arest := by
  intro isR0
  have hfiltA : (List.range' 2 (p - 1)).filter isR0 = 2 :: List.range' (2 * r + 2) (k - 1) := by
    rw [show p - 1 = (p - 2) + 1 by omega, List.range'_succ, List.filter_cons]
    have h2 : isR0 2 = true := by simp [isR0]
    rw [if_pos h2]; congr 1
    have hsp := (filter_range'_lt_ge 3 (p - 2) (2 * r + 2) (by omega) (by omega)).2
    have hcongr : (List.range' 3 (p - 2)).filter isR0 =
        (List.range' 3 (p - 2)).filter (fun j => decide (2 * r + 2 ≤ j)) := by
      apply List.filter_congr; intro j hj; simp only [List.mem_range'] at hj
      simp only [isR0, show j ≠ 2 by omega, false_or]
    rw [hcongr, hsp, show 3 + (p - 2) - (2 * r + 2) = k - 1 by omega]
  rw [hfiltA, List.flatMap_cons, List.append_assoc, List.map_append, List.map_append]
  have hhead : ([2, M₀ - 1 - 2] : List ℕ).map g = [a0, a1] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor
    · rw [hcnt 2]
      have nb : ¬ ∃ i < 2 * (r - 1), 2 = 4 + i ∨ 2 = M₀ - 1 - (4 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have na : ¬ ∃ i < k - 1, 2 = 2 * r + 2 + i ∨ 2 = M₀ - 1 - (2 * r + 2 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have e1 : (2 : ℕ) ≠ 1 := by omega
      have e2 : (2 : ℕ) ≠ M₀ := by omega
      have e3 : (2 : ℕ) ≠ 3 := by omega
      have e4 : (2 : ℕ) ≠ M₀ - 2 := by omega
      have e5 : (2 : ℕ) ≠ M₀ - 3 := by omega
      have e6 : (2 : ℕ) ≠ M₀ - 4 := by omega
      have e7 : (2 : ℕ) ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, nb, na, if_false, if_true]; omega
    · rw [show M₀ - 1 - 2 = M₀ - 3 by omega, hcnt (M₀ - 3)]
      have nb : ¬ ∃ i < 2 * (r - 1), M₀ - 3 = 4 + i ∨ M₀ - 3 = M₀ - 1 - (4 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have na : ¬ ∃ i < k - 1, M₀ - 3 = 2 * r + 2 + i ∨ M₀ - 3 = M₀ - 1 - (2 * r + 2 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have e1 : M₀ - 3 ≠ 1 := by omega
      have e2 : M₀ - 3 ≠ M₀ := by omega
      have e3 : M₀ - 3 ≠ 3 := by omega
      have e4 : M₀ - 3 ≠ M₀ - 2 := by omega
      have e5 : M₀ - 3 ≠ 2 := by omega
      have e6 : M₀ - 3 ≠ M₀ - 4 := by omega
      have e7 : M₀ - 3 ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, nb, na, if_false, if_true]; omega
  have hlast : ([p + 1] : List ℕ).map g = [Arest[2 * (k - 1)]'(by omega)] := by
    simp only [List.map_singleton, List.cons.injEq, and_true]
    rw [hcnt (p + 1)]
    have nb : ¬ ∃ i < 2 * (r - 1), p + 1 = 4 + i ∨ p + 1 = M₀ - 1 - (4 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
    have na : ¬ ∃ i < k - 1, p + 1 = 2 * r + 2 + i ∨ p + 1 = M₀ - 1 - (2 * r + 2 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
    have e1 : p + 1 ≠ 1 := by omega
    have e2 : p + 1 ≠ M₀ := by omega
    have e3 : p + 1 ≠ 3 := by omega
    have e4 : p + 1 ≠ M₀ - 2 := by omega
    have e5 : p + 1 ≠ M₀ - 3 := by omega
    have e6 : p + 1 ≠ 2 := by omega
    have e7 : p + 1 ≠ M₀ - 4 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, nb, na, if_false, if_true]; omega
  have hmid : ((List.range' (2 * r + 2) (k - 1)).flatMap (fun j => [j, M₀ - 1 - j])).map g =
      Arest.take (2 * (k - 1)) := by
    apply map_pairs_eq_list (by rw [List.length_take]; omega)
    · intro i hi
      rw [hcnt (2 * r + 2 + i)]
      have nb : ¬ ∃ j < 2 * (r - 1), 2 * r + 2 + i = 4 + j ∨ 2 * r + 2 + i = M₀ - 1 - (4 + j) := by
        intro ⟨j, hj, h⟩; rcases h with h | h <;> omega
      have na : ∃ j < k - 1, 2 * r + 2 + i = 2 * r + 2 + j ∨ 2 * r + 2 + i = M₀ - 1 - (2 * r + 2 + j) :=
        ⟨i, hi, Or.inl rfl⟩
      have hle : 2 * r + 2 + i ≤ p := by omega
      have e1 : 2 * r + 2 + i ≠ 1 := by omega
      have e2 : 2 * r + 2 + i ≠ M₀ := by omega
      have e3 : 2 * r + 2 + i ≠ 3 := by omega
      have e4 : 2 * r + 2 + i ≠ M₀ - 2 := by omega
      have e5 : 2 * r + 2 + i ≠ M₀ - 3 := by omega
      have e6 : 2 * r + 2 + i ≠ 2 := by omega
      have e7 : 2 * r + 2 + i ≠ M₀ - 4 := by omega
      have e8 : 2 * r + 2 + i ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, nb, na, hle, if_false, if_true,
        Nat.add_sub_cancel_left]
      rw [getD_eq_getElem_nat _ _ (by omega), List.getElem_take]; omega
    · intro i hi
      rw [hcnt (M₀ - 1 - (2 * r + 2 + i))]
      have nb : ¬ ∃ j < 2 * (r - 1), M₀ - 1 - (2 * r + 2 + i) = 4 + j ∨ M₀ - 1 - (2 * r + 2 + i) = M₀ - 1 - (4 + j) := by
        intro ⟨j, hj, h⟩; rcases h with h | h <;> omega
      have na : ∃ j < k - 1, M₀ - 1 - (2 * r + 2 + i) = 2 * r + 2 + j ∨ M₀ - 1 - (2 * r + 2 + i) = M₀ - 1 - (2 * r + 2 + j) :=
        ⟨i, hi, Or.inr rfl⟩
      have hgt : ¬ M₀ - 1 - (2 * r + 2 + i) ≤ p := by omega
      have e1 : M₀ - 1 - (2 * r + 2 + i) ≠ 1 := by omega
      have e2 : M₀ - 1 - (2 * r + 2 + i) ≠ M₀ := by omega
      have e3 : M₀ - 1 - (2 * r + 2 + i) ≠ 3 := by omega
      have e4 : M₀ - 1 - (2 * r + 2 + i) ≠ M₀ - 2 := by omega
      have e5 : M₀ - 1 - (2 * r + 2 + i) ≠ M₀ - 3 := by omega
      have e6 : M₀ - 1 - (2 * r + 2 + i) ≠ 2 := by omega
      have e7 : M₀ - 1 - (2 * r + 2 + i) ≠ M₀ - 4 := by omega
      have e8 : M₀ - 1 - (2 * r + 2 + i) ≠ p + 1 := by omega
      have hidx : 2 * (M₀ - 1 - (M₀ - 1 - (2 * r + 2 + i)) - (2 * r + 2)) + 1 = 2 * i + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, nb, na, hgt, hidx, if_false, if_true]
      rw [getD_eq_getElem_nat _ _ (by omega), List.getElem_take]; omega
  rw [hhead, hmid, hlast]
  have hArest_eq : Arest.take (2 * (k - 1)) ++ [Arest[2 * (k - 1)]'(by omega)] = Arest := by
    have hsp := List.take_append_drop (2 * (k - 1)) Arest
    have hdr : Arest.drop (2 * (k - 1)) = [Arest[2 * (k - 1)]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    rw [← hdr, hsp]
  simp [hArest_eq]

lemma bal1_eval_B {M₀ p k r a0 a1 b0 b1 b2 b3 b4 : ℕ} {Arest Brest : List ℕ} {g : ℕ → ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hp : p = 2 * r + k) (hM : 2 * p + 3 ≤ M₀)
    (hb0 : 2 ≤ b0) (hlenA : Arest.length = 2 * (k - 1) + 1) (hlenB : Brest.length = 4 * (r - 1))
    (hcnt : ∀ x, g x =
      (if x = 1 then 1 else 0) + (if x = M₀ then b2 else 0) +
      (if x = 3 then b3 else 0) + (if x = M₀ - 2 then b1 else 0) +
      (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 3 then a1 else 0) +
      (if x = 2 then a0 else 0) + (if x = M₀ - 4 then b4 else 0) +
      (if ∃ i < 2 * (r - 1), x = 4 + i ∨ x = M₀ - 1 - (4 + i) then
        Brest.getD (if x ≤ p then 2 * (x - 4) else 2 * (M₀ - 1 - x - 4) + 1) 0 else 0) +
      (if ∃ i < k - 1, x = 2 * r + 2 + i ∨ x = M₀ - 1 - (2 * r + 2 + i) then
        Arest.getD (if x ≤ p then 2 * (x - (2 * r + 2)) else 2 * (M₀ - 1 - x - (2 * r + 2)) + 1) 0 else 0) +
      (if x = p + 1 then Arest[2 * (k - 1)]'(by omega) else 0)) :
    let isR0 : ℕ → Bool := fun j => decide (j = 2 ∨ 2 * r + 2 ≤ j)
    ([1, M₀ - 2, M₀] ++
      ((List.range' 2 (p - 1)).filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j])).map g =
      b0 :: b1 :: b2 :: b3 :: b4 :: Brest := by
  intro isR0
  have hfiltB : (List.range' 2 (p - 1)).filter (fun j => !isR0 j) = 3 :: List.range' 4 (2 * (r - 1)) := by
    rw [show p - 1 = (p - 2) + 1 by omega, List.range'_succ, List.filter_cons]
    have h2 : (!isR0 2) = false := by simp [isR0]
    rw [h2]; simp only [Bool.false_eq_true, if_false]
    have hsp := (filter_range'_lt_ge 3 (p - 2) (2 * r + 2) (by omega) (by omega)).1
    have hcongr : (List.range' 3 (p - 2)).filter (fun j => !isR0 j) =
        (List.range' 3 (p - 2)).filter (fun j => decide (j < 2 * r + 2)) := by
      apply List.filter_congr; intro j hj; simp only [List.mem_range'] at hj
      simp only [isR0, show j ≠ 2 by omega, false_or]
      by_cases hle : 2 * r + 2 ≤ j
      · have hlt : ¬ j < 2 * r + 2 := by omega
        simp [hle, hlt]
      · have hlt : j < 2 * r + 2 := by omega
        simp [hle, hlt]
    rw [hcongr, hsp, show 2 * r + 2 - 3 = 2 * (r - 1) + 1 by omega, List.range'_succ]
  rw [hfiltB, List.flatMap_cons, ← List.append_assoc, List.map_append]
  have hhead : ([1, M₀ - 2, M₀] ++ [3, M₀ - 1 - 3]).map g = [b0, b1, b2, b3, b4] := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hcnt 1]
      have nb : ¬ ∃ i < 2 * (r - 1), 1 = 4 + i ∨ 1 = M₀ - 1 - (4 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have na : ¬ ∃ i < k - 1, 1 = 2 * r + 2 + i ∨ 1 = M₀ - 1 - (2 * r + 2 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have e1 : (1 : ℕ) ≠ M₀ := by omega
      have e2 : (1 : ℕ) ≠ 3 := by omega
      have e3 : (1 : ℕ) ≠ M₀ - 2 := by omega
      have e4 : (1 : ℕ) ≠ M₀ - 3 := by omega
      have e5 : (1 : ℕ) ≠ 2 := by omega
      have e6 : (1 : ℕ) ≠ M₀ - 4 := by omega
      have e7 : (1 : ℕ) ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, nb, na, if_false, if_true]; omega
    · rw [hcnt (M₀ - 2)]
      have nb : ¬ ∃ i < 2 * (r - 1), M₀ - 2 = 4 + i ∨ M₀ - 2 = M₀ - 1 - (4 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have na : ¬ ∃ i < k - 1, M₀ - 2 = 2 * r + 2 + i ∨ M₀ - 2 = M₀ - 1 - (2 * r + 2 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have e1 : M₀ - 2 ≠ 1 := by omega
      have e2 : M₀ - 2 ≠ M₀ := by omega
      have e3 : M₀ - 2 ≠ 3 := by omega
      have e4 : M₀ - 2 ≠ M₀ - 3 := by omega
      have e5 : M₀ - 2 ≠ 2 := by omega
      have e6 : M₀ - 2 ≠ M₀ - 4 := by omega
      have e7 : M₀ - 2 ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, nb, na, if_false, if_true]; omega
    · rw [hcnt M₀]
      have nb : ¬ ∃ i < 2 * (r - 1), M₀ = 4 + i ∨ M₀ = M₀ - 1 - (4 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have na : ¬ ∃ i < k - 1, M₀ = 2 * r + 2 + i ∨ M₀ = M₀ - 1 - (2 * r + 2 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have e1 : M₀ ≠ 1 := by omega
      have e2 : M₀ ≠ 3 := by omega
      have e3 : M₀ ≠ M₀ - 2 := by omega
      have e4 : M₀ ≠ M₀ - 3 := by omega
      have e5 : M₀ ≠ 2 := by omega
      have e6 : M₀ ≠ M₀ - 4 := by omega
      have e7 : M₀ ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, nb, na, if_false, if_true]; omega
    · rw [hcnt 3]
      have nb : ¬ ∃ i < 2 * (r - 1), 3 = 4 + i ∨ 3 = M₀ - 1 - (4 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have na : ¬ ∃ i < k - 1, 3 = 2 * r + 2 + i ∨ 3 = M₀ - 1 - (2 * r + 2 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have e1 : (3 : ℕ) ≠ 1 := by omega
      have e2 : (3 : ℕ) ≠ M₀ := by omega
      have e3 : (3 : ℕ) ≠ M₀ - 2 := by omega
      have e4 : (3 : ℕ) ≠ M₀ - 3 := by omega
      have e5 : (3 : ℕ) ≠ 2 := by omega
      have e6 : (3 : ℕ) ≠ M₀ - 4 := by omega
      have e7 : (3 : ℕ) ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, nb, na, if_false, if_true]; omega
    · rw [show M₀ - 1 - 3 = M₀ - 4 by omega, hcnt (M₀ - 4)]
      have nb : ¬ ∃ i < 2 * (r - 1), M₀ - 4 = 4 + i ∨ M₀ - 4 = M₀ - 1 - (4 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have na : ¬ ∃ i < k - 1, M₀ - 4 = 2 * r + 2 + i ∨ M₀ - 4 = M₀ - 1 - (2 * r + 2 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
      have e1 : M₀ - 4 ≠ 1 := by omega
      have e2 : M₀ - 4 ≠ M₀ := by omega
      have e3 : M₀ - 4 ≠ 3 := by omega
      have e4 : M₀ - 4 ≠ M₀ - 2 := by omega
      have e5 : M₀ - 4 ≠ M₀ - 3 := by omega
      have e6 : M₀ - 4 ≠ 2 := by omega
      have e7 : M₀ - 4 ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, nb, na, if_false, if_true]; omega
  have htail : ((List.range' 4 (2 * (r - 1))).flatMap (fun j => [j, M₀ - 1 - j])).map g = Brest := by
    apply map_pairs_eq_list (by omega)
    · intro i hi
      rw [hcnt (4 + i)]
      have nb : ∃ j < 2 * (r - 1), 4 + i = 4 + j ∨ 4 + i = M₀ - 1 - (4 + j) := ⟨i, hi, Or.inl rfl⟩
      have na : ¬ ∃ j < k - 1, 4 + i = 2 * r + 2 + j ∨ 4 + i = M₀ - 1 - (2 * r + 2 + j) := by
        intro ⟨j, hj, h⟩; rcases h with h | h <;> omega
      have hle : 4 + i ≤ p := by omega
      have e1 : 4 + i ≠ 1 := by omega
      have e2 : 4 + i ≠ M₀ := by omega
      have e3 : 4 + i ≠ 3 := by omega
      have e4 : 4 + i ≠ M₀ - 2 := by omega
      have e5 : 4 + i ≠ M₀ - 3 := by omega
      have e6 : 4 + i ≠ 2 := by omega
      have e7 : 4 + i ≠ M₀ - 4 := by omega
      have e8 : 4 + i ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, nb, na, hle, if_false, if_true,
        Nat.add_sub_cancel_left]
      rw [getD_eq_getElem_nat _ _ (by omega)]; omega
    · intro i hi
      rw [hcnt (M₀ - 1 - (4 + i))]
      have nb : ∃ j < 2 * (r - 1), M₀ - 1 - (4 + i) = 4 + j ∨ M₀ - 1 - (4 + i) = M₀ - 1 - (4 + j) :=
        ⟨i, hi, Or.inr rfl⟩
      have na : ¬ ∃ j < k - 1, M₀ - 1 - (4 + i) = 2 * r + 2 + j ∨ M₀ - 1 - (4 + i) = M₀ - 1 - (2 * r + 2 + j) := by
        intro ⟨j, hj, h⟩; rcases h with h | h <;> omega
      have hgt : ¬ M₀ - 1 - (4 + i) ≤ p := by omega
      have e1 : M₀ - 1 - (4 + i) ≠ 1 := by omega
      have e2 : M₀ - 1 - (4 + i) ≠ M₀ := by omega
      have e3 : M₀ - 1 - (4 + i) ≠ 3 := by omega
      have e4 : M₀ - 1 - (4 + i) ≠ M₀ - 2 := by omega
      have e5 : M₀ - 1 - (4 + i) ≠ M₀ - 3 := by omega
      have e6 : M₀ - 1 - (4 + i) ≠ 2 := by omega
      have e7 : M₀ - 1 - (4 + i) ≠ M₀ - 4 := by omega
      have e8 : M₀ - 1 - (4 + i) ≠ p + 1 := by omega
      have hidx : 2 * (M₀ - 1 - (M₀ - 1 - (4 + i)) - 4) + 1 = 2 * i + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, nb, na, hgt, hidx, if_false, if_true]
      rw [getD_eq_getElem_nat _ _ (by omega)]; omega
  rw [hhead, htail]; rfl

lemma diam5_balanced_case1 {A B₀ : List ℕ} {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hlenA : A.length = 2 * k + 1) (hlenB : B₀.length = 4 * r + 1)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hev : ∀ x ∈ B₀, 2 ≤ x ∧ x % 2 = 0) :
    ∃ d : D5 A B₀, d.r₁ = 0 := by
  have hexA : ∃ a0 a1 Arest, A = a0 :: a1 :: Arest := by
    rcases A with _ | ⟨a0, _ | ⟨a1, Arest⟩⟩
    all_goals first | exact ⟨a0, a1, Arest, rfl⟩ | (simp at hlenA; try omega)
  have hexB : ∃ b0 b1 b2 b3 b4 Brest, B₀ = b0 :: b1 :: b2 :: b3 :: b4 :: Brest := by
    rcases B₀ with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, Brest⟩⟩⟩⟩⟩
    all_goals first | exact ⟨b0, b1, b2, b3, b4, Brest, rfl⟩ | (simp at hlenB; try omega)
  rcases hexA with ⟨a0, a1, Arest, rfl⟩
  rcases hexB with ⟨b0, b1, b2, b3, b4, Brest, rfl⟩
  have ha0 : a0 % 2 = 1 := hodd a0 (by simp)
  have ha1 : a1 % 2 = 1 := hodd a1 (by simp)
  have hb0 : 2 ≤ b0 ∧ b0 % 2 = 0 := hev b0 (by simp)
  have hb1 : 2 ≤ b1 ∧ b1 % 2 = 0 := hev b1 (by simp)
  have hb2 : 2 ≤ b2 ∧ b2 % 2 = 0 := hev b2 (by simp)
  have hb3 : 2 ≤ b3 ∧ b3 % 2 = 0 := hev b3 (by simp)
  have hb4 : 2 ≤ b4 ∧ b4 % 2 = 0 := hev b4 (by simp)
  have hArest_pos : 1 ≤ Arest.sum := by
    rcases Arest with _ | ⟨a2, rt⟩
    · simp at hlenA
    · have := hodd a2 (by simp); simp; omega
  let p := 2 * r + k
  let len := (a0 :: a1 :: Arest).sum + (b0 :: b1 :: b2 :: b3 :: b4 :: Brest).sum
  let M₀ := 2 * p + 3 + len
  have hlen_eq : len = a0 + a1 + Arest.sum + (b0 + b1 + b2 + b3 + b4 + Brest.sum) := by
    simp [len]; omega
  have hM : 2 * p + 3 ≤ M₀ := by omega
  have hM10 : 10 ≤ M₀ := by omega
  let vs := balVertList M₀ p
  have hm : ∀ i < 2 * p + 2, balVert M₀ i ∈ vs := fun i hi => balVert_mem_list hi
  have hm1 : 1 ∈ vs := hm 0 (by omega)
  have hmM2 : M₀ - 2 ∈ vs := hm 1 (by omega)
  have hmM : M₀ ∈ vs := hm 2 (by omega)
  have hm2 : 2 ∈ vs := by simpa [balVert] using hm 3 (by omega)
  have hmM3 : M₀ - 3 ∈ vs := by
    have h4 : balVert M₀ 4 = M₀ - 3 := by unfold balVert; simp; omega
    rw [← h4]; exact hm 4 (by omega)
  have hm3 : 3 ∈ vs := by simpa [balVert] using hm 5 (by omega)
  have hmM4 : M₀ - 4 ∈ vs := by
    have h6 : balVert M₀ 6 = M₀ - 4 := by unfold balVert; simp; omega
    rw [← h6]; exact hm 6 (by omega)
  let t0 : T1State (p + 2) len 1 := T1State.init (p + 2) len 1 (by omega)
  have ht0len : t0.len = len := rfl
  have hsub0 : ∀ q ∈ t0.st.alloc, q.1 ∈ vs := by simp [t0, T1State.init, WalkState.init]
  obtain ⟨t4, hc4, hl4, hS4, hsub4, hg4⟩ :=
    walk_bal1_first4 t0 hsub0 M₀ b1 b2 b3 hM10 rfl (by dsimp [t0, T1State.init]; omega)
      (by omega) hb1 hb2 hb3 hm1 hmM hm3 hmM2
  obtain ⟨t8, hc8, hl8, hS8, hsub8, hg8⟩ :=
    walk_bal1_last4 t4 hsub4 M₀ b0 b4 a0 a1 hM10 hc4 hS4 (by omega)
      hb0 hb4 ha0 ha1 hm1 hmM3 hm2 hmM4
  obtain ⟨tb, hcb, hlb, hSb, hsubb, hgb⟩ :=
    walk_bal_b4_loop hM (r - 1) 4 Brest t8 (by omega) (by omega) (by simp at hlenB; omega)
      (fun x hx => hev x (by simp [hx])) hc8 (by omega) hS8 hsub8
  obtain ⟨tf, hcf, hlf, hsubf, hgf⟩ :=
    walk_bal_odd_tail hM (k - 1) (2 * r + 2) Arest tb (by omega) (by omega) (by simp at hlenA; omega)
      (fun x hx => hodd x (by simp [hx])) (by rw [hcb]; omega) (by omega) hSb hsubb
  have hsubF : ∀ q ∈ tf.st.finish, q.1 ∈ vs := by
    intro q hq
    simp only [WalkState.finish, List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact hsubf q h
    · rw [hcf]
      have hlast : balVert M₀ (2 * p + 1) = p + 1 := by
        unfold balVert
        have n0 : ¬ 2 * p + 1 = 0 := by omega
        have n1 : ¬ 2 * p + 1 = 1 := by omega
        have n2 : ¬ 2 * p + 1 = 2 := by omega
        have mo : (2 * p + 1) % 2 = 1 := by omega
        simp only [n0, n1, n2, mo, if_false, if_true]; omega
      rw [← hlast]; exact hm (2 * p + 1) (by omega)
  let isR0 : ℕ → Bool := fun j => decide (j = 2 ∨ 2 * r + 2 ≤ j)
  obtain ⟨d, hd⟩ := finishBalToD5R1Zero (p := p) (len := len) (by omega) isR0 tf.st hsubF
  have hrem_len : tf.st.rem.length = Arest[2 * (k - 1)]'(by simp at hlenA; omega) := by
    rw [tf.hrem, List.length_range', hlf]
  have hcnt : ∀ x, (gather x tf.st.finish).length =
      (if x = 1 then 1 else 0) + (if x = M₀ then b2 else 0) +
      (if x = 3 then b3 else 0) + (if x = M₀ - 2 then b1 else 0) +
      (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 3 then a1 else 0) +
      (if x = 2 then a0 else 0) + (if x = M₀ - 4 then b4 else 0) +
      (if ∃ i < 2 * (r - 1), x = 4 + i ∨ x = M₀ - 1 - (4 + i) then
        Brest.getD (if x ≤ p then 2 * (x - 4) else 2 * (M₀ - 1 - x - 4) + 1) 0 else 0) +
      (if ∃ i < k - 1, x = 2 * r + 2 + i ∨ x = M₀ - 1 - (2 * r + 2 + i) then
        Arest.getD (if x ≤ p then 2 * (x - (2 * r + 2)) else 2 * (M₀ - 1 - x - (2 * r + 2)) + 1) 0 else 0) +
      (if x = p + 1 then Arest[2 * (k - 1)]'(by simp at hlenA; omega) else 0) := by
    intro x
    have hfin : (gather x tf.st.finish).length =
        (gather x tf.st.alloc).length + if x = p + 1 then Arest[2 * (k - 1)]'(by simp at hlenA; omega) else 0 := by
      dsimp [WalkState.finish]
      rw [gather_append, List.length_append]
      by_cases hxp : x = p + 1
      · subst hxp; rw [← hcf, gather_singleton_eq, hrem_len, if_pos rfl]
      · have hne : tf.st.cur ≠ x := by rw [hcf]; exact Ne.symm hxp
        rw [gather_singleton_ne hne, List.length_nil, if_neg hxp]
    rw [hfin, hgf x, hgb x, hg8 x, hg4 x]
    have hbase : (gather x t0.st.alloc).length = 0 := by simp [t0, T1State.init, WalkState.init, gather]
    rw [hbase, Nat.zero_add]
  have hlenA_eq := bal1_eval_A (g := fun v => (gather v tf.st.finish).length)
    hk hr rfl hM (by simp at hlenA; omega) hcnt
  have hlenB_eq := bal1_eval_B (g := fun v => (gather v tf.st.finish).length)
    hk hr rfl hM hb0.1 (by simp at hlenA; omega) (by simp at hlenB; omega) hcnt
  refine ⟨d.perm (Perm.of_eq hlenA_eq) (Perm.of_eq hlenB_eq), hd⟩

lemma bal2_eval_A {M₀ p k r b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ} {A Brest : List ℕ} {g : ℕ → ℕ}
    (hr : 2 ≤ r) (hp : p = 2 * r + k) (hM : 2 * p + 3 ≤ M₀)
    (hlenA : A.length = 2 * k + 1)
    (hcnt : ∀ x, g x =
      (if x = 1 then 1 else 0) + (if x = M₀ - 2 then 1 else 0) +
      (if x = 2 then b3 else 0) + (if x = M₀ then b2 else 0) +
      (if x = 4 then b7 else 0) + (if x = M₀ - 2 then b1 - 1 else 0) +
      (if x = 3 then 1 else 0) + (if x = M₀ - 3 then b4 else 0) +
      (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 4 then b6 else 0) +
      (if x = 3 then b5 - 1 else 0) + (if x = M₀ - 5 then b8 else 0) +
      (if ∃ i < 2 * (r - 2), x = 5 + i ∨ x = M₀ - 1 - (5 + i) then
        Brest.getD (if x ≤ p then 2 * (x - 5) else 2 * (M₀ - 1 - x - 5) + 1) 0 else 0) +
      (if ∃ i < k, x = 2 * r + 1 + i ∨ x = M₀ - 1 - (2 * r + 1 + i) then
        A.getD (if x ≤ p then 2 * (x - (2 * r + 1)) else 2 * (M₀ - 1 - x - (2 * r + 1)) + 1) 0 else 0) +
      (if x = p + 1 then A[2 * k]'(by omega) else 0)) :
    let isR0 : ℕ → Bool := fun j => decide (2 * r + 1 ≤ j)
    (((List.range' 2 (p - 1)).filter isR0).flatMap (fun j => [j, M₀ - 1 - j]) ++ [p + 1]).map g = A := by
  intro isR0
  have hfiltA : (List.range' 2 (p - 1)).filter isR0 = List.range' (2 * r + 1) k := by
    have hsp := (filter_range'_lt_ge 2 (p - 1) (2 * r + 1) (by omega) (by omega)).2
    simpa [isR0, show 2 + (p - 1) - (2 * r + 1) = k by omega] using hsp
  rw [hfiltA, List.map_append]
  have hlast : ([p + 1] : List ℕ).map g = [A[2 * k]'(by omega)] := by
    simp only [List.map_singleton, List.cons.injEq, and_true]
    rw [hcnt (p + 1)]
    have nb : ¬ ∃ i < 2 * (r - 2), p + 1 = 5 + i ∨ p + 1 = M₀ - 1 - (5 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
    have na : ¬ ∃ i < k, p + 1 = 2 * r + 1 + i ∨ p + 1 = M₀ - 1 - (2 * r + 1 + i) := by intro ⟨i, hi, h⟩; rcases h with h | h <;> omega
    have e1 : p + 1 ≠ 1 := by omega
    have e2 : p + 1 ≠ M₀ - 2 := by omega
    have e3 : p + 1 ≠ 2 := by omega
    have e4 : p + 1 ≠ M₀ := by omega
    have e5 : p + 1 ≠ 4 := by omega
    have e6 : p + 1 ≠ 3 := by omega
    have e7 : p + 1 ≠ M₀ - 3 := by omega
    have e8 : p + 1 ≠ M₀ - 4 := by omega
    have e9 : p + 1 ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, nb, na, if_false, if_true]; omega
  have hmid : ((List.range' (2 * r + 1) k).flatMap (fun j => [j, M₀ - 1 - j])).map g = A.take (2 * k) := by
    apply map_pairs_eq_list (by rw [List.length_take]; omega)
    · intro i hi
      rw [hcnt (2 * r + 1 + i)]
      have nb : ¬ ∃ j < 2 * (r - 2), 2 * r + 1 + i = 5 + j ∨ 2 * r + 1 + i = M₀ - 1 - (5 + j) := by
        intro ⟨j, hj, h⟩; rcases h with h | h <;> omega
      have na : ∃ j < k, 2 * r + 1 + i = 2 * r + 1 + j ∨ 2 * r + 1 + i = M₀ - 1 - (2 * r + 1 + j) :=
        ⟨i, hi, Or.inl rfl⟩
      have hle : 2 * r + 1 + i ≤ p := by omega
      have e1 : 2 * r + 1 + i ≠ 1 := by omega
      have e2 : 2 * r + 1 + i ≠ M₀ - 2 := by omega
      have e3 : 2 * r + 1 + i ≠ 2 := by omega
      have e4 : 2 * r + 1 + i ≠ M₀ := by omega
      have e5 : 2 * r + 1 + i ≠ 4 := by omega
      have e6 : 2 * r + 1 + i ≠ 3 := by omega
      have e7 : 2 * r + 1 + i ≠ M₀ - 3 := by omega
      have e8 : 2 * r + 1 + i ≠ M₀ - 4 := by omega
      have e9 : 2 * r + 1 + i ≠ M₀ - 5 := by omega
      have e10 : 2 * r + 1 + i ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, nb, na, hle, if_false, if_true,
        Nat.add_sub_cancel_left]
      rw [getD_eq_getElem_nat _ _ (by omega), List.getElem_take]; omega
    · intro i hi
      rw [hcnt (M₀ - 1 - (2 * r + 1 + i))]
      have nb : ¬ ∃ j < 2 * (r - 2), M₀ - 1 - (2 * r + 1 + i) = 5 + j ∨ M₀ - 1 - (2 * r + 1 + i) = M₀ - 1 - (5 + j) := by
        intro ⟨j, hj, h⟩; rcases h with h | h <;> omega
      have na : ∃ j < k, M₀ - 1 - (2 * r + 1 + i) = 2 * r + 1 + j ∨ M₀ - 1 - (2 * r + 1 + i) = M₀ - 1 - (2 * r + 1 + j) :=
        ⟨i, hi, Or.inr rfl⟩
      have hgt : ¬ M₀ - 1 - (2 * r + 1 + i) ≤ p := by omega
      have e1 : M₀ - 1 - (2 * r + 1 + i) ≠ 1 := by omega
      have e2 : M₀ - 1 - (2 * r + 1 + i) ≠ M₀ - 2 := by omega
      have e3 : M₀ - 1 - (2 * r + 1 + i) ≠ 2 := by omega
      have e4 : M₀ - 1 - (2 * r + 1 + i) ≠ M₀ := by omega
      have e5 : M₀ - 1 - (2 * r + 1 + i) ≠ 4 := by omega
      have e6 : M₀ - 1 - (2 * r + 1 + i) ≠ 3 := by omega
      have e7 : M₀ - 1 - (2 * r + 1 + i) ≠ M₀ - 3 := by omega
      have e8 : M₀ - 1 - (2 * r + 1 + i) ≠ M₀ - 4 := by omega
      have e9 : M₀ - 1 - (2 * r + 1 + i) ≠ M₀ - 5 := by omega
      have e10 : M₀ - 1 - (2 * r + 1 + i) ≠ p + 1 := by omega
      have hidx : 2 * (M₀ - 1 - (M₀ - 1 - (2 * r + 1 + i)) - (2 * r + 1)) + 1 = 2 * i + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, nb, na, hgt, hidx, if_false, if_true]
      rw [getD_eq_getElem_nat _ _ (by omega), List.getElem_take]; omega
  rw [hmid, hlast]
  have hsp := List.take_append_drop (2 * k) A
  have hdr : A.drop (2 * k) = [A[2 * k]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  rw [← hdr, hsp]

lemma bal2_eval_B_head {M₀ p k r b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ} {A Brest : List ℕ} {g : ℕ → ℕ}
    (hr : 2 ≤ r) (hp : p = 2 * r + k) (hM : 2 * p + 3 ≤ M₀)
    (hb0 : 2 ≤ b0) (hb1 : 2 ≤ b1) (hb5 : 2 ≤ b5) (hlenA : A.length = 2 * k + 1)
    (hcnt : ∀ x, g x =
      (if x = 1 then 1 else 0) + (if x = M₀ - 2 then 1 else 0) +
      (if x = 2 then b3 else 0) + (if x = M₀ then b2 else 0) +
      (if x = 4 then b7 else 0) + (if x = M₀ - 2 then b1 - 1 else 0) +
      (if x = 3 then 1 else 0) + (if x = M₀ - 3 then b4 else 0) +
      (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 4 then b6 else 0) +
      (if x = 3 then b5 - 1 else 0) + (if x = M₀ - 5 then b8 else 0) +
      (if ∃ i < 2 * (r - 2), x = 5 + i ∨ x = M₀ - 1 - (5 + i) then
        Brest.getD (if x ≤ p then 2 * (x - 5) else 2 * (M₀ - 1 - x - 5) + 1) 0 else 0) +
      (if ∃ i < k, x = 2 * r + 1 + i ∨ x = M₀ - 1 - (2 * r + 1 + i) then
        A.getD (if x ≤ p then 2 * (x - (2 * r + 1)) else 2 * (M₀ - 1 - x - (2 * r + 1)) + 1) 0 else 0) +
      (if x = p + 1 then A[2 * k]'(by omega) else 0)) :
    ([1, M₀ - 2, M₀, 2, M₀ - 3, 3, M₀ - 4, 4, M₀ - 5] : List ℕ).map g =
      [b0, b1, b2, b3, b4, b5, b6, b7, b8] := by
  have hnb : ∀ x, (x ≤ 4 ∨ M₀ - 5 ≤ x) →
      ¬ ∃ i < 2 * (r - 2), x = 5 + i ∨ x = M₀ - 1 - (5 + i) := by
    intro x hx ⟨i, hi, h⟩; rcases hx with hx | hx <;> (rcases h with h | h <;> omega)
  have hna : ∀ x, (x ≤ 4 ∨ M₀ - 5 ≤ x) →
      ¬ ∃ i < k, x = 2 * r + 1 + i ∨ x = M₀ - 1 - (2 * r + 1 + i) := by
    intro x hx ⟨i, hi, h⟩; rcases hx with hx | hx <;> (rcases h with h | h <;> omega)
  have hnp : ∀ x, (x ≤ 4 ∨ M₀ - 5 ≤ x) → x ≠ p + 1 := by intro x hx; rcases hx with hx | hx <;> omega
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcnt 1, if_neg (hnb 1 (Or.inl (by omega))), if_neg (hna 1 (Or.inl (by omega))),
      if_neg (hnp 1 (Or.inl (by omega)))]
    have e1 : (1 : ℕ) ≠ M₀ - 2 := by omega
    have e2 : (1 : ℕ) ≠ 2 := by omega
    have e3 : (1 : ℕ) ≠ M₀ := by omega
    have e4 : (1 : ℕ) ≠ 4 := by omega
    have e5 : (1 : ℕ) ≠ 3 := by omega
    have e6 : (1 : ℕ) ≠ M₀ - 3 := by omega
    have e7 : (1 : ℕ) ≠ M₀ - 4 := by omega
    have e8 : (1 : ℕ) ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega
  · rw [hcnt (M₀ - 2), if_neg (hnb (M₀ - 2) (Or.inr (by omega))), if_neg (hna (M₀ - 2) (Or.inr (by omega))),
      if_neg (hnp (M₀ - 2) (Or.inr (by omega)))]
    have e1 : M₀ - 2 ≠ 1 := by omega
    have e2 : M₀ - 2 ≠ 2 := by omega
    have e3 : M₀ - 2 ≠ M₀ := by omega
    have e4 : M₀ - 2 ≠ 4 := by omega
    have e5 : M₀ - 2 ≠ 3 := by omega
    have e6 : M₀ - 2 ≠ M₀ - 3 := by omega
    have e7 : M₀ - 2 ≠ M₀ - 4 := by omega
    have e8 : M₀ - 2 ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega
  · rw [hcnt M₀, if_neg (hnb M₀ (Or.inr (by omega))), if_neg (hna M₀ (Or.inr (by omega))),
      if_neg (hnp M₀ (Or.inr (by omega)))]
    have e1 : M₀ ≠ 1 := by omega
    have e2 : M₀ ≠ M₀ - 2 := by omega
    have e3 : M₀ ≠ 2 := by omega
    have e4 : M₀ ≠ 4 := by omega
    have e5 : M₀ ≠ 3 := by omega
    have e6 : M₀ ≠ M₀ - 3 := by omega
    have e7 : M₀ ≠ M₀ - 4 := by omega
    have e8 : M₀ ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega
  · rw [hcnt 2, if_neg (hnb 2 (Or.inl (by omega))), if_neg (hna 2 (Or.inl (by omega))),
      if_neg (hnp 2 (Or.inl (by omega)))]
    have e1 : (2 : ℕ) ≠ 1 := by omega
    have e2 : (2 : ℕ) ≠ M₀ - 2 := by omega
    have e3 : (2 : ℕ) ≠ M₀ := by omega
    have e4 : (2 : ℕ) ≠ 4 := by omega
    have e5 : (2 : ℕ) ≠ 3 := by omega
    have e6 : (2 : ℕ) ≠ M₀ - 3 := by omega
    have e7 : (2 : ℕ) ≠ M₀ - 4 := by omega
    have e8 : (2 : ℕ) ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega
  · rw [hcnt (M₀ - 3), if_neg (hnb (M₀ - 3) (Or.inr (by omega))), if_neg (hna (M₀ - 3) (Or.inr (by omega))),
      if_neg (hnp (M₀ - 3) (Or.inr (by omega)))]
    have e1 : M₀ - 3 ≠ 1 := by omega
    have e2 : M₀ - 3 ≠ M₀ - 2 := by omega
    have e3 : M₀ - 3 ≠ 2 := by omega
    have e4 : M₀ - 3 ≠ M₀ := by omega
    have e5 : M₀ - 3 ≠ 4 := by omega
    have e6 : M₀ - 3 ≠ 3 := by omega
    have e7 : M₀ - 3 ≠ M₀ - 4 := by omega
    have e8 : M₀ - 3 ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega
  · rw [hcnt 3, if_neg (hnb 3 (Or.inl (by omega))), if_neg (hna 3 (Or.inl (by omega))),
      if_neg (hnp 3 (Or.inl (by omega)))]
    have e1 : (3 : ℕ) ≠ 1 := by omega
    have e2 : (3 : ℕ) ≠ M₀ - 2 := by omega
    have e3 : (3 : ℕ) ≠ 2 := by omega
    have e4 : (3 : ℕ) ≠ M₀ := by omega
    have e5 : (3 : ℕ) ≠ 4 := by omega
    have e6 : (3 : ℕ) ≠ M₀ - 3 := by omega
    have e7 : (3 : ℕ) ≠ M₀ - 4 := by omega
    have e8 : (3 : ℕ) ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega
  · rw [hcnt (M₀ - 4), if_neg (hnb (M₀ - 4) (Or.inr (by omega))), if_neg (hna (M₀ - 4) (Or.inr (by omega))),
      if_neg (hnp (M₀ - 4) (Or.inr (by omega)))]
    have e1 : M₀ - 4 ≠ 1 := by omega
    have e2 : M₀ - 4 ≠ M₀ - 2 := by omega
    have e3 : M₀ - 4 ≠ 2 := by omega
    have e4 : M₀ - 4 ≠ M₀ := by omega
    have e5 : M₀ - 4 ≠ 4 := by omega
    have e6 : M₀ - 4 ≠ 3 := by omega
    have e7 : M₀ - 4 ≠ M₀ - 3 := by omega
    have e8 : M₀ - 4 ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega
  · rw [hcnt 4, if_neg (hnb 4 (Or.inl (by omega))), if_neg (hna 4 (Or.inl (by omega))),
      if_neg (hnp 4 (Or.inl (by omega)))]
    have e1 : (4 : ℕ) ≠ 1 := by omega
    have e2 : (4 : ℕ) ≠ M₀ - 2 := by omega
    have e3 : (4 : ℕ) ≠ 2 := by omega
    have e4 : (4 : ℕ) ≠ M₀ := by omega
    have e5 : (4 : ℕ) ≠ 3 := by omega
    have e6 : (4 : ℕ) ≠ M₀ - 3 := by omega
    have e7 : (4 : ℕ) ≠ M₀ - 4 := by omega
    have e8 : (4 : ℕ) ≠ M₀ - 5 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega
  · rw [hcnt (M₀ - 5), if_neg (hnb (M₀ - 5) (Or.inr (by omega))), if_neg (hna (M₀ - 5) (Or.inr (by omega))),
      if_neg (hnp (M₀ - 5) (Or.inr (by omega)))]
    have e1 : M₀ - 5 ≠ 1 := by omega
    have e2 : M₀ - 5 ≠ M₀ - 2 := by omega
    have e3 : M₀ - 5 ≠ 2 := by omega
    have e4 : M₀ - 5 ≠ M₀ := by omega
    have e5 : M₀ - 5 ≠ 4 := by omega
    have e6 : M₀ - 5 ≠ 3 := by omega
    have e7 : M₀ - 5 ≠ M₀ - 3 := by omega
    have e8 : M₀ - 5 ≠ M₀ - 4 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false, if_true]; omega

lemma bal2_eval_B {M₀ p k r b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ} {A Brest : List ℕ} {g : ℕ → ℕ}
    (hr : 2 ≤ r) (hp : p = 2 * r + k) (hM : 2 * p + 3 ≤ M₀)
    (hb0 : 2 ≤ b0) (hb1 : 2 ≤ b1) (hb5 : 2 ≤ b5)
    (hlenA : A.length = 2 * k + 1) (hlenB : Brest.length = 4 * (r - 2))
    (hcnt : ∀ x, g x =
      (if x = 1 then 1 else 0) + (if x = M₀ - 2 then 1 else 0) +
      (if x = 2 then b3 else 0) + (if x = M₀ then b2 else 0) +
      (if x = 4 then b7 else 0) + (if x = M₀ - 2 then b1 - 1 else 0) +
      (if x = 3 then 1 else 0) + (if x = M₀ - 3 then b4 else 0) +
      (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 4 then b6 else 0) +
      (if x = 3 then b5 - 1 else 0) + (if x = M₀ - 5 then b8 else 0) +
      (if ∃ i < 2 * (r - 2), x = 5 + i ∨ x = M₀ - 1 - (5 + i) then
        Brest.getD (if x ≤ p then 2 * (x - 5) else 2 * (M₀ - 1 - x - 5) + 1) 0 else 0) +
      (if ∃ i < k, x = 2 * r + 1 + i ∨ x = M₀ - 1 - (2 * r + 1 + i) then
        A.getD (if x ≤ p then 2 * (x - (2 * r + 1)) else 2 * (M₀ - 1 - x - (2 * r + 1)) + 1) 0 else 0) +
      (if x = p + 1 then A[2 * k]'(by omega) else 0)) :
    let isR0 : ℕ → Bool := fun j => decide (2 * r + 1 ≤ j)
    ([1, M₀ - 2, M₀] ++
      ((List.range' 2 (p - 1)).filter (fun j => !isR0 j)).flatMap (fun j => [j, M₀ - 1 - j])).map g =
      b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: Brest := by
  intro isR0
  have hfiltB : (List.range' 2 (p - 1)).filter (fun j => !isR0 j) =
      2 :: 3 :: 4 :: List.range' 5 (2 * (r - 2)) := by
    have hsp := (filter_range'_lt_ge 2 (p - 1) (2 * r + 1) (by omega) (by omega)).1
    have hcongr : (List.range' 2 (p - 1)).filter (fun j => !isR0 j) =
        (List.range' 2 (p - 1)).filter (fun j => decide (j < 2 * r + 1)) := by
      apply List.filter_congr; intro j _
      simp only [isR0]
      by_cases hle : 2 * r + 1 ≤ j
      · have hlt : ¬ j < 2 * r + 1 := by omega
        simp [hle, hlt]
      · have hlt : j < 2 * r + 1 := by omega
        simp [hle, hlt]
    rw [hcongr, hsp, show 2 * r + 1 - 2 = 2 * (r - 2) + 1 + 1 + 1 by omega,
      List.range'_succ, List.range'_succ, List.range'_succ]
  rw [hfiltB, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons]
  have hhead_eq : [1, M₀ - 2, M₀] ++ ([2, M₀ - 1 - 2] ++ ([3, M₀ - 1 - 3] ++ ([4, M₀ - 1 - 4] ++
      (List.range' 5 (2 * (r - 2))).flatMap (fun j => [j, M₀ - 1 - j])))) =
      [1, M₀ - 2, M₀, 2, M₀ - 3, 3, M₀ - 4, 4, M₀ - 5] ++
      (List.range' 5 (2 * (r - 2))).flatMap (fun j => [j, M₀ - 1 - j]) := by
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and]
    exact ⟨by omega, by omega, by omega⟩
  rw [hhead_eq, List.map_append]
  have hhead := bal2_eval_B_head hr hp hM hb0 hb1 hb5 hlenA hcnt
  have htail : ((List.range' 5 (2 * (r - 2))).flatMap (fun j => [j, M₀ - 1 - j])).map g = Brest := by
    apply map_pairs_eq_list (by omega)
    · intro i hi
      rw [hcnt (5 + i)]
      have nb : ∃ j < 2 * (r - 2), 5 + i = 5 + j ∨ 5 + i = M₀ - 1 - (5 + j) := ⟨i, hi, Or.inl rfl⟩
      have na : ¬ ∃ j < k, 5 + i = 2 * r + 1 + j ∨ 5 + i = M₀ - 1 - (2 * r + 1 + j) := by
        intro ⟨j, hj, h⟩; rcases h with h | h <;> omega
      have hle : 5 + i ≤ p := by omega
      have e1 : 5 + i ≠ 1 := by omega
      have e2 : 5 + i ≠ M₀ - 2 := by omega
      have e3 : 5 + i ≠ 2 := by omega
      have e4 : 5 + i ≠ M₀ := by omega
      have e5 : 5 + i ≠ 4 := by omega
      have e6 : 5 + i ≠ 3 := by omega
      have e7 : 5 + i ≠ M₀ - 3 := by omega
      have e8 : 5 + i ≠ M₀ - 4 := by omega
      have e9 : 5 + i ≠ M₀ - 5 := by omega
      have e10 : 5 + i ≠ p + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, nb, na, hle, if_false, if_true,
        Nat.add_sub_cancel_left]
      rw [getD_eq_getElem_nat _ _ (by omega)]; omega
    · intro i hi
      rw [hcnt (M₀ - 1 - (5 + i))]
      have nb : ∃ j < 2 * (r - 2), M₀ - 1 - (5 + i) = 5 + j ∨ M₀ - 1 - (5 + i) = M₀ - 1 - (5 + j) :=
        ⟨i, hi, Or.inr rfl⟩
      have na : ¬ ∃ j < k, M₀ - 1 - (5 + i) = 2 * r + 1 + j ∨ M₀ - 1 - (5 + i) = M₀ - 1 - (2 * r + 1 + j) := by
        intro ⟨j, hj, h⟩; rcases h with h | h <;> omega
      have hgt : ¬ M₀ - 1 - (5 + i) ≤ p := by omega
      have e1 : M₀ - 1 - (5 + i) ≠ 1 := by omega
      have e2 : M₀ - 1 - (5 + i) ≠ M₀ - 2 := by omega
      have e3 : M₀ - 1 - (5 + i) ≠ 2 := by omega
      have e4 : M₀ - 1 - (5 + i) ≠ M₀ := by omega
      have e5 : M₀ - 1 - (5 + i) ≠ 4 := by omega
      have e6 : M₀ - 1 - (5 + i) ≠ 3 := by omega
      have e7 : M₀ - 1 - (5 + i) ≠ M₀ - 3 := by omega
      have e8 : M₀ - 1 - (5 + i) ≠ M₀ - 4 := by omega
      have e9 : M₀ - 1 - (5 + i) ≠ M₀ - 5 := by omega
      have e10 : M₀ - 1 - (5 + i) ≠ p + 1 := by omega
      have hidx : 2 * (M₀ - 1 - (M₀ - 1 - (5 + i)) - 5) + 1 = 2 * i + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, nb, na, hgt, hidx, if_false, if_true]
      rw [getD_eq_getElem_nat _ _ (by omega)]; omega
  rw [hhead, htail]; rfl

lemma balVert_small_mem {M₀ p : ℕ} (hp : 4 ≤ p) (hM : 2 * p + 3 ≤ M₀) :
    1 ∈ balVertList M₀ p ∧ (M₀ - 2) ∈ balVertList M₀ p ∧ M₀ ∈ balVertList M₀ p ∧
    2 ∈ balVertList M₀ p ∧ (M₀ - 3) ∈ balVertList M₀ p ∧ 3 ∈ balVertList M₀ p ∧
    (M₀ - 4) ∈ balVertList M₀ p ∧ 4 ∈ balVertList M₀ p ∧ (M₀ - 5) ∈ balVertList M₀ p := by
  have hm : ∀ i < 2 * p + 2, balVert M₀ i ∈ balVertList M₀ p := fun i hi => balVert_mem_list hi
  refine ⟨hm 0 (by omega), hm 1 (by omega), hm 2 (by omega),
    by simpa [balVert] using hm 3 (by omega), ?_, by simpa [balVert] using hm 5 (by omega),
    ?_, by simpa [balVert] using hm 7 (by omega), ?_⟩
  · have h4 : balVert M₀ 4 = M₀ - 3 := by unfold balVert; simp; omega
    rw [← h4]; exact hm 4 (by omega)
  · have h6 : balVert M₀ 6 = M₀ - 4 := by unfold balVert; simp; omega
    rw [← h6]; exact hm 6 (by omega)
  · have h8 : balVert M₀ 8 = M₀ - 5 := by unfold balVert; simp; omega
    rw [← h8]; exact hm 8 (by omega)

lemma walk_bal2_all12 {L₀ len₀ u₀ : ℕ} {M₀ p : ℕ}
    (t0 : T1State L₀ len₀ u₀) (hsub0 : ∀ q ∈ t0.st.alloc, q.1 ∈ balVertList M₀ p)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ) (hp : 4 ≤ p) (hM : 2 * p + 3 ≤ M₀)
    (hcur0 : t0.st.cur = 1) (hS0 : 2 * t0.a + t0.len - 1 = M₀)
    (hlen0 : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 < t0.len)
    (hb0 : 2 ≤ b0 ∧ b0 % 2 = 0) (hb1 : 2 ≤ b1 ∧ b1 % 2 = 0) (hb2 : 2 ≤ b2 ∧ b2 % 2 = 0)
    (hb3 : 2 ≤ b3 ∧ b3 % 2 = 0) (hb4 : 2 ≤ b4 ∧ b4 % 2 = 0) (hb5 : 2 ≤ b5 ∧ b5 % 2 = 0)
    (hb6 : 2 ≤ b6 ∧ b6 % 2 = 0) (hb7 : 2 ≤ b7 ∧ b7 % 2 = 0) (hb8 : 2 ≤ b8 ∧ b8 % 2 = 0) :
    ∃ t12 : T1State L₀ len₀ u₀,
      t12.st.cur = 5 ∧
      t12.len = t0.len - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8) ∧
      2 * t12.a + t12.len - 1 = M₀ ∧
      (∀ q ∈ t12.st.alloc, q.1 ∈ balVertList M₀ p) ∧
      (∀ x, (gather x t12.st.alloc).length =
        (gather x t0.st.alloc).length +
        (if x = 1 then 1 else 0) + (if x = M₀ - 2 then 1 else 0) +
        (if x = 2 then b3 else 0) + (if x = M₀ then b2 else 0) +
        (if x = 4 then b7 else 0) + (if x = M₀ - 2 then b1 - 1 else 0) +
        (if x = 3 then 1 else 0) + (if x = M₀ - 3 then b4 else 0) +
        (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 4 then b6 else 0) +
        (if x = 3 then b5 - 1 else 0) + (if x = M₀ - 5 then b8 else 0)) := by
  have hM12 : 12 ≤ M₀ := by omega
  obtain ⟨hm1, hmM2, hmM, hm2, hmM3, hm3, hmM4, hm4, hmM5⟩ := balVert_small_mem hp hM
  obtain ⟨t4, hc4, hl4, hS4, hsub4, hg4⟩ :=
    walk_bal2_c1 t0 hsub0 M₀ b2 b3 hM12 hcur0 hS0 (by omega) hb2 hb3 hm1 hmM2 hm2 hmM
  obtain ⟨t8, hc8, hl8, hS8, hsub8, hg8⟩ :=
    walk_bal2_c2 t4 hsub4 M₀ b1 b4 b7 hM12 hc4 hS4 (by omega) hb1 hb4 hb7 hm4 hmM2 hm3 hmM3
  obtain ⟨t12, hc12, hl12, hS12, hsub12, hg12⟩ :=
    walk_bal2_c3 t8 hsub8 M₀ b0 b5 b6 b8 hM12 hc8 hS8 (by omega) hb0 hb5 hb6 hb8 hm1 hmM4 hm3 hmM5
  refine ⟨t12, hc12, by omega, hS12, hsub12, fun x => ?_⟩
  rw [hg12, hg8, hg4]

lemma diam5_balanced_case2_walk {A Brest : List ℕ} {k r p len M₀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    (hr : 2 ≤ r) (hp : p = 2 * r + k) (hlen : len = A.sum + (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + Brest.sum))
    (hM : M₀ = 2 * p + 3 + len)
    (hlenA : A.length = 2 * k + 1) (hlenBr : Brest.length = 4 * (r - 2))
    (hodd : ∀ x ∈ A, x % 2 = 1)
    (hb0 : 2 ≤ b0 ∧ b0 % 2 = 0) (hb1 : 2 ≤ b1 ∧ b1 % 2 = 0) (hb2 : 2 ≤ b2 ∧ b2 % 2 = 0)
    (hb3 : 2 ≤ b3 ∧ b3 % 2 = 0) (hb4 : 2 ≤ b4 ∧ b4 % 2 = 0) (hb5 : 2 ≤ b5 ∧ b5 % 2 = 0)
    (hb6 : 2 ≤ b6 ∧ b6 % 2 = 0) (hb7 : 2 ≤ b7 ∧ b7 % 2 = 0) (hb8 : 2 ≤ b8 ∧ b8 % 2 = 0)
    (hevBr : ∀ x ∈ Brest, 2 ≤ x ∧ x % 2 = 0) :
    ∃ st : WalkState (p + 2) len 1,
      (∀ q ∈ st.finish, q.1 ∈ balVertList M₀ p) ∧
      (∀ x, (gather x st.finish).length =
        (if x = 1 then 1 else 0) + (if x = M₀ - 2 then 1 else 0) +
        (if x = 2 then b3 else 0) + (if x = M₀ then b2 else 0) +
        (if x = 4 then b7 else 0) + (if x = M₀ - 2 then b1 - 1 else 0) +
        (if x = 3 then 1 else 0) + (if x = M₀ - 3 then b4 else 0) +
        (if x = 1 then b0 - 1 else 0) + (if x = M₀ - 4 then b6 else 0) +
        (if x = 3 then b5 - 1 else 0) + (if x = M₀ - 5 then b8 else 0) +
        (if ∃ i < 2 * (r - 2), x = 5 + i ∨ x = M₀ - 1 - (5 + i) then
          Brest.getD (if x ≤ p then 2 * (x - 5) else 2 * (M₀ - 1 - x - 5) + 1) 0 else 0) +
        (if ∃ i < k, x = 2 * r + 1 + i ∨ x = M₀ - 1 - (2 * r + 1 + i) then
          A.getD (if x ≤ p then 2 * (x - (2 * r + 1)) else 2 * (M₀ - 1 - x - (2 * r + 1)) + 1) 0 else 0) +
        (if x = p + 1 then A[2 * k]'(by omega) else 0)) := by
  have hA_pos : 1 ≤ A.sum := by
    rcases A with _ | ⟨a0, rt⟩
    · simp at hlenA
    · have := hodd a0 (by simp); simp; omega
  have hMle : 2 * p + 3 ≤ M₀ := by omega
  let t0 : T1State (p + 2) len 1 := T1State.init (p + 2) len 1 (by omega)
  have ht0len : t0.len = len := rfl
  have hsub0 : ∀ q ∈ t0.st.alloc, q.1 ∈ balVertList M₀ p := by simp [t0, T1State.init, WalkState.init]
  obtain ⟨t12, hc12, hl12, hS12, hsub12, hg12⟩ :=
    walk_bal2_all12 t0 hsub0 b0 b1 b2 b3 b4 b5 b6 b7 b8 (by omega) hMle rfl
      (by dsimp [t0, T1State.init]; omega) (by omega) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  obtain ⟨tb, hcb, hlb, hSb, hsubb, hgb⟩ :=
    walk_bal_b4_loop hMle (r - 2) 5 Brest t12 (by omega) (by omega) hlenBr hevBr hc12 (by omega) hS12 hsub12
  obtain ⟨tf, hcf, hlf, hsubf, hgf⟩ :=
    walk_bal_odd_tail hMle k (2 * r + 1) A tb (by omega) (by omega) hlenA hodd
      (by rw [hcb]; omega) (by omega) hSb hsubb
  have hsubF : ∀ q ∈ tf.st.finish, q.1 ∈ balVertList M₀ p := by
    intro q hq
    simp only [WalkState.finish, List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact hsubf q h
    · rw [hcf]
      have hlast : balVert M₀ (2 * p + 1) = p + 1 := by
        unfold balVert
        have n0 : ¬ 2 * p + 1 = 0 := by omega
        have n1 : ¬ 2 * p + 1 = 1 := by omega
        have n2 : ¬ 2 * p + 1 = 2 := by omega
        have mo : (2 * p + 1) % 2 = 1 := by omega
        simp only [n0, n1, n2, mo, if_false, if_true]; omega
      rw [← hlast]; exact balVert_mem_list (M₀ := M₀) (p := p) (i := 2 * p + 1) (by omega)
  have hrem_len : tf.st.rem.length = A[2 * k]'(by omega) := by
    rw [tf.hrem, List.length_range', hlf]
  refine ⟨tf.st, hsubF, fun x => ?_⟩
  have hfin : (gather x tf.st.finish).length =
      (gather x tf.st.alloc).length + if x = p + 1 then A[2 * k]'(by omega) else 0 := by
    dsimp [WalkState.finish]
    rw [gather_append, List.length_append]
    by_cases hxp : x = p + 1
    · subst hxp; rw [← hcf, gather_singleton_eq, hrem_len, if_pos rfl]
    · have hne : tf.st.cur ≠ x := by rw [hcf]; exact Ne.symm hxp
      rw [gather_singleton_ne hne, List.length_nil, if_neg hxp]
  rw [hfin, hgf x, hgb x, hg12 x]
  have hbase : (gather x t0.st.alloc).length = 0 := by simp [t0, T1State.init, WalkState.init, gather]
  rw [hbase, Nat.zero_add]

lemma diam5_balanced_case2 {A B₀ : List ℕ} {k r : ℕ}
    (hr : 2 ≤ r) (hlenA : A.length = 2 * k + 1) (hlenB : B₀.length = 4 * r + 1)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hev : ∀ x ∈ B₀, 2 ≤ x ∧ x % 2 = 0) :
    ∃ d : D5 A B₀, d.r₁ = 0 := by
  have hexB : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 Brest,
      B₀ = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: Brest := by
    rcases B₀ with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, Brest⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals first | exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, Brest, rfl⟩ | (simp at hlenB; try omega)
  rcases hexB with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, Brest, rfl⟩
  let p := 2 * r + k
  let len := A.sum + (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + Brest.sum)
  let M₀ := 2 * p + 3 + len
  have hM : 2 * p + 3 ≤ M₀ := by omega
  obtain ⟨st, hsubF, hcnt⟩ :=
    diam5_balanced_case2_walk (A := A) (Brest := Brest) (p := p) (len := len) (M₀ := M₀)
      hr rfl rfl rfl hlenA (by simp at hlenB; omega) hodd
      (hev b0 (by simp)) (hev b1 (by simp)) (hev b2 (by simp))
      (hev b3 (by simp)) (hev b4 (by simp)) (hev b5 (by simp))
      (hev b6 (by simp)) (hev b7 (by simp)) (hev b8 (by simp))
      (fun x hx => hev x (by simp [hx]))
  let isR0 : ℕ → Bool := fun j => decide (2 * r + 1 ≤ j)
  obtain ⟨d, hd⟩ := finishBalToD5R1Zero (p := p) (len := len) (by omega) isR0 st hsubF
  have hlenA_eq := bal2_eval_A (g := fun v => (gather v st.finish).length)
    hr rfl hM hlenA hcnt
  have hlenB_eq := bal2_eval_B (g := fun v => (gather v st.finish).length)
    hr rfl hM (hev b0 (by simp)).1 (hev b1 (by simp)).1 (hev b5 (by simp)).1
    hlenA (by simp at hlenB; omega) hcnt
  refine ⟨d.perm (Perm.of_eq hlenA_eq) (Perm.of_eq hlenB_eq), hd⟩

lemma diam5_balanced_r1_0 {A B : List ℕ} {k r : ℕ}
    (hkr : (1 ≤ k ∧ 1 ≤ r) ∨ 2 ≤ r)
    (hlenA : A.length = 2 * k + 1) (hlenB : B.length = 4 * r + 2)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hev : ∀ x ∈ B, 2 ≤ x ∧ x % 2 = 0) :
    Nonempty (D5 A B) := by
  rcases B with _ | ⟨blast, B₀⟩
  · simp at hlenB
  · have hlenB0 : B₀.length = 4 * r + 1 := by simp at hlenB; omega
    have hev0 : ∀ x ∈ B₀, 2 ≤ x ∧ x % 2 = 0 := fun x hx => hev x (by simp [hx])
    rcases hkr with ⟨hk, hr⟩ | hr
    · obtain ⟨d, hd⟩ := diam5_balanced_case1 hk hr hlenA hlenB0 hodd hev0
      exact ⟨d.attachBranchB hd blast⟩
    · obtain ⟨d, hd⟩ := diam5_balanced_case2 hr hlenA hlenB0 hodd hev0
      exact ⟨d.attachBranchB hd blast⟩

lemma D4.toD5LeavesA {zA : ℕ} {B : List ℕ} (d : D4 (zA :: B)) :
    Nonempty (D5 (List.replicate zA 0) B) := by
  have hmem_len : zA ∈ d.ch.map (fun p => p.2.length) := d.hLen.symm.subset (by simp)
  rcases List.mem_map.mp hmem_len with ⟨p0, hp0_mem, hp0_len⟩
  have hperm_ch : (p0 :: d.ch.erase p0).Perm d.ch := (List.perm_cons_erase hp0_mem).symm
  let ch' := d.ch.erase p0
  have hLenB : (ch'.map (fun p => p.2.length)).Perm B := by
    have h1 := (hperm_ch.map (fun p => p.2.length)).trans d.hLen
    rw [List.map_cons, hp0_len] at h1
    exact h1.cons_inv
  refine ⟨{ M := d.N
            r₀ := p0.1
            r₁ := 0
            chA := p0.2.map (fun x => (x, ([] : List ℕ)))
            chB := ch'
            hLenA := by
              rw [List.map_map]
              have : p0.2.map (fun _ => ([] : List ℕ).length) = List.replicate p0.2.length 0 := by
                induction p0.2 with | nil => rfl | cons _ t ih => simp [List.replicate_succ]
              exact Perm.of_eq (by simp [Function.comp_def, hp0_len])
            hLenB := hLenB
            hVerts := by
              have hfmA : (p0.2.map (fun x => (x, ([] : List ℕ)))).flatMap (fun p => p.1 :: p.2) = p0.2 := by
                rw [List.flatMap_map]; induction p0.2 with | nil => rfl | cons _ t ih => simp [ih]
              rw [hfmA]
              have h1 : (p0.1 :: 0 :: (p0.2 ++ ch'.flatMap (fun p => p.1 :: p.2))).Perm
                  (0 :: ((p0 :: ch').flatMap (fun p => p.1 :: p.2))) := by
                simp only [List.flatMap_cons, List.cons_append]
                exact Perm.swap _ _ _
              exact h1.trans ((Perm.cons 0 (hperm_ch.flatMap_right _)).trans d.hVerts)
            hWeights := by
              have dr : distNat p0.1 0 = p0.1 := distNat_zero_right _
              have hfmA : (p0.2.map (fun x => (x, ([] : List ℕ)))).flatMap
                  (fun p => distNat p0.1 p.1 :: p.2.map (distNat p.1)) = p0.2.map (distNat p0.1) := by
                have haux : ∀ l : List ℕ, (l.map (fun x => (x, ([] : List ℕ)))).flatMap
                    (fun p => distNat p0.1 p.1 :: p.2.map (distNat p.1)) = l.map (distNat p0.1) := by
                  intro l; induction l with | nil => rfl | cons _ t ih => simp [ih]
                exact haux p0.2
              have hfmB : ch'.flatMap (fun p => distNat 0 p.1 :: p.2.map (distNat p.1)) =
                  ch'.flatMap (fun p => p.1 :: p.2.map (distNat p.1)) := by
                apply List.flatMap_congr; intro p _; simp [distNat_zero_left]
              rw [dr, hfmA, hfmB]
              have h1 : (p0.1 :: (p0.2.map (distNat p0.1) ++
                  ch'.flatMap (fun p => p.1 :: p.2.map (distNat p.1)))).Perm
                  ((p0 :: ch').flatMap (fun p => p.1 :: p.2.map (distNat p.1))) := by
                simp only [List.flatMap_cons, List.cons_append]; exact Perm.refl _
              exact h1.trans ((hperm_ch.flatMap_right _).trans d.hWeights) }⟩

lemma splitParity (L : List ℕ) :
    ∃ (O E : List ℕ) (z : ℕ),
      (∀ x ∈ O, x % 2 = 1) ∧
      (∀ x ∈ E, 2 ≤ x ∧ x % 2 = 0) ∧
      L.Perm (O ++ E ++ List.replicate z 0) := by
  induction L with
  | nil => exact ⟨[], [], 0, by simp, by simp, by simp⟩
  | cons a t ih =>
    rcases ih with ⟨O, E, z, hO, hE, hp⟩
    by_cases ha0 : a = 0
    · subst ha0
      refine ⟨O, E, z + 1, hO, hE, ?_⟩
      refine (Perm.cons 0 hp).trans ?_
      rw [List.replicate_succ']
      simp only [← List.append_assoc]
      exact (List.perm_append_singleton 0 _).symm
    · by_cases ha1 : a % 2 = 1
      · refine ⟨a :: O, E, z, ?_, hE, ?_⟩
        · intro x hx; simp at hx; rcases hx with rfl | hx; exact ha1; exact hO x hx
        · simpa [List.cons_append] using Perm.cons a hp
      · refine ⟨O, a :: E, z, hO, ?_, ?_⟩
        · intro x hx; simp at hx; rcases hx with rfl | hx; exact ⟨by omega, by omega⟩; exact hE x hx
        · refine (Perm.cons a hp).trans ?_
          rw [List.append_assoc, List.append_assoc]
          exact List.perm_middle.symm

lemma altAlloc_T1T2 {O E : List ℕ} {z s : ℕ}
    (hlen : (O ++ E ++ List.replicate z 0).length = 2 * s + 1)
    (hO : ∀ x ∈ O, x % 2 = 1) (hE : ∀ x ∈ E, 2 ≤ x ∧ x % 2 = 0) :
    Nonempty (AltAlloc (O ++ E ++ List.replicate z 0) s) := by
  let counts := O ++ E ++ List.replicate z 0
  have hclen : counts.length = O.length + E.length + z := by simp [counts]; omega
  have hmem_idx : ∀ (i : ℕ) (hi : i < counts.length),
      (i < O.length → counts[i] % 2 = 1) ∧
      (O.length ≤ i → i < O.length + E.length → 2 ≤ counts[i] ∧ counts[i] % 2 = 0) ∧
      (O.length + E.length ≤ i → counts[i] = 0) := by
    intro i hi
    refine ⟨?_, ?_, ?_⟩
    · intro h1
      have : counts[i] = O[i]'(by omega) := by
        simp only [counts, List.append_assoc, List.getElem_append_left h1]
      rw [this]; exact hO _ (List.getElem_mem _)
    · intro h1 h2
      have : counts[i] = E[i - O.length]'(by omega) := by
        simp only [counts, List.append_assoc]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      rw [this]; exact hE _ (List.getElem_mem _)
    · intro h1
      have hidx : i - (O.length + E.length) < (List.replicate z 0).length := by
        rw [List.length_replicate]; omega
      have : counts[i] = (List.replicate z 0)[i - (O.length + E.length)]'hidx := by
        simp only [counts]
        rw [List.getElem_append_right (by simp; omega)]
        simp [List.length_append]
      rw [this]; simp
  by_cases hsum0 : counts.sum = 0
  · exact ⟨altAllocZero counts s hlen hsum0⟩
  · have hpos : 1 ≤ counts.sum := by omega
    have ap0 : AltPrefix counts s 0 := AltPrefix.init counts s hlen hpos
    refine AltPrefix.finishT1T2 (counts := counts) counts.length 0 ap0 (by omega) ?_
    intro i hi _
    constructor
    · intro hci0
      rw [drop_sum_zero_iff]
      intro j hj hle
      have hi_ge : O.length + E.length ≤ i := by
        by_contra hlt
        by_cases h1 : i < O.length
        · have := (hmem_idx i hi).1 h1; omega
        · have := (hmem_idx i hi).2.1 (by omega) (by omega); omega
      exact (hmem_idx j hj).2.2 (by omega)
    · intro hcie j hj hle
      have hi_ge : O.length ≤ i := by
        by_contra hlt
        have := (hmem_idx i hi).1 (by omega); omega
      by_cases h2 : j < O.length + E.length
      · exact ((hmem_idx j hj).2.1 (by omega) h2).2
      · rw [(hmem_idx j hj).2.2 (by omega)]

lemma d4_of_parity {O E : List ℕ} {z : ℕ}
    (hO : ∀ x ∈ O, x % 2 = 1) (hE : ∀ x ∈ E, 2 ≤ x ∧ x % 2 = 0)
    (hcond : 1 ≤ z ∨ (O.length + E.length) % 2 = 1 ∨
      (O.length = 0 ∧ E.length = 0) ∨ (O.length = 0 ∧ E.length = 6)) :
    Nonempty (D4 (O ++ E ++ List.replicate z 0)) := by
  by_cases hodd : (O.length + E.length + z) % 2 = 1
  · let s := (O.length + E.length + z) / 2
    have hlen : (O ++ E ++ List.replicate z 0).length = 2 * s + 1 := by simp; omega
    obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO hE
    exact ⟨aa.toD4⟩
  · by_cases hz : 1 ≤ z
    · let s := (O.length + E.length + (z - 1)) / 2
      have hlen : (O ++ E ++ List.replicate (z - 1) 0).length = 2 * s + 1 := by simp; omega
      obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO hE
      have d1 := aa.toD4.addLeaves 1
      have hp : (List.replicate 1 0 ++ (O ++ E ++ List.replicate (z - 1) 0)).Perm
          (O ++ E ++ List.replicate z 0) := by
        refine List.perm_append_comm.trans ?_
        simp only [List.append_assoc]
        apply Perm.append_left; apply Perm.append_left
        have hrep : List.replicate (z - 1) 0 ++ List.replicate 1 0 = List.replicate z 0 := by
          rw [show List.replicate 1 0 = [0] from rfl, ← List.replicate_succ', show z - 1 + 1 = z by omega]
        exact Perm.of_eq hrep
      exact ⟨d1.perm hp⟩
    · rcases hcond with hz1 | hoe | ⟨hO0, hE0⟩ | ⟨hO0, hE6⟩
      · omega
      · omega
      · have hOn : O = [] := List.eq_nil_of_length_eq_zero hO0
        have hEn : E = [] := List.eq_nil_of_length_eq_zero hE0
        subst hOn hEn; simpa using (⟨d4Star z⟩ : Nonempty (D4 (List.replicate z 0)))
      · have hOn : O = [] := List.eq_nil_of_length_eq_zero hO0
        subst hOn
        obtain ⟨d4⟩ := diam4_6even hE6 hE
        have d1 := d4.addLeaves z
        exact ⟨d1.perm (by simpa using List.perm_append_comm)⟩

lemma altPrefix_B1_loop {counts : List ℕ} {s : ℕ} :
    ∀ (m pos : ℕ), AltPrefix counts s pos →
      (hlt : pos + m < counts.length) →
      (∀ i, (h1 : pos ≤ i) → (h2 : i < pos + m) → counts[i]'(by omega) % 2 = 1) →
      1 ≤ (counts.drop (pos + m)).sum →
      Nonempty (AltPrefix counts s (pos + m)) := by
  intro m
  induction m with
  | zero => intro pos ap _ _ _; simpa using ⟨ap⟩
  | succ k ih =>
    intro pos ap hlt hodd hrem
    have hrem1 : 1 ≤ (counts.drop (pos + 1)).sum := by
      have hd := drop_sum_eq_add (l := counts) (i := pos + 1) (by omega)
      by_cases hk0 : k = 0
      · subst hk0; exact hrem
      · have hodd1 := hodd (pos + 1) (by omega) (by omega); omega
    obtain ⟨ap1⟩ := ap.stepB1 (by omega) (hodd pos (by omega) (by omega)) hrem1
    have hnext := ih (pos + 1) ap1 (by omega)
      (fun i h1 h2 => hodd i (by omega) (by omega))
      (by simpa [show pos + 1 + k = pos + (k + 1) by omega] using hrem)
    simpa [show pos + 1 + k = pos + (k + 1) by omega] using hnext

lemma altPrefix_B4_loop {counts : List ℕ} {s : ℕ} :
    ∀ (r pos : ℕ), AltPrefix counts s pos →
      (hlt : pos + 4 * r < counts.length) →
      (∀ j (hj : j < r),
        (2 ≤ counts[pos + 4 * j]'(by omega) ∧ counts[pos + 4 * j]'(by omega) % 2 = 0) ∧
        counts[pos + 4 * j + 1]'(by omega) % 2 = 0 ∧
        counts[pos + 4 * j + 2]'(by omega) % 2 = 0 ∧
        (2 ≤ counts[pos + 4 * j + 3]'(by omega) ∧ counts[pos + 4 * j + 3]'(by omega) % 2 = 0)) →
      1 ≤ (counts.drop (pos + 4 * r)).sum →
      Nonempty (AltPrefix counts s (pos + 4 * r)) := by
  intro r
  induction r with
  | zero => intro pos ap _ _ _; simpa using ⟨ap⟩
  | succ q ih =>
    intro pos ap hlt hblk hrem
    have hb0 := hblk 0 (by omega)
    have hrem4 : 1 ≤ (counts.drop (pos + 4)).sum := by
      by_cases hq0 : q = 0
      · subst hq0; simpa using hrem
      · have hd := drop_sum_eq_add (l := counts) (i := pos + 4) (by omega)
        have hb1 : 2 ≤ counts[pos + 4]'(by omega) := by simpa using (hblk 1 (by omega)).1.1
        omega
    obtain ⟨ap4⟩ := ap.stepB4 (by omega) hb0.1 hb0.2.1 hb0.2.2.1 hb0.2.2.2 hrem4
    have hnext := ih (pos + 4) ap4 (by omega)
      (fun j hj => by
        have hbj := hblk (j + 1) (by omega)
        simpa [show pos + 4 + 4 * j = pos + 4 * (j + 1) by omega,
               show pos + 4 + 4 * j + 1 = pos + 4 * (j + 1) + 1 by omega,
               show pos + 4 + 4 * j + 2 = pos + 4 * (j + 1) + 2 by omega,
               show pos + 4 + 4 * j + 3 = pos + 4 * (j + 1) + 3 by omega] using hbj)
      (by simpa [show pos + 4 + 4 * q = pos + 4 * (q + 1) by omega] using hrem)
    simpa [show pos + 4 + 4 * q = pos + 4 * (q + 1) by omega] using hnext

def pT (b : Bool) : List ℕ → List (Bool × ℕ × ℕ)
  | x :: y :: rest => (b, x, y) :: pT b rest
  | _ => []

lemma ptL (b : Bool) (L : List ℕ) (hev : L.length % 2 = 0) :
    (pT b L).length = L.length / 2 := by
  match L with
  | [] => simp [pT]
  | [x] => simp at hev
  | x :: y :: rest =>
    simp only [pT, List.length_cons]
    have ih := ptL b rest (by simp at hev; omega)
    omega

lemma ptM (b : Bool) (L : List ℕ) (hev : L.length % 2 = 0) :
    (pT b L).flatMap (fun t => [t.2.1, t.2.2]) = L := by
  match L with
  | [] => rfl
  | [x] => simp at hev
  | x :: y :: rest =>
    simp only [pT, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ptM b rest (by simp at hev; omega)]

lemma ptT (L : List ℕ) :
    (pT true L).filter (fun t => t.1) = pT true L ∧
    (pT true L).filter (fun t => !t.1) = [] := by
  match L with
  | [] => simp [pT]
  | [x] => simp [pT]
  | x :: y :: rest =>
    have ih := ptT rest
    simp [pT, ih.1, ih.2]

lemma ptF (L : List ℕ) :
    (pT false L).filter (fun t => t.1) = [] ∧
    (pT false L).filter (fun t => !t.1) = pT false L := by
  match L with
  | [] => simp [pT]
  | [x] => simp [pT]
  | x :: y :: rest =>
    have ih := ptF rest
    simp [pT, ih.1, ih.2]

lemma tagged_flatMap_length (tagged : List (Bool × ℕ × ℕ)) :
    (tagged.flatMap (fun t => [t.2.1, t.2.2])).length = 2 * tagged.length := by
  induction tagged with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

lemma tagged_flatMap_getElem (tagged : List (Bool × ℕ × ℕ)) (last : ℕ) (j : ℕ) (hj : j < tagged.length) :
    let counts := tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [last]
    counts[2 * j]! = tagged[j].2.1 ∧ counts[2 * j + 1]! = tagged[j].2.2 := by
  induction tagged generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    rcases j with _ | j'
    · simp [List.flatMap_cons]
    · have ih' := ih j' (by simp at hj; omega)
      simpa [List.flatMap_cons, show 2 * (j' + 1) = 2 * j' + 2 by omega,
        show 2 * (j' + 1) + 1 = 2 * j' + 1 + 2 by omega] using ih'

lemma method1_of_tagged {tagged : List (Bool × ℕ × ℕ)} {last : ℕ}
    (aa : AltAlloc (tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [last]) tagged.length) :
    let A := (tagged.filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [last]
    let B := (tagged.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2])
    ∃ d : D5 A B, d.r₀ = 0 ∧ d.r₁ = d.M := by
  intro A B
  let s := tagged.length
  let counts := tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [last]
  let mask : ℕ → Bool := fun j => (tagged.getD j (false, 0, 0)).1
  let d0 := aa.toD5Method1 mask
  have hlast : counts[2 * s]! = last := by
    have hlen : (tagged.flatMap (fun t => [t.2.1, t.2.2])).length = 2 * s :=
      tagged_flatMap_length tagged
    have hlt : 2 * s < counts.length := by simp [counts, hlen]
    rw [getElem!_pos counts (2 * s) hlt]
    dsimp only [counts]
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  have hpair_eq : ∀ (p : Bool → Bool),
      ((List.range s).filter (fun j => p (mask j))).flatMap (fun j => [counts[2 * j]!, counts[2 * j + 1]!]) =
      (tagged.filter (fun t => p t.1)).flatMap (fun t => [t.2.1, t.2.2]) := by
    intro p
    have haux : ∀ (l : List (Bool × ℕ × ℕ)) (f : ℕ → ℕ × ℕ),
        (∀ j (hj : j < l.length), f j = (l[j].2.1, l[j].2.2)) →
        ((List.range l.length).filter (fun j => p (l.getD j (false, 0, 0)).1)).flatMap
          (fun j => [(f j).1, (f j).2]) =
        (l.filter (fun t => p t.1)).flatMap (fun t => [t.2.1, t.2.2]) := by
      intro l
      induction l with
      | nil => intros; simp
      | cons a rest ih =>
        intro f hf
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons]
        have hf0 := hf 0 (by simp)
        have hmap : ((List.range rest.length).map (· + 1)).filter
            (fun j => p ((a :: rest).getD j (false, 0, 0)).1) =
            ((List.range rest.length).filter (fun j => p (rest.getD j (false, 0, 0)).1)).map (· + 1) := by
          rw [List.filter_map]; rfl
        have hrest := ih (fun j => f (j + 1)) (fun j hj => hf (j + 1) (by simp; omega))
        by_cases hpa : p a.1 = true
        · simp only [hpa, List.getD_cons_zero, if_true, List.flatMap_cons, hmap, List.flatMap_map]
          have h0 : [(f 0).1, (f 0).2] = [a.2.1, a.2.2] := by simp [hf0]
          rw [h0]; congr 1
        · have hpaf : p a.1 = false := by cases hp : p a.1 <;> simp_all
          simp only [hpaf, List.getD_cons_zero, Bool.false_eq_true, if_false, hmap, List.flatMap_map]
          exact hrest
    exact haux tagged (fun j => (counts[2 * j]!, counts[2 * j + 1]!)) (fun j hj => by
      have h := tagged_flatMap_getElem tagged last j hj
      exact Prod.ext h.1 h.2)
  have hA : (pairSplit s mask (fun i => counts[i]!)).1 ++ [counts[2 * s]!] = A := by
    dsimp only [pairSplit, A]; rw [hpair_eq (fun b => !b), hlast]
  have hB : (pairSplit s mask (fun i => counts[i]!)).2 = B := by
    dsimp only [pairSplit, B]; exact hpair_eq id
  exact ⟨d0.perm (Perm.of_eq hA) (Perm.of_eq hB), rfl, rfl⟩

lemma d5_add_B_zeros {A B : List ℕ} (h : ∃ d : D5 A B, d.r₀ = 0 ∧ d.r₁ = d.M) (z : ℕ) :
    Nonempty (D5 A (List.replicate z 0 ++ B)) := by
  rcases h with ⟨d, _, hr1⟩
  have h0 : d.reflect.r₁ = 0 := by simp [D5.reflect, hr1]
  exact ⟨d.reflect.addLeavesB h0 z⟩

lemma d5_add_B_branch {A B : List ℕ} (h : ∃ d : D5 A B, d.r₀ = 0 ∧ d.r₁ = d.M) (z b : ℕ) :
    Nonempty (D5 A (b :: List.replicate z 0 ++ B)) := by
  rcases h with ⟨d, _, hr1⟩
  have h0 : d.reflect.r₁ = 0 := by simp [D5.reflect, hr1]
  let d1 := d.reflect.addLeavesB h0 z
  have h1 : d1.r₁ = 0 := rfl
  exact ⟨d1.attachBranchB h1 b⟩

lemma altAlloc_B4_T1T2 {E_front O E_rem : List ℕ} {r z s : ℕ}
    (hlen : (E_front ++ O ++ E_rem ++ List.replicate z 0).length = 2 * s + 1)
    (hEf_len : E_front.length = 4 * r)
    (hEf : ∀ x ∈ E_front, 2 ≤ x ∧ x % 2 = 0)
    (hO : ∀ x ∈ O, x % 2 = 1) (hEr : ∀ x ∈ E_rem, 2 ≤ x ∧ x % 2 = 0)
    (hpos_rem : r = 0 ∨ 1 ≤ O.length + E_rem.length) :
    Nonempty (AltAlloc (E_front ++ O ++ E_rem ++ List.replicate z 0) s) := by
  rcases hpos_rem with rfl | hrem
  · have hnil : E_front = [] := List.eq_nil_of_length_eq_zero (by simpa using hEf_len)
    subst hnil; simpa using altAlloc_T1T2 (by simpa using hlen) hO hEr
  · let counts := E_front ++ O ++ E_rem ++ List.replicate z 0
    have hclen : counts.length = 4 * r + O.length + E_rem.length + z := by
      simp [counts, hEf_len]; omega
    have hdrop_eq : counts.drop (4 * r) = O ++ E_rem ++ List.replicate z 0 := by
      simp only [counts, List.append_assoc]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hEf_len,
        Nat.sub_self, List.nil_append, List.drop_zero]
    have hrem_pos : 1 ≤ (counts.drop (4 * r)).sum := by
      rw [hdrop_eq]
      rcases O with _ | ⟨o0, Ot⟩
      · rcases E_rem with _ | ⟨e0, Et⟩
        · simp at hrem
        · have := (hEr e0 (by simp)).1; simp; omega
      · have := hO o0 (by simp); simp; omega
    have hsum_pos : 1 ≤ counts.sum := by
      have h1 : counts.sum = (counts.take (4 * r)).sum + (counts.drop (4 * r)).sum := by
        rw [← List.sum_append, List.take_append_drop]
      omega
    have ap0 : AltPrefix counts s 0 := AltPrefix.init counts s hlen hsum_pos
    have hlt4r : 4 * r < counts.length := by omega
    obtain ⟨ap1⟩ := altPrefix_B4_loop r 0 ap0 (by simpa using hlt4r) (fun j hj => by
      have hget : ∀ d (hd : d < 4), counts[0 + 4 * j + d]'(by omega) = E_front[4 * j + d]'(by omega) := fun d hd => by
        simp only [counts, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
        simp
      have e0 : counts[0 + 4 * j]'(by omega) = E_front[4 * j]'(by omega) := by simpa using hget 0 (by omega)
      have e1 : counts[0 + 4 * j + 1]'(by omega) = E_front[4 * j + 1]'(by omega) := hget 1 (by omega)
      have e2 : counts[0 + 4 * j + 2]'(by omega) = E_front[4 * j + 2]'(by omega) := hget 2 (by omega)
      have e3 : counts[0 + 4 * j + 3]'(by omega) = E_front[4 * j + 3]'(by omega) := hget 3 (by omega)
      have g0 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j) (by omega))
      have g1 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 1) (by omega))
      have g2 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 2) (by omega))
      have g3 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 3) (by omega))
      exact ⟨e0 ▸ g0, e1 ▸ g1.2, e2 ▸ g2.2, e3 ▸ g3⟩)
      (by simpa using hrem_pos)
    have ap1' : AltPrefix counts s (4 * r) := by rwa [Nat.zero_add] at ap1
    refine AltPrefix.finishT1T2 (counts := counts) (counts.length - 4 * r) (4 * r) ap1' rfl ?_
    have hclass : ∀ (k : ℕ) (hk : k < counts.length), 4 * r ≤ k →
        (k - 4 * r < O.length → counts[k] % 2 = 1) ∧
        (O.length ≤ k - 4 * r → k - 4 * r < O.length + E_rem.length → 2 ≤ counts[k] ∧ counts[k] % 2 = 0) ∧
        (O.length + E_rem.length ≤ k - 4 * r → counts[k] = 0) := by
      intro k hk hkle
      have hkd : k - 4 * r < (O ++ E_rem ++ List.replicate z 0).length := by simp; omega
      have hck : counts[k] = (O ++ E_rem ++ List.replicate z 0)[k - 4 * r]'hkd := by
        have h1 : (counts.drop (4 * r))[k - 4 * r]'(by simp; omega) = counts[4 * r + (k - 4 * r)]'(by omega) :=
          List.getElem_drop
        simp only [Nat.add_sub_cancel' hkle] at h1
        rw [← h1]; simp [hdrop_eq]
      rw [hck]
      refine ⟨?_, ?_, ?_⟩
      · intro h1; simp only [List.append_assoc, List.getElem_append_left h1]; exact hO _ (List.getElem_mem _)
      · intro h1 h2
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        exact hEr _ (List.getElem_mem _)
      · intro h1
        rw [List.getElem_append_right (by simp; omega)]
        simp
    intro i hi hle
    constructor
    · intro h0
      rw [drop_sum_zero_iff]
      intro j hj hjle
      have hi_ge : O.length + E_rem.length ≤ i - 4 * r := by
        by_contra hlt
        by_cases h1 : i - 4 * r < O.length
        · have := (hclass i hi hle).1 h1; omega
        · have := (hclass i hi hle).2.1 (by omega) (by omega); omega
      exact (hclass j hj (by omega)).2.2 (by omega)
    · intro hev j hj hjle
      have hi_ge : O.length ≤ i - 4 * r := by
        by_contra hlt
        have := (hclass i hi hle).1 (by omega); omega
      by_cases h2 : j - 4 * r < O.length + E_rem.length
      · exact ((hclass j hj (by omega)).2.1 (by omega) h2).2
      · rw [(hclass j hj (by omega)).2.2 (by omega)]

lemma altAlloc_B4_mixed_OZ {E_front O : List ℕ} {e0 m1 m2 e3 r z s : ℕ}
    (hlen : (E_front ++ [e0, m1, m2, e3] ++ O ++ List.replicate z 0).length = 2 * s + 1)
    (hEf_len : E_front.length = 4 * r)
    (hEf : ∀ x ∈ E_front, 2 ≤ x ∧ x % 2 = 0)
    (he0 : 2 ≤ e0 ∧ e0 % 2 = 0) (hm1 : m1 % 2 = 0) (hm2 : m2 % 2 = 0) (he3 : 2 ≤ e3 ∧ e3 % 2 = 0)
    (hO : ∀ x ∈ O, x % 2 = 1) (hO_pos : 1 ≤ O.length) :
    Nonempty (AltAlloc (E_front ++ [e0, m1, m2, e3] ++ O ++ List.replicate z 0) s) := by
  let counts := E_front ++ [e0, m1, m2, e3] ++ O ++ List.replicate z 0
  have hclen : counts.length = 4 * (r + 1) + O.length + z := by simp [counts, hEf_len]; omega
  have hdrop_eq : counts.drop (4 * (r + 1)) = O ++ List.replicate z 0 := by
    have heq : counts = (E_front ++ [e0, m1, m2, e3]) ++ (O ++ List.replicate z 0) := by
      simp [counts, List.append_assoc]
    rw [heq, List.drop_append]
    have hl : (E_front ++ [e0, m1, m2, e3]).length = 4 * (r + 1) := by simp [hEf_len]; omega
    rw [List.drop_eq_nil_of_le (by omega), hl, Nat.sub_self, List.nil_append, List.drop_zero]
  have hrem_pos : 1 ≤ (counts.drop (4 * (r + 1))).sum := by
    rw [hdrop_eq]
    rcases O with _ | ⟨o0, _⟩
    · simp at hO_pos
    · have := hO o0 (by simp); simp; omega
  have hsum_pos : 1 ≤ counts.sum := by
    have h1 : counts.sum = (counts.take (4 * (r + 1))).sum + (counts.drop (4 * (r + 1))).sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega
  have ap0 : AltPrefix counts s 0 := AltPrefix.init counts s hlen hsum_pos
  obtain ⟨ap1⟩ := altPrefix_B4_loop (r + 1) 0 ap0 (by omega) (fun j hj => by
    by_cases hjr : j < r
    · have hget : ∀ d (hd : d < 4), counts[0 + 4 * j + d]'(by omega) = E_front[4 * j + d]'(by omega) := fun d hd => by
        simp only [counts, List.append_assoc]
        rw [List.getElem_append_left (by omega)]; simp
      have e0 : counts[0 + 4 * j]'(by omega) = E_front[4 * j]'(by omega) := by simpa using hget 0 (by omega)
      have e1 : counts[0 + 4 * j + 1]'(by omega) = E_front[4 * j + 1]'(by omega) := hget 1 (by omega)
      have e2 : counts[0 + 4 * j + 2]'(by omega) = E_front[4 * j + 2]'(by omega) := hget 2 (by omega)
      have e3 : counts[0 + 4 * j + 3]'(by omega) = E_front[4 * j + 3]'(by omega) := hget 3 (by omega)
      have g0 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j) (by omega))
      have g1 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 1) (by omega))
      have g2 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 2) (by omega))
      have g3 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 3) (by omega))
      exact ⟨e0 ▸ g0, e1 ▸ g1.2, e2 ▸ g2.2, e3 ▸ g3⟩
    · have hj_eq : j = r := by omega
      subst hj_eq
      have hget : ∀ d (hd : d < 4), counts[0 + 4 * j + d]'(by omega) = ([e0, m1, m2, e3] : List ℕ)[d]'(by simp; omega) := fun d hd => by
        simp only [counts, List.append_assoc]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
        simp [hEf_len]
      have g0 : counts[4 * j]'(by omega) = e0 := by simpa using hget 0 (by omega)
      have g1 : counts[4 * j + 1]'(by omega) = m1 := by simpa using hget 1 (by omega)
      have g2 : counts[4 * j + 2]'(by omega) = m2 := by simpa using hget 2 (by omega)
      have g3 : counts[4 * j + 3]'(by omega) = e3 := by simpa using hget 3 (by omega)
      exact ⟨by simpa [g0] using he0, by simpa [g1] using hm1,
        by simpa [g2] using hm2, by simpa [g3] using he3⟩)
    (by simpa using hrem_pos)
  have ap1' : AltPrefix counts s (4 * (r + 1)) := by rwa [Nat.zero_add] at ap1
  refine AltPrefix.finishT1T2 (counts := counts) (counts.length - 4 * (r + 1)) (4 * (r + 1)) ap1' rfl ?_
  have hclass : ∀ (k : ℕ) (hk : k < counts.length), 4 * (r + 1) ≤ k →
      (k - 4 * (r + 1) < O.length → counts[k] % 2 = 1) ∧
      (O.length ≤ k - 4 * (r + 1) → counts[k] = 0) := by
    intro k hk hkle
    have hkd : k - 4 * (r + 1) < (O ++ List.replicate z 0).length := by simp; omega
    have hck : counts[k] = (O ++ List.replicate z 0)[k - 4 * (r + 1)]'hkd := by
      have h1 : (counts.drop (4 * (r + 1)))[k - 4 * (r + 1)]'(by simp; omega) =
          counts[4 * (r + 1) + (k - 4 * (r + 1))]'(by omega) := List.getElem_drop
      simp only [Nat.add_sub_cancel' hkle] at h1
      rw [← h1]; simp [hdrop_eq]
    rw [hck]
    exact ⟨fun h1 => by rw [List.getElem_append_left h1]; exact hO _ (List.getElem_mem _),
           fun h1 => by rw [List.getElem_append_right h1]; simp⟩
  intro i hi hle
  constructor
  · intro h0
    rw [drop_sum_zero_iff]
    intro j hj hjle
    have hi_ge : O.length ≤ i - 4 * (r + 1) := by
      by_contra hlt; have := (hclass i hi hle).1 (by omega); omega
    exact (hclass j hj (by omega)).2 (by omega)
  · intro hev j hj hjle
    have hi_ge : O.length ≤ i - 4 * (r + 1) := by
      by_contra hlt; have := (hclass i hi hle).1 (by omega); omega
    rw [(hclass j hj (by omega)).2 (by omega)]

lemma altAlloc_B4_B1_S4 {E_front O_pref : List ℕ} {e0 e1 c2 o3 r z s : ℕ}
    (hlen : (E_front ++ O_pref ++ [e0, e1, c2, o3] ++ List.replicate z 0).length = 2 * s + 1)
    (hEf_len : E_front.length = 4 * r)
    (hEf : ∀ x ∈ E_front, 2 ≤ x ∧ x % 2 = 0) (hOp : ∀ x ∈ O_pref, x % 2 = 1)
    (he0 : 2 ≤ e0 ∧ e0 % 2 = 0) (he1 : e1 % 2 = 0) (hc2 : 1 ≤ c2) (ho3 : o3 % 2 = 1) :
    Nonempty (AltAlloc (E_front ++ O_pref ++ [e0, e1, c2, o3] ++ List.replicate z 0) s) := by
  let counts := E_front ++ O_pref ++ [e0, e1, c2, o3] ++ List.replicate z 0
  have hclen : counts.length = 4 * r + O_pref.length + 4 + z := by simp [counts, hEf_len]; omega
  let pos := 4 * r + O_pref.length
  have hdrop_pos : counts.drop pos = [e0, e1, c2, o3] ++ List.replicate z 0 := by
    have heq : counts = (E_front ++ O_pref) ++ ([e0, e1, c2, o3] ++ List.replicate z 0) := by
      simp [counts, List.append_assoc]
    rw [heq, List.drop_append]
    have hl : (E_front ++ O_pref).length = pos := by simp [pos, hEf_len]
    rw [List.drop_eq_nil_of_le (by omega), hl, Nat.sub_self, List.nil_append, List.drop_zero]
  have hdrop4 : counts.drop (pos + 4) = List.replicate z 0 := by
    have heq : counts = (E_front ++ O_pref ++ [e0, e1, c2, o3]) ++ List.replicate z 0 := rfl
    rw [heq, List.drop_append]
    have hl : (E_front ++ O_pref ++ [e0, e1, c2, o3]).length = pos + 4 := by simp [pos, hEf_len]; omega
    rw [List.drop_eq_nil_of_le (by omega), hl, Nat.sub_self, List.nil_append, List.drop_zero]
  have hrem_pos : 1 ≤ (counts.drop pos).sum := by rw [hdrop_pos]; simp; omega
  have hrem_4r : 1 ≤ (counts.drop (4 * r)).sum := by
    have h1 : (counts.drop (4 * r)).sum =
        ((counts.drop (4 * r)).take O_pref.length).sum + ((counts.drop (4 * r)).drop O_pref.length).sum := by
      rw [← List.sum_append, List.take_append_drop]
    rw [List.drop_drop] at h1
    dsimp only [pos] at hrem_pos; omega
  have hsum_pos : 1 ≤ counts.sum := by
    have h1 : counts.sum = (counts.take pos).sum + (counts.drop pos).sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega
  have ap0 : AltPrefix counts s 0 := AltPrefix.init counts s hlen hsum_pos
  obtain ⟨ap1⟩ := altPrefix_B4_loop r 0 ap0 (by omega) (fun j hj => by
    have hget : ∀ d (hd : d < 4), counts[0 + 4 * j + d]'(by omega) = E_front[4 * j + d]'(by omega) := fun d hd => by
      simp only [counts, List.append_assoc]; rw [List.getElem_append_left (by omega)]; simp
    have e0 : counts[0 + 4 * j]'(by omega) = E_front[4 * j]'(by omega) := by simpa using hget 0 (by omega)
    have e1 : counts[0 + 4 * j + 1]'(by omega) = E_front[4 * j + 1]'(by omega) := hget 1 (by omega)
    have e2 : counts[0 + 4 * j + 2]'(by omega) = E_front[4 * j + 2]'(by omega) := hget 2 (by omega)
    have e3 : counts[0 + 4 * j + 3]'(by omega) = E_front[4 * j + 3]'(by omega) := hget 3 (by omega)
    have g0 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j) (by omega))
    have g1 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 1) (by omega))
    have g2 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 2) (by omega))
    have g3 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 3) (by omega))
    exact ⟨e0 ▸ g0, e1 ▸ g1.2, e2 ▸ g2.2, e3 ▸ g3⟩)
    (by simpa using hrem_4r)
  have ap1' : AltPrefix counts s (4 * r) := by rwa [Nat.zero_add] at ap1
  obtain ⟨ap2⟩ := altPrefix_B1_loop O_pref.length (4 * r) ap1' (by omega) (fun i h1 h2 => by
    have hget : counts[i]'(by omega) = O_pref[i - 4 * r]'(by omega) := by
      simp only [counts, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp [hEf_len]
    rw [hget]; exact hOp _ (List.getElem_mem _)) (by simpa [pos] using hrem_pos)
  have hsuf : ∀ d (hd : d < 4), counts[pos + d]'(by omega) = ([e0, e1, c2, o3] : List ℕ)[d]'(by simp; omega) := fun d hd => by
    have h1 : (counts.drop pos)[d]'(by rw [hdrop_pos]; simp; omega) = counts[pos + d]'(by omega) := List.getElem_drop
    rw [← h1]; simp only [hdrop_pos]; rw [List.getElem_append_left (by simp; omega)]
  have s0 : counts[pos]'(by omega) = e0 := by simpa using hsuf 0 (by omega)
  have s1 : counts[pos + 1]'(by omega) = e1 := by simpa using hsuf 1 (by omega)
  have s2 : counts[pos + 2]'(by omega) = c2 := by simpa using hsuf 2 (by omega)
  have s3 : counts[pos + 3]'(by omega) = o3 := by simpa using hsuf 3 (by omega)
  refine ap2.finishS4 (by omega)
    (by simpa [pos, s0] using he0) (by simpa [pos, s1] using he1)
    (by simpa [pos, s2] using hc2) (by simpa [pos, s3] using ho3)
    (by rw [hdrop4]; simp)

lemma altAlloc_B1_B4_S4 {O_pref E_front : List ℕ} {e0 e1 c2 o3 r z s : ℕ}
    (hlen : (O_pref ++ E_front ++ [e0, e1, c2, o3] ++ List.replicate z 0).length = 2 * s + 1)
    (hEf_len : E_front.length = 4 * r)
    (hOp : ∀ x ∈ O_pref, x % 2 = 1) (hEf : ∀ x ∈ E_front, 2 ≤ x ∧ x % 2 = 0)
    (he0 : 2 ≤ e0 ∧ e0 % 2 = 0) (he1 : e1 % 2 = 0) (hc2 : 1 ≤ c2) (ho3 : o3 % 2 = 1) :
    Nonempty (AltAlloc (O_pref ++ E_front ++ [e0, e1, c2, o3] ++ List.replicate z 0) s) := by
  let counts := O_pref ++ E_front ++ [e0, e1, c2, o3] ++ List.replicate z 0
  have hclen : counts.length = O_pref.length + 4 * r + 4 + z := by simp [counts, hEf_len]; omega
  let pos := O_pref.length + 4 * r
  have hdrop_pos : counts.drop pos = [e0, e1, c2, o3] ++ List.replicate z 0 := by
    have heq : counts = (O_pref ++ E_front) ++ ([e0, e1, c2, o3] ++ List.replicate z 0) := by
      simp [counts, List.append_assoc]
    rw [heq, List.drop_append]
    have hl : (O_pref ++ E_front).length = pos := by simp [pos, hEf_len]
    rw [List.drop_eq_nil_of_le (by omega), hl, Nat.sub_self, List.nil_append, List.drop_zero]
  have hdrop4 : counts.drop (pos + 4) = List.replicate z 0 := by
    have heq : counts = (O_pref ++ E_front ++ [e0, e1, c2, o3]) ++ List.replicate z 0 := rfl
    rw [heq, List.drop_append]
    have hl : (O_pref ++ E_front ++ [e0, e1, c2, o3]).length = pos + 4 := by simp [pos, hEf_len]; omega
    rw [List.drop_eq_nil_of_le (by omega), hl, Nat.sub_self, List.nil_append, List.drop_zero]
  have hrem_pos : 1 ≤ (counts.drop pos).sum := by rw [hdrop_pos]; simp; omega
  have hrem_op : 1 ≤ (counts.drop O_pref.length).sum := by
    have h1 : (counts.drop O_pref.length).sum =
        ((counts.drop O_pref.length).take (4 * r)).sum + ((counts.drop O_pref.length).drop (4 * r)).sum := by
      rw [← List.sum_append, List.take_append_drop]
    rw [List.drop_drop] at h1
    dsimp only [pos] at hrem_pos; omega
  have hsum_pos : 1 ≤ counts.sum := by
    have h1 : counts.sum = (counts.take pos).sum + (counts.drop pos).sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega
  have ap0 : AltPrefix counts s 0 := AltPrefix.init counts s hlen hsum_pos
  obtain ⟨ap1⟩ := altPrefix_B1_loop O_pref.length 0 ap0 (by omega) (fun i h1 h2 => by
    have hget : counts[i]'(by omega) = O_pref[i]'(by omega) := by
      simp only [counts, List.append_assoc]; rw [List.getElem_append_left (by omega)]
    rw [hget]; exact hOp _ (List.getElem_mem _)) (by simpa using hrem_op)
  have ap1' : AltPrefix counts s O_pref.length := by rwa [Nat.zero_add] at ap1
  obtain ⟨ap2⟩ := altPrefix_B4_loop r O_pref.length ap1' (by omega) (fun j hj => by
    have hget : ∀ d (hd : d < 4), counts[O_pref.length + 4 * j + d]'(by omega) = E_front[4 * j + d]'(by omega) := fun d hd => by
      simp only [counts, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp [Nat.add_assoc]
    have e0 : counts[O_pref.length + 4 * j]'(by omega) = E_front[4 * j]'(by omega) := by simpa using hget 0 (by omega)
    have e1 : counts[O_pref.length + 4 * j + 1]'(by omega) = E_front[4 * j + 1]'(by omega) := hget 1 (by omega)
    have e2 : counts[O_pref.length + 4 * j + 2]'(by omega) = E_front[4 * j + 2]'(by omega) := hget 2 (by omega)
    have e3 : counts[O_pref.length + 4 * j + 3]'(by omega) = E_front[4 * j + 3]'(by omega) := hget 3 (by omega)
    have g0 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j) (by omega))
    have g1 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 1) (by omega))
    have g2 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 2) (by omega))
    have g3 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 3) (by omega))
    exact ⟨e0 ▸ g0, e1 ▸ g1.2, e2 ▸ g2.2, e3 ▸ g3⟩)
    (by simpa [pos] using hrem_pos)
  have hsuf : ∀ d (hd : d < 4), counts[pos + d]'(by omega) = ([e0, e1, c2, o3] : List ℕ)[d]'(by simp; omega) := fun d hd => by
    have h1 : (counts.drop pos)[d]'(by rw [hdrop_pos]; simp; omega) = counts[pos + d]'(by omega) := List.getElem_drop
    rw [← h1]; simp only [hdrop_pos]; rw [List.getElem_append_left (by simp; omega)]
  have s0 : counts[pos]'(by omega) = e0 := by simpa using hsuf 0 (by omega)
  have s1 : counts[pos + 1]'(by omega) = e1 := by simpa using hsuf 1 (by omega)
  have s2 : counts[pos + 2]'(by omega) = c2 := by simpa using hsuf 2 (by omega)
  have s3 : counts[pos + 3]'(by omega) = o3 := by simpa using hsuf 3 (by omega)
  refine ap2.finishS4 (by omega)
    (by simpa [pos, s0] using he0) (by simpa [pos, s1] using he1)
    (by simpa [pos, s2] using hc2) (by simpa [pos, s3] using ho3)
    (by rw [hdrop4]; simp)

lemma altAlloc_B1_B4_S5 {O_pref E_front : List ℕ} {e0 o1 o2 o3 o4 r z s : ℕ}
    (hlen : (O_pref ++ E_front ++ [e0, o1, o2, o3, o4] ++ List.replicate z 0).length = 2 * s + 1)
    (hEf_len : E_front.length = 4 * r)
    (hOp : ∀ x ∈ O_pref, x % 2 = 1) (hEf : ∀ x ∈ E_front, 2 ≤ x ∧ x % 2 = 0)
    (he0 : 2 ≤ e0 ∧ e0 % 2 = 0) (ho1 : o1 % 2 = 1) (ho2 : o2 % 2 = 1)
    (ho3 : o3 % 2 = 1) (ho4 : 1 ≤ o4) :
    Nonempty (AltAlloc (O_pref ++ E_front ++ [e0, o1, o2, o3, o4] ++ List.replicate z 0) s) := by
  let counts := O_pref ++ E_front ++ [e0, o1, o2, o3, o4] ++ List.replicate z 0
  have hclen : counts.length = O_pref.length + 4 * r + 5 + z := by simp [counts, hEf_len]; omega
  let pos := O_pref.length + 4 * r
  have hdrop_pos : counts.drop pos = [e0, o1, o2, o3, o4] ++ List.replicate z 0 := by
    have heq : counts = (O_pref ++ E_front) ++ ([e0, o1, o2, o3, o4] ++ List.replicate z 0) := by
      simp [counts, List.append_assoc]
    rw [heq, List.drop_append]
    have hl : (O_pref ++ E_front).length = pos := by simp [pos, hEf_len]
    rw [List.drop_eq_nil_of_le (by omega), hl, Nat.sub_self, List.nil_append, List.drop_zero]
  have hdrop5 : counts.drop (pos + 5) = List.replicate z 0 := by
    have heq : counts = (O_pref ++ E_front ++ [e0, o1, o2, o3, o4]) ++ List.replicate z 0 := rfl
    rw [heq, List.drop_append]
    have hl : (O_pref ++ E_front ++ [e0, o1, o2, o3, o4]).length = pos + 5 := by simp [pos, hEf_len]; omega
    rw [List.drop_eq_nil_of_le (by omega), hl, Nat.sub_self, List.nil_append, List.drop_zero]
  have hrem_pos : 1 ≤ (counts.drop pos).sum := by rw [hdrop_pos]; simp; omega
  have hrem_op : 1 ≤ (counts.drop O_pref.length).sum := by
    have h1 : (counts.drop O_pref.length).sum =
        ((counts.drop O_pref.length).take (4 * r)).sum + ((counts.drop O_pref.length).drop (4 * r)).sum := by
      rw [← List.sum_append, List.take_append_drop]
    rw [List.drop_drop] at h1
    dsimp only [pos] at hrem_pos; omega
  have hsum_pos : 1 ≤ counts.sum := by
    have h1 : counts.sum = (counts.take pos).sum + (counts.drop pos).sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega
  have ap0 : AltPrefix counts s 0 := AltPrefix.init counts s hlen hsum_pos
  obtain ⟨ap1⟩ := altPrefix_B1_loop O_pref.length 0 ap0 (by omega) (fun i h1 h2 => by
    have hget : counts[i]'(by omega) = O_pref[i]'(by omega) := by
      simp only [counts, List.append_assoc]; rw [List.getElem_append_left (by omega)]
    rw [hget]; exact hOp _ (List.getElem_mem _)) (by simpa using hrem_op)
  have ap1' : AltPrefix counts s O_pref.length := by rwa [Nat.zero_add] at ap1
  obtain ⟨ap2⟩ := altPrefix_B4_loop r O_pref.length ap1' (by omega) (fun j hj => by
    have hget : ∀ d (hd : d < 4), counts[O_pref.length + 4 * j + d]'(by omega) = E_front[4 * j + d]'(by omega) := fun d hd => by
      simp only [counts, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp [Nat.add_assoc]
    have e0 : counts[O_pref.length + 4 * j]'(by omega) = E_front[4 * j]'(by omega) := by simpa using hget 0 (by omega)
    have e1 : counts[O_pref.length + 4 * j + 1]'(by omega) = E_front[4 * j + 1]'(by omega) := hget 1 (by omega)
    have e2 : counts[O_pref.length + 4 * j + 2]'(by omega) = E_front[4 * j + 2]'(by omega) := hget 2 (by omega)
    have e3 : counts[O_pref.length + 4 * j + 3]'(by omega) = E_front[4 * j + 3]'(by omega) := hget 3 (by omega)
    have g0 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j) (by omega))
    have g1 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 1) (by omega))
    have g2 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 2) (by omega))
    have g3 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 3) (by omega))
    exact ⟨e0 ▸ g0, e1 ▸ g1.2, e2 ▸ g2.2, e3 ▸ g3⟩)
    (by simpa [pos] using hrem_pos)
  have hsuf : ∀ d (hd : d < 5), counts[pos + d]'(by omega) = ([e0, o1, o2, o3, o4] : List ℕ)[d]'(by simp; omega) := fun d hd => by
    have h1 : (counts.drop pos)[d]'(by rw [hdrop_pos]; simp; omega) = counts[pos + d]'(by omega) := List.getElem_drop
    rw [← h1]; simp only [hdrop_pos]; rw [List.getElem_append_left (by simp; omega)]
  have s0 : counts[pos]'(by omega) = e0 := by simpa using hsuf 0 (by omega)
  have s1 : counts[pos + 1]'(by omega) = o1 := by simpa using hsuf 1 (by omega)
  have s2 : counts[pos + 2]'(by omega) = o2 := by simpa using hsuf 2 (by omega)
  have s3 : counts[pos + 3]'(by omega) = o3 := by simpa using hsuf 3 (by omega)
  have s4 : counts[pos + 4]'(by omega) = o4 := by simpa using hsuf 4 (by omega)
  refine ap2.finishS5 (by omega)
    (by simpa [pos, s0] using he0) (by simpa [pos, s1] using ho1)
    (by simpa [pos, s2] using ho2) (by simpa [pos, s3] using ho3)
    (by simpa [pos, s4] using ho4)
    (by rw [hdrop5]; simp)

lemma altAlloc_B4_S7 {E_front : List ℕ} {e0 e1 o2 e3 e4 e5 o6 r z s : ℕ}
    (hlen : (E_front ++ [e0, e1, o2, e3, e4, e5, o6] ++ List.replicate z 0).length = 2 * s + 1)
    (hEf_len : E_front.length = 4 * r)
    (hEf : ∀ x ∈ E_front, 2 ≤ x ∧ x % 2 = 0)
    (he0 : 2 ≤ e0 ∧ e0 % 2 = 0) (he1 : 2 ≤ e1 ∧ e1 % 2 = 0) (ho2 : o2 % 2 = 1)
    (he3 : 2 ≤ e3 ∧ e3 % 2 = 0) (he4 : 2 ≤ e4 ∧ e4 % 2 = 0) (he5 : 2 ≤ e5 ∧ e5 % 2 = 0)
    (ho6 : o6 % 2 = 1) :
    Nonempty (AltAlloc (E_front ++ [e0, e1, o2, e3, e4, e5, o6] ++ List.replicate z 0) s) := by
  let counts := E_front ++ [e0, e1, o2, e3, e4, e5, o6] ++ List.replicate z 0
  have hclen : counts.length = 4 * r + 7 + z := by simp [counts, hEf_len]; omega
  let pos := 4 * r
  have hdrop_pos : counts.drop pos = [e0, e1, o2, e3, e4, e5, o6] ++ List.replicate z 0 := by
    simp only [counts, List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hEf_len, Nat.sub_self, List.nil_append, List.drop_zero]
  have hdrop7 : counts.drop (pos + 7) = List.replicate z 0 := by
    have heq : counts = (E_front ++ [e0, e1, o2, e3, e4, e5, o6]) ++ List.replicate z 0 := rfl
    rw [heq, List.drop_append]
    have hl : (E_front ++ [e0, e1, o2, e3, e4, e5, o6]).length = pos + 7 := by simp [pos, hEf_len]
    rw [List.drop_eq_nil_of_le (by omega), hl, Nat.sub_self, List.nil_append, List.drop_zero]
  have hrem_pos : 1 ≤ (counts.drop pos).sum := by rw [hdrop_pos]; simp; omega
  have hsum_pos : 1 ≤ counts.sum := by
    have h1 : counts.sum = (counts.take pos).sum + (counts.drop pos).sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega
  have ap0 : AltPrefix counts s 0 := AltPrefix.init counts s hlen hsum_pos
  obtain ⟨ap1⟩ := altPrefix_B4_loop r 0 ap0 (by omega) (fun j hj => by
    have hget : ∀ d (hd : d < 4), counts[0 + 4 * j + d]'(by omega) = E_front[4 * j + d]'(by omega) := fun d hd => by
      simp only [counts, List.append_assoc]; rw [List.getElem_append_left (by omega)]; simp
    have e0 : counts[0 + 4 * j]'(by omega) = E_front[4 * j]'(by omega) := by simpa using hget 0 (by omega)
    have e1 : counts[0 + 4 * j + 1]'(by omega) = E_front[4 * j + 1]'(by omega) := hget 1 (by omega)
    have e2 : counts[0 + 4 * j + 2]'(by omega) = E_front[4 * j + 2]'(by omega) := hget 2 (by omega)
    have e3 : counts[0 + 4 * j + 3]'(by omega) = E_front[4 * j + 3]'(by omega) := hget 3 (by omega)
    have g0 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j) (by omega))
    have g1 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 1) (by omega))
    have g2 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 2) (by omega))
    have g3 := hEf _ (List.getElem_mem (l := E_front) (n := 4 * j + 3) (by omega))
    exact ⟨e0 ▸ g0, e1 ▸ g1.2, e2 ▸ g2.2, e3 ▸ g3⟩)
    (by simpa [pos] using hrem_pos)
  have ap1' : AltPrefix counts s pos := by rwa [Nat.zero_add] at ap1
  have hsuf : ∀ d (hd : d < 7), counts[pos + d]'(by omega) = ([e0, e1, o2, e3, e4, e5, o6] : List ℕ)[d]'(by simp; omega) := fun d hd => by
    have h1 : (counts.drop pos)[d]'(by rw [hdrop_pos]; simp; omega) = counts[pos + d]'(by omega) := List.getElem_drop
    rw [← h1]; simp only [hdrop_pos]; rw [List.getElem_append_left (by simp; omega)]
  have s0 : counts[pos]'(by omega) = e0 := by simpa using hsuf 0 (by omega)
  have s1 : counts[pos + 1]'(by omega) = e1 := by simpa using hsuf 1 (by omega)
  have s2 : counts[pos + 2]'(by omega) = o2 := by simpa using hsuf 2 (by omega)
  have s3 : counts[pos + 3]'(by omega) = e3 := by simpa using hsuf 3 (by omega)
  have s4 : counts[pos + 4]'(by omega) = e4 := by simpa using hsuf 4 (by omega)
  have s5 : counts[pos + 5]'(by omega) = e5 := by simpa using hsuf 5 (by omega)
  have s6 : counts[pos + 6]'(by omega) = o6 := by simpa using hsuf 6 (by omega)
  refine ap1'.finishS7 (by omega)
    (by simpa [pos, s0] using he0) (by simpa [pos, s1] using he1)
    (by simpa [pos, s2] using ho2) (by simpa [pos, s3] using he3)
    (by simpa [pos, s4] using he4) (by simpa [pos, s5] using he5)
    (by simpa [pos, s6] using ho6)
    (by rw [hdrop7]; simp)

lemma m1TP {A_out B_out : List ℕ} {tagged : List (Bool × ℕ × ℕ)} {last : ℕ}
    (aa : AltAlloc (tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [last]) tagged.length)
    (hA : ((tagged.filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [last]).Perm A_out)
    (hB : ((tagged.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2])).Perm B_out) :
    ∃ d : D5 A_out B_out, d.r₀ = 0 ∧ d.r₁ = d.M := by
  rcases method1_of_tagged aa with ⟨d, hr0, hr1⟩
  exact ⟨d.perm hA hB, hr0, hr1⟩

lemma d5_r0_r1_swap {A B : List ℕ} (h : ∃ d : D5 A B, d.r₀ = 0 ∧ d.r₁ = d.M) :
    ∃ d : D5 B A, d.r₀ = 0 ∧ d.r₁ = d.M := by
  rcases h with ⟨d, hr0, hr1⟩
  exact ⟨d.reflect.swap, by simp [D5.reflect, D5.swap, hr1], by simp [D5.reflect, D5.swap, hr0]⟩

lemma lsL {P : ℕ → Prop} {L : List ℕ} (hL : ∀ x ∈ L, P x) (hlen : 1 ≤ L.length) :
    ∃ (L' : List ℕ) (a : ℕ), L = L' ++ [a] ∧ L'.length = L.length - 1 ∧ P a ∧ ∀ x ∈ L', P x := by
  refine ⟨L.take (L.length - 1), L[L.length - 1]'(by omega), ?_, by simp,
    hL _ (List.getElem_mem _), fun x hx => hL x (List.mem_of_mem_take hx)⟩
  have h1 := (List.take_append_drop (L.length - 1) L).symm
  have hd : L.drop (L.length - 1) = [L[L.length - 1]'(by omega)] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    have hi0 : i = 0 := by simp at hi2; omega
    subst hi0; simp [List.getElem_drop]
  rwa [hd] at h1

lemma lsF {P : ℕ → Prop} {L : List ℕ} (hL : ∀ x ∈ L, P x) (hlen : 1 ≤ L.length) :
    ∃ (a : ℕ) (L' : List ℕ), L = a :: L' ∧ L'.length = L.length - 1 ∧ P a ∧ ∀ x ∈ L', P x := by
  rcases L with _ | ⟨a, L'⟩
  · simp at hlen
  · exact ⟨a, L', rfl, by simp, hL a (by simp), fun x hx => hL x (by simp [hx])⟩

lemma lsFL {P : ℕ → Prop} {L : List ℕ} (hL : ∀ x ∈ L, P x) (hlen : 2 ≤ L.length) :
    ∃ (a : ℕ) (L' : List ℕ) (b : ℕ), L = a :: (L' ++ [b]) ∧ L'.length = L.length - 2 ∧
      P a ∧ P b ∧ ∀ x ∈ L', P x := by
  rcases lsF hL (by omega) with ⟨a, t, rfl, htlen, ha, ht⟩
  rcases lsL ht (by omega) with ⟨L', b, rfl, hL'len, hb, hL'⟩
  exact ⟨a, L', b, rfl, by simp, ha, hb, hL'⟩

lemma lsL2 {P : ℕ → Prop} {L : List ℕ} (hL : ∀ x ∈ L, P x) (hlen : 2 ≤ L.length) :
    ∃ (L' : List ℕ) (a b : ℕ), L = L' ++ [a, b] ∧ L'.length = L.length - 2 ∧
      P a ∧ P b ∧ ∀ x ∈ L', P x := by
  rcases lsL hL (by omega) with ⟨t, b, rfl, htlen, hb, ht⟩
  rcases lsL ht (by omega) with ⟨L', a, rfl, hL'len, ha, hL'⟩
  exact ⟨L', a, b, by simp [List.append_assoc], by simp, ha, hb, hL'⟩

lemma lsL3 {P : ℕ → Prop} {L : List ℕ} (hL : ∀ x ∈ L, P x) (hlen : 3 ≤ L.length) :
    ∃ (L' : List ℕ) (a b c : ℕ), L = L' ++ [a, b, c] ∧ L'.length = L.length - 3 ∧
      P a ∧ P b ∧ P c ∧ ∀ x ∈ L', P x := by
  rcases lsL hL (by omega) with ⟨t, c, rfl, htlen, hc, ht⟩
  rcases lsL2 ht (by omega) with ⟨L', a, b, rfl, hL'len, ha, hb, hL'⟩
  exact ⟨L', a, b, c, by simp [List.append_assoc], by simp, ha, hb, hc, hL'⟩

lemma rep0_add1 (a b n : ℕ) (h : a + b + 1 = n) :
    List.replicate a 0 ++ (List.replicate b 0 ++ [0]) = List.replicate n 0 := by
  rw [show ([0] : List ℕ) = List.replicate 1 0 from rfl, ← List.replicate_add, ← List.replicate_add,
    show a + (b + 1) = n by omega]

lemma rep0_add2 (a b n : ℕ) (h : a + b + 2 = n) :
    0 :: (List.replicate a 0 ++ (List.replicate b 0 ++ [0])) = List.replicate n 0 := by
  rw [show (0 :: (List.replicate a 0 ++ (List.replicate b 0 ++ [0]))) =
      List.replicate 1 0 ++ (List.replicate a 0 ++ (List.replicate b 0 ++ List.replicate 1 0)) from rfl,
    ← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
  congr 1; omega

lemma rep0_cons_one (b n : ℕ) (h : b + 2 = n) :
    0 :: (List.replicate b 0 ++ [0]) = List.replicate n 0 := by
  simpa using rep0_add2 0 b n (by omega)

lemma m1_T1T2_000 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hOB_ev : OB.length % 2 = 0) (hEB_ev : EB.length % 2 = 0) (hzB_ev : zB % 2 = 0)
    (hEE : EB.length / 2 ≤ (EA.length + EB.length -
      if (OA.length + OB.length) % 2 = 1 ∧ 1 ≤ EA.length + EB.length then 1 else 0) / 2)
    (hZZ : zB / 2 ≤ (zA + zB -
      if (OA.length + OB.length + (EA.length + EB.length)) % 2 = 1 ∧ 1 ≤ zA + zB then 1 else 0) / 2) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  let ZB := List.replicate zB 0
  have hZB_ev : ZB.length % 2 = 0 := by simp [ZB, hzB_ev]
  have hO_all : ∀ x ∈ OB ++ OA, x % 2 = 1 := fun x hx => by
    simp at hx; rcases hx with h | h; exact hOB x h; exact hOA x h
  by_cases hOA_ev : OA.length % 2 = 0
  · by_cases hEA_ev : EA.length % 2 = 0
    ·
      have hzA_ge : 1 ≤ zA := by omega
      let ZA' := List.replicate (zA - 1) 0
      have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
      let tagged := pT true OB ++ pT false OA ++ pT true EB ++
        pT false EA ++ pT true ZB ++ pT false ZA'
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
          (OB ++ OA) ++ (EB ++ EA) ++ List.replicate (zB + zA) 0 := by
        simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA_ev,
          ptM _ _ hEB_ev, ptM _ _ hEA_ev, ptM _ _ hZB_ev,
          ptM _ _ hZA'_ev, List.append_assoc, ZB, ZA']
        rw [rep0_add1 zB (zA - 1) (zB + zA) (by omega)]
      have hE_all : ∀ x ∈ EB ++ EA, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
        simp at hx; rcases hx with h | h; exact hEB x h; exact hEA x h
      have hlen : ((OB ++ OA) ++ (EB ++ EA) ++ List.replicate (zB + zA) 0).length = 2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.nil_append, List.append_nil,
          ptM _ _ hOA_ev, ptM _ _ hEA_ev, ptM _ _ hZA'_ev]
        refine Perm.of_eq ?_
        simp only [List.append_assoc, ZA', show [0] = List.replicate 1 0 from rfl, ← List.replicate_add,
          show zA - 1 + 1 = zA by omega]
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.append_nil,
          ptM _ _ hOB_ev, ptM _ _ hEB_ev, ptM _ _ hZB_ev]
        exact Perm.refl _
    ·
      rcases lsL hEA (by omega) with ⟨EA', ea, rfl, hEA'len, hea, hEA'⟩
      have hEA'_ev : EA'.length % 2 = 0 := by simp at hEA_ev ⊢; omega
      by_cases hZ0 : zA + zB = 0
      · have hzA0 : zA = 0 := by omega
        have hzB0 : zB = 0 := by omega
        subst hzA0 hzB0
        let tagged := pT true OB ++ pT false OA ++ pT true EB ++ pT false EA'
        have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [ea] =
            (OB ++ OA) ++ (EB ++ EA' ++ [ea]) ++ List.replicate 0 0 := by
          simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA_ev,
            ptM _ _ hEB_ev, ptM _ _ hEA'_ev, List.replicate_zero,
            List.append_nil, List.append_assoc]
        have hE_all : ∀ x ∈ EB ++ EA' ++ [ea], 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
          simp at hx; rcases hx with h | h | rfl; exact hEB x h; exact hEA' x h; exact hea
        have hlen : ((OB ++ OA) ++ (EB ++ EA' ++ [ea]) ++ List.replicate 0 0).length = 2 * tagged.length + 1 := by
          rw [← hflat, List.length_append, tagged_flatMap_length]; simp
        obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
        rw [← hflat] at aa
        refine m1TP aa ?_ ?_
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.nil_append, List.append_nil,
            ptM _ _ hOA_ev, ptM _ _ hEA'_ev, List.replicate_zero, List.append_assoc]
          exact Perm.refl _
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.append_nil,
            ptM _ _ hOB_ev, ptM _ _ hEB_ev, List.replicate_zero]
          exact Perm.refl _
      · have hzA_ge2 : 2 ≤ zA := by
          have hpar : (OA.length + OB.length + ((EA' ++ [ea]).length + EB.length)) % 2 = 1 := by simp; omega
          simp only [hpar, true_and, show 1 ≤ zA + zB by omega, ite_true] at hZZ; omega
        let ZA' := List.replicate (zA - 2) 0
        have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
        let tagged := pT true OB ++ pT false OA ++ pT true EB ++ pT false EA' ++
          [(false, ea, 0)] ++ pT true ZB ++ pT false ZA'
        have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
            (OB ++ OA) ++ (EB ++ EA' ++ [ea]) ++ List.replicate (zB + zA) 0 := by
          simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA_ev,
            ptM _ _ hEB_ev, ptM _ _ hEA'_ev, ptM _ _ hZB_ev,
            ptM _ _ hZA'_ev, List.flatMap_cons, 
            List.append_assoc, List.cons_append, List.nil_append, ZB, ZA']
          rw [rep0_add2 zB (zA - 2) (zB + zA) (by omega)]
        have hE_all : ∀ x ∈ EB ++ EA' ++ [ea], 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
          simp at hx; rcases hx with h | h | rfl; exact hEB x h; exact hEA' x h; exact hea
        have hlen : ((OB ++ OA) ++ (EB ++ EA' ++ [ea]) ++ List.replicate (zB + zA) 0).length = 2 * tagged.length + 1 := by
          rw [← hflat, List.length_append, tagged_flatMap_length]; simp
        obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
        rw [← hflat] at aa
        refine m1TP aa ?_ ?_
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
            ptM _ _ hOA_ev, ptM _ _ hEA'_ev, ptM _ _ hZA'_ev,
            List.filter_cons, List.filter_nil, Bool.not_false, ite_true, List.flatMap_cons]
          refine Perm.of_eq ?_
          simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
            show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.append_nil,
            ptM _ _ hOB_ev, ptM _ _ hEB_ev, ptM _ _ hZB_ev,
            List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false]
          exact Perm.refl _
  ·
    rcases lsL hOA (by omega) with ⟨OA', oa, rfl, hOA'len, hoa, hOA'⟩
    have hOA'_ev : OA'.length % 2 = 0 := by simp at hOA_ev ⊢; omega
    by_cases hEA_ev : EA.length % 2 = 0
    ·
      by_cases hE0 : EA.length + EB.length = 0
      · have hEAn : EA = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hEBn : EB = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hEAn hEBn
        by_cases hZ0 : zA + zB = 0
        · have hzA0 : zA = 0 := by omega
          have hzB0 : zB = 0 := by omega
          subst hzA0 hzB0
          let tagged := pT true OB ++ pT false OA'
          have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [oa] =
              (OB ++ (OA' ++ [oa])) ++ [] ++ List.replicate 0 0 := by
            simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA'_ev,
              List.replicate_zero, List.append_nil, List.append_assoc]
          have hlen : ((OB ++ (OA' ++ [oa])) ++ [] ++ List.replicate 0 0).length = 2 * tagged.length + 1 := by
            rw [← hflat, List.length_append, tagged_flatMap_length]; simp
          obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all (by simp)
          rw [← hflat] at aa
          refine m1TP aa ?_ ?_
          · simp only [tagged, List.filter_append, ptT, ptF,
              List.nil_append, List.append_nil,
              ptM _ _ hOA'_ev, List.replicate_zero]
            exact Perm.refl _
          · simp only [tagged, List.filter_append, ptT, ptF,
              List.append_nil,
              ptM _ _ hOB_ev, List.replicate_zero]
            exact Perm.refl _
        · have hzA_ge2 : 2 ≤ zA := by
            have hpar : ((OA' ++ [oa]).length + OB.length + (0 + 0)) % 2 = 1 := by simp; omega
            simp only [List.length_nil, hpar, true_and, show 1 ≤ zA + zB by omega, ite_true] at hZZ; omega
          let ZA' := List.replicate (zA - 2) 0
          have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
          let tagged := pT true OB ++ pT false OA' ++ [(false, oa, 0)] ++
            pT true ZB ++ pT false ZA'
          have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
              (OB ++ (OA' ++ [oa])) ++ [] ++ List.replicate (zB + zA) 0 := by
            simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA'_ev,
              ptM _ _ hZB_ev, ptM _ _ hZA'_ev, List.flatMap_cons, 
              List.append_nil, List.nil_append, List.append_assoc, List.cons_append, ZB, ZA']
            rw [rep0_add2 zB (zA - 2) (zB + zA) (by omega)]
          have hlen : ((OB ++ (OA' ++ [oa])) ++ [] ++ List.replicate (zB + zA) 0).length = 2 * tagged.length + 1 := by
            rw [← hflat, List.length_append, tagged_flatMap_length]; simp
          obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all (by simp)
          rw [← hflat] at aa
          refine m1TP aa ?_ ?_
          · simp only [tagged, List.filter_append, ptT, ptF,
              List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
              ptM _ _ hOA'_ev, ptM _ _ hZA'_ev,
              List.filter_cons, List.filter_nil, Bool.not_false, ite_true, List.flatMap_cons]
            refine Perm.of_eq ?_
            simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
              show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
          · simp only [tagged, List.filter_append, ptT, ptF,
              List.flatMap_append, List.append_nil,
              ptM _ _ hOB_ev, ptM _ _ hZB_ev,
              List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false]
            exact Perm.refl _
      ·
        have hEA_ge2 : 2 ≤ EA.length := by
          have hpar : ((OA' ++ [oa]).length + OB.length) % 2 = 1 := by simp; omega
          simp only [hpar, true_and, show 1 ≤ EA.length + EB.length by omega, ite_true] at hEE
          omega
        rcases lsFL hEA hEA_ge2 with ⟨ea0, EA', ea1, rfl, hEA'len, hea0, hea1, hEA'⟩
        have hEA'_ev : EA'.length % 2 = 0 := by simp at hEA_ev ⊢; omega
        have hE_all : ∀ x ∈ ea0 :: (EB ++ EA' ++ [ea1]), 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
          simp at hx; rcases hx with rfl | h | h | rfl; exact hea0; exact hEB x h; exact hEA' x h; exact hea1
        by_cases hZ0 : zA + zB = 0
        · have hzA0 : zA = 0 := by omega
          have hzB0 : zB = 0 := by omega
          subst hzA0 hzB0
          let tagged := pT true OB ++ pT false OA' ++ [(false, oa, ea0)] ++
            pT true EB ++ pT false EA'
          have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [ea1] =
              (OB ++ (OA' ++ [oa])) ++ (ea0 :: (EB ++ EA' ++ [ea1])) ++ List.replicate 0 0 := by
            simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA'_ev,
              ptM _ _ hEB_ev, ptM _ _ hEA'_ev, List.flatMap_cons, 
              List.replicate_zero, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
          have hlen : ((OB ++ (OA' ++ [oa])) ++ (ea0 :: (EB ++ EA' ++ [ea1])) ++ List.replicate 0 0).length =
              2 * tagged.length + 1 := by
            rw [← hflat, List.length_append, tagged_flatMap_length]; simp
          obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
          rw [← hflat] at aa
          refine m1TP aa ?_ ?_
          · simp only [tagged, List.filter_append, ptT, ptF,
              List.flatMap_append, List.nil_append, List.append_nil,
              ptM _ _ hOA'_ev, ptM _ _ hEA'_ev,
              List.filter_cons, Bool.not_false, ite_true, List.flatMap_cons, List.replicate_zero,
              List.append_assoc, List.cons_append, List.nil_append]
            exact Perm.refl _
          · simp only [tagged, List.filter_append, ptT, ptF,
              List.flatMap_append, List.append_nil,
              ptM _ _ hOB_ev, ptM _ _ hEB_ev,
              List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, List.replicate_zero]
            exact Perm.refl _
        · have hzA_ge2 : 2 ≤ zA := by
            have hpar : ((OA' ++ [oa]).length + OB.length + ((ea0 :: (EA' ++ [ea1])).length + EB.length)) % 2 = 1 := by
              simp; omega
            simp only [hpar, true_and, show 1 ≤ zA + zB by omega, ite_true] at hZZ; omega
          let ZA' := List.replicate (zA - 2) 0
          have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
          let tagged := pT true OB ++ pT false OA' ++ [(false, oa, ea0)] ++
            pT true EB ++ pT false EA' ++ [(false, ea1, 0)] ++
            pT true ZB ++ pT false ZA'
          have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
              (OB ++ (OA' ++ [oa])) ++ (ea0 :: (EB ++ EA' ++ [ea1])) ++ List.replicate (zB + zA) 0 := by
            simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA'_ev,
              ptM _ _ hEB_ev, ptM _ _ hEA'_ev, ptM _ _ hZB_ev,
              ptM _ _ hZA'_ev, List.flatMap_cons, 
              List.append_assoc, List.cons_append, List.nil_append, ZB, ZA']
            rw [rep0_add2 zB (zA - 2) (zB + zA) (by omega)]
          have hlen : ((OB ++ (OA' ++ [oa])) ++ (ea0 :: (EB ++ EA' ++ [ea1])) ++ List.replicate (zB + zA) 0).length =
              2 * tagged.length + 1 := by
            rw [← hflat, List.length_append, tagged_flatMap_length]; simp
          obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
          rw [← hflat] at aa
          refine m1TP aa ?_ ?_
          · simp only [tagged, List.filter_append, ptT, ptF,
              List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
              ptM _ _ hOA'_ev, ptM _ _ hEA'_ev, ptM _ _ hZA'_ev,
              List.filter_cons, List.filter_nil, Bool.not_false, ite_true, List.flatMap_cons]
            refine Perm.of_eq ?_
            simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
              show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
          · simp only [tagged, List.filter_append, ptT, ptF,
              List.flatMap_append, List.append_nil,
              ptM _ _ hOB_ev, ptM _ _ hEB_ev, ptM _ _ hZB_ev,
              List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false]
            exact Perm.refl _
    ·
      have hzA_ge : 1 ≤ zA := by simp at hA_odd; omega
      rcases lsF hEA (by omega) with ⟨ea0, EA', rfl, hEA'len, hea0, hEA'⟩
      have hEA'_ev : EA'.length % 2 = 0 := by simp at hEA_ev ⊢; omega
      let ZA' := List.replicate (zA - 1) 0
      have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
      let tagged := pT true OB ++ pT false OA' ++ [(false, oa, ea0)] ++
        pT true EB ++ pT false EA' ++ pT true ZB ++ pT false ZA'
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
          (OB ++ (OA' ++ [oa])) ++ (ea0 :: (EB ++ EA')) ++ List.replicate (zB + zA) 0 := by
        simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA'_ev,
          ptM _ _ hEB_ev, ptM _ _ hEA'_ev, ptM _ _ hZB_ev,
          ptM _ _ hZA'_ev, List.flatMap_cons, 
          List.append_assoc, List.cons_append, List.nil_append, ZB, ZA']
        rw [rep0_add1 zB (zA - 1) (zB + zA) (by omega)]
      have hE_all : ∀ x ∈ ea0 :: (EB ++ EA'), 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
        simp at hx; rcases hx with rfl | h | h; exact hea0; exact hEB x h; exact hEA' x h
      have hlen : ((OB ++ (OA' ++ [oa])) ++ (ea0 :: (EB ++ EA')) ++ List.replicate (zB + zA) 0).length =
          2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
          ptM _ _ hOA'_ev, ptM _ _ hEA'_ev, ptM _ _ hZA'_ev,
          List.filter_cons, List.filter_nil, Bool.not_false, ite_true, List.flatMap_cons]
        refine Perm.of_eq ?_
        simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
          show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show zA - 1 + 1 = zA by omega]
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.append_nil,
          ptM _ _ hOB_ev, ptM _ _ hEB_ev, ptM _ _ hZB_ev,
          List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false]
        exact Perm.refl _

lemma m1_T1T2_110 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hOB_od : OB.length % 2 = 1) (hEB_od : EB.length % 2 = 1) (hzB_ev : zB % 2 = 0)
    (hO_od : (OA.length + OB.length) % 2 = 1)
    (hZZ : zB / 2 ≤ (zA + zB -
      if (OA.length + OB.length + (EA.length + EB.length)) % 2 = 1 ∧ 1 ≤ zA + zB then 1 else 0) / 2) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  have hOA_ev : OA.length % 2 = 0 := by omega
  rcases lsL hOB (by omega) with ⟨OB', ob, rfl, hOB'len, hob, hOB'⟩
  rcases lsF hEB (by omega) with ⟨eb, EB', rfl, hEB'len, heb, hEB'⟩
  have hOB'_ev : OB'.length % 2 = 0 := by simp at hOB_od ⊢; omega
  have hEB'_ev : EB'.length % 2 = 0 := by simp at hEB_od ⊢; omega
  let ZB := List.replicate zB 0
  have hZB_ev : ZB.length % 2 = 0 := by simp [ZB, hzB_ev]
  have hO_all : ∀ x ∈ OB' ++ OA ++ [ob], x % 2 = 1 := fun x hx => by
    simp at hx; rcases hx with h | h | rfl; exact hOB' x h; exact hOA x h; exact hob
  by_cases hEA_ev : EA.length % 2 = 0
  · have hzA_ge : 1 ≤ zA := by omega
    let ZA' := List.replicate (zA - 1) 0
    have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
    let tagged := pT true OB' ++ pT false OA ++ [(true, ob, eb)] ++
      pT true EB' ++ pT false EA ++ pT true ZB ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        (OB' ++ OA ++ [ob]) ++ (eb :: (EB' ++ EA)) ++ List.replicate (zB + zA) 0 := by
      simp only [tagged, List.flatMap_append, ptM _ _ hOB'_ev, ptM _ _ hOA_ev,
        ptM _ _ hEB'_ev, ptM _ _ hEA_ev, ptM _ _ hZB_ev,
        ptM _ _ hZA'_ev, List.flatMap_cons, 
        List.append_assoc, List.cons_append, List.nil_append, ZB, ZA']
      rw [rep0_add1 zB (zA - 1) (zB + zA) (by omega)]
    have hE_all : ∀ x ∈ eb :: (EB' ++ EA), 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      simp at hx; rcases hx with rfl | h | h; exact heb; exact hEB' x h; exact hEA x h
    have hlen : ((OB' ++ OA ++ [ob]) ++ (eb :: (EB' ++ EA)) ++ List.replicate (zB + zA) 0).length =
        2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.nil_append, List.append_nil,
        ptM _ _ hOA_ev, ptM _ _ hEA_ev, ptM _ _ hZA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false]
      refine Perm.of_eq ?_
      simp only [List.append_assoc, ZA', show [0] = List.replicate 1 0 from rfl, ← List.replicate_add,
        show zA - 1 + 1 = zA by omega]
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.nil_append, List.append_nil,
        ptM _ _ hOB'_ev, ptM _ _ hEB'_ev, ptM _ _ hZB_ev,
        List.filter_cons, ite_true, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      exact Perm.refl _
  · rcases lsL hEA (by omega) with ⟨EA', ea, rfl, hEA'len, hea, hEA'⟩
    have hEA'_ev : EA'.length % 2 = 0 := by simp at hEA_ev ⊢; omega
    have hE_all : ∀ x ∈ eb :: (EB' ++ EA' ++ [ea]), 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      simp at hx; rcases hx with rfl | h | h | rfl; exact heb; exact hEB' x h; exact hEA' x h; exact hea
    by_cases hZ0 : zA + zB = 0
    · have hzA0 : zA = 0 := by omega
      have hzB0 : zB = 0 := by omega
      subst hzA0 hzB0
      let tagged := pT true OB' ++ pT false OA ++ [(true, ob, eb)] ++
        pT true EB' ++ pT false EA'
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [ea] =
          (OB' ++ OA ++ [ob]) ++ (eb :: (EB' ++ EA' ++ [ea])) ++ List.replicate 0 0 := by
        simp only [tagged, List.flatMap_append, ptM _ _ hOB'_ev, ptM _ _ hOA_ev,
          ptM _ _ hEB'_ev, ptM _ _ hEA'_ev, List.flatMap_cons, 
          List.replicate_zero, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      have hlen : ((OB' ++ OA ++ [ob]) ++ (eb :: (EB' ++ EA' ++ [ea])) ++ List.replicate 0 0).length =
          2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.nil_append, List.append_nil,
          ptM _ _ hOA_ev, ptM _ _ hEA'_ev,
          List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false, List.replicate_zero, List.append_assoc]
        exact Perm.refl _
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.nil_append, List.append_nil,
          ptM _ _ hOB'_ev, ptM _ _ hEB'_ev,
          List.filter_cons, ite_true, List.flatMap_cons, List.replicate_zero,
          List.append_assoc, List.cons_append, List.nil_append]
        exact Perm.refl _
    · have hzA_ge2 : 2 ≤ zA := by
        have hpar : (OA.length + (OB' ++ [ob]).length + ((EA' ++ [ea]).length + (eb :: EB').length)) % 2 = 1 := by
          simp; omega
        simp only [hpar, true_and, show 1 ≤ zA + zB by omega, ite_true] at hZZ; omega
      let ZA' := List.replicate (zA - 2) 0
      have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
      let tagged := pT true OB' ++ pT false OA ++ [(true, ob, eb)] ++
        pT true EB' ++ pT false EA' ++ [(false, ea, 0)] ++
        pT true ZB ++ pT false ZA'
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
          (OB' ++ OA ++ [ob]) ++ (eb :: (EB' ++ EA' ++ [ea])) ++ List.replicate (zB + zA) 0 := by
        simp only [tagged, List.flatMap_append, ptM _ _ hOB'_ev, ptM _ _ hOA_ev,
          ptM _ _ hEB'_ev, ptM _ _ hEA'_ev, ptM _ _ hZB_ev,
          ptM _ _ hZA'_ev, List.flatMap_cons, 
          List.append_assoc, List.cons_append, List.nil_append, ZB, ZA']
        rw [rep0_add2 zB (zA - 2) (zB + zA) (by omega)]
      have hlen : ((OB' ++ OA ++ [ob]) ++ (eb :: (EB' ++ EA' ++ [ea])) ++ List.replicate (zB + zA) 0).length =
          2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
          ptM _ _ hOA_ev, ptM _ _ hEA'_ev, ptM _ _ hZA'_ev,
          List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
          List.flatMap_cons]
        refine Perm.of_eq ?_
        simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
          show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.nil_append, List.append_nil,
          ptM _ _ hOB'_ev, ptM _ _ hEB'_ev, ptM _ _ hZB_ev,
          List.filter_cons, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons,
          List.append_assoc, List.cons_append, List.nil_append]
        exact Perm.refl _

lemma m1_T1T2_011 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hOB_ev : OB.length % 2 = 0) (hEB_od : EB.length % 2 = 1) (hzB_od : zB % 2 = 1)
    (hOE_od : (OA.length + OB.length + (EA.length + EB.length)) % 2 = 1) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  have hzA_od : zA % 2 = 1 := by omega
  rcases lsL hEB (by omega) with ⟨EB', eb, rfl, hEB'len, heb, hEB'⟩
  have hEB'_ev : EB'.length % 2 = 0 := by simp at hEB_od ⊢; omega
  let ZB' := List.replicate (zB - 1) 0
  let ZA' := List.replicate (zA - 1) 0
  have hZB'_ev : ZB'.length % 2 = 0 := by simp [ZB']; omega
  have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
  by_cases hOA_ev : OA.length % 2 = 0
  · have hEA_ev : EA.length % 2 = 0 := by omega
    let tagged := pT true OB ++ pT false OA ++ pT true EB' ++ pT false EA ++
      [(true, eb, 0)] ++ pT true ZB' ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        (OB ++ OA) ++ (EB' ++ EA ++ [eb]) ++ List.replicate (zB + zA) 0 := by
      simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA_ev,
        ptM _ _ hEB'_ev, ptM _ _ hEA_ev, ptM _ _ hZB'_ev,
        ptM _ _ hZA'_ev, List.flatMap_cons, 
        List.append_assoc, List.cons_append, List.nil_append, ZB', ZA']
      rw [rep0_add2 (zB - 1) (zA - 1) (zB + zA) (by omega)]
    have hO_all : ∀ x ∈ OB ++ OA, x % 2 = 1 := fun x hx => by
      simp at hx; rcases hx with h | h; exact hOB x h; exact hOA x h
    have hE_all : ∀ x ∈ EB' ++ EA ++ [eb], 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      simp at hx; rcases hx with h | h | rfl; exact hEB' x h; exact hEA x h; exact heb
    have hlen : ((OB ++ OA) ++ (EB' ++ EA ++ [eb]) ++ List.replicate (zB + zA) 0).length =
        2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.nil_append, List.append_nil,
        ptM _ _ hOA_ev, ptM _ _ hEA_ev, ptM _ _ hZA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false]
      refine Perm.of_eq ?_
      simp only [List.append_assoc, ZA', show [0] = List.replicate 1 0 from rfl, ← List.replicate_add,
        show zA - 1 + 1 = zA by omega]
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.append_nil,
        ptM _ _ hOB_ev, ptM _ _ hEB'_ev, ptM _ _ hZB'_ev,
        List.filter_cons, List.filter_nil, ite_true, List.flatMap_cons]
      refine Perm.of_eq ?_
      simp only [List.append_assoc, List.cons_append, List.nil_append, ZB',
        show (0 :: List.replicate (zB - 1) 0) = List.replicate 1 0 ++ List.replicate (zB - 1) 0 from rfl,
        ← List.replicate_add, show 1 + (zB - 1) = zB by omega]
  · have hEA_od : EA.length % 2 = 1 := by omega
    rcases lsL hOA (by omega) with ⟨OA', oa, rfl, hOA'len, hoa, hOA'⟩
    rcases lsF hEA (by omega) with ⟨ea, EA', rfl, hEA'len, hea, hEA'⟩
    have hOA'_ev : OA'.length % 2 = 0 := by simp at hOA_ev ⊢; omega
    have hEA'_ev : EA'.length % 2 = 0 := by simp at hEA_od ⊢; omega
    let tagged := pT true OB ++ pT false OA' ++ [(false, oa, ea)] ++
      pT true EB' ++ pT false EA' ++ [(true, eb, 0)] ++
      pT true ZB' ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        (OB ++ (OA' ++ [oa])) ++ (ea :: (EB' ++ EA' ++ [eb])) ++ List.replicate (zB + zA) 0 := by
      simp only [tagged, List.flatMap_append, ptM _ _ hOB_ev, ptM _ _ hOA'_ev,
        ptM _ _ hEB'_ev, ptM _ _ hEA'_ev, ptM _ _ hZB'_ev,
        ptM _ _ hZA'_ev, List.flatMap_cons, 
        List.append_assoc, List.cons_append, List.nil_append, ZB', ZA']
      rw [rep0_add2 (zB - 1) (zA - 1) (zB + zA) (by omega)]
    have hO_all : ∀ x ∈ OB ++ (OA' ++ [oa]), x % 2 = 1 := fun x hx => by
      simp at hx; rcases hx with h | h | rfl; exact hOB x h; exact hOA' x h; exact hoa
    have hE_all : ∀ x ∈ ea :: (EB' ++ EA' ++ [eb]), 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      simp at hx; rcases hx with rfl | h | h | rfl; exact hea; exact hEB' x h; exact hEA' x h; exact heb
    have hlen : ((OB ++ (OA' ++ [oa])) ++ (ea :: (EB' ++ EA' ++ [eb])) ++ List.replicate (zB + zA) 0).length =
        2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all hE_all
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
        ptM _ _ hOA'_ev, ptM _ _ hEA'_ev, ptM _ _ hZA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
        List.flatMap_cons]
      refine Perm.of_eq ?_
      simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
        show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show zA - 1 + 1 = zA by omega]
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.append_nil,
        ptM _ _ hOB_ev, ptM _ _ hEB'_ev, ptM _ _ hZB'_ev,
        List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons]
      refine Perm.of_eq ?_
      simp only [List.append_assoc, List.cons_append, List.nil_append, ZB',
        show (0 :: List.replicate (zB - 1) 0) = List.replicate 1 0 ++ List.replicate (zB - 1) 0 from rfl,
        ← List.replicate_add, show 1 + (zB - 1) = zB by omega]

lemma m1_T1T2_101 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hOB : ∀ x ∈ OB, x % 2 = 1)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hEA0 : EA.length = 0) (hEB0 : EB.length = 0)
    (hOB_od : OB.length % 2 = 1) (hzB_od : zB % 2 = 1)
    (hO_od : (OA.length + OB.length) % 2 = 1) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  have hEAn : EA = [] := List.eq_nil_of_length_eq_zero hEA0
  have hEBn : EB = [] := List.eq_nil_of_length_eq_zero hEB0
  subst hEAn hEBn
  have hOA_ev : OA.length % 2 = 0 := by omega
  have hzA_od : zA % 2 = 1 := by simp at hA_odd; omega
  rcases lsL hOB (by omega) with ⟨OB', ob, rfl, hOB'len, hob, hOB'⟩
  have hOB'_ev : OB'.length % 2 = 0 := by simp at hOB_od ⊢; omega
  let ZB' := List.replicate (zB - 1) 0
  let ZA' := List.replicate (zA - 1) 0
  have hZB'_ev : ZB'.length % 2 = 0 := by simp [ZB']; omega
  have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
  let tagged := pT true OB' ++ pT false OA ++ [(true, ob, 0)] ++
    pT true ZB' ++ pT false ZA'
  have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
      (OB' ++ OA ++ [ob]) ++ [] ++ List.replicate (zB + zA) 0 := by
    simp only [tagged, List.flatMap_append, ptM _ _ hOB'_ev, ptM _ _ hOA_ev,
      ptM _ _ hZB'_ev, ptM _ _ hZA'_ev, List.flatMap_cons, 
      List.append_nil, List.nil_append, List.append_assoc, List.cons_append, ZB', ZA']
    rw [rep0_add2 (zB - 1) (zA - 1) (zB + zA) (by omega)]
  have hO_all : ∀ x ∈ OB' ++ OA ++ [ob], x % 2 = 1 := fun x hx => by
    simp at hx; rcases hx with h | h | rfl; exact hOB' x h; exact hOA x h; exact hob
  have hlen : ((OB' ++ OA ++ [ob]) ++ [] ++ List.replicate (zB + zA) 0).length =
      2 * tagged.length + 1 := by
    rw [← hflat, List.length_append, tagged_flatMap_length]; simp
  obtain ⟨aa⟩ := altAlloc_T1T2 hlen hO_all (by simp)
  rw [← hflat] at aa
  refine m1TP aa ?_ ?_
  · simp only [tagged, List.filter_append, ptT, ptF,
      List.flatMap_append, List.nil_append, List.append_nil,
      ptM _ _ hOA_ev, ptM _ _ hZA'_ev,
      List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false]
    refine Perm.of_eq ?_
    simp only [List.append_assoc, ZA', show [0] = List.replicate 1 0 from rfl, ← List.replicate_add,
      show zA - 1 + 1 = zA by omega]
  · simp only [tagged, List.filter_append, ptT, ptF,
      List.flatMap_append, List.flatMap_nil, List.append_nil,
      ptM _ _ hOB'_ev, ptM _ _ hZB'_ev,
      List.filter_cons, List.filter_nil, ite_true, List.flatMap_cons]
    refine Perm.of_eq ?_
    simp only [List.append_assoc, List.cons_append, List.nil_append, ZB',
      show (0 :: List.replicate (zB - 1) 0) = List.replicate 1 0 ++ List.replicate (zB - 1) 0 from rfl,
      ← List.replicate_add, show 1 + (zB - 1) = zB by omega]

lemma m1_B4_allE {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hEA_ev : EA.length % 2 = 0) (hEB_ev : EB.length % 2 = 0)
    (hE4 : (EA.length + EB.length) % 4 = 0) (hO_pos : 1 ≤ OA.length + OB.length)
    (hcase : (OB.length % 2 = 0 ∧ zB % 2 = 0 ∧
        zB / 2 ≤ (zA + zB - if (OA.length + OB.length) % 2 = 1 ∧ 1 ≤ zA + zB then 1 else 0) / 2) ∨
      (OB.length % 2 = 1 ∧ zB % 2 = 1 ∧ (OA.length + OB.length) % 2 = 1 ∧ 1 ≤ zA + zB)) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  let r := (EA.length + EB.length) / 4
  have hEf_len : (EB ++ EA).length = 4 * r := by simp [r]; omega
  have hEf : ∀ x ∈ EB ++ EA, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    simp at hx; rcases hx with h | h; exact hEB x h; exact hEA x h
  rcases hcase with ⟨hOB_ev, hzB_ev, hZZ⟩ | ⟨hOB_od, hzB_od, hO_od, hZ_pos⟩
  · let ZB := List.replicate zB 0
    have hZB_ev : ZB.length % 2 = 0 := by simp [ZB, hzB_ev]
    by_cases hOA_ev : OA.length % 2 = 0
    · have hzA_ge : 1 ≤ zA := by omega
      let ZA' := List.replicate (zA - 1) 0
      have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
      let tagged := pT true EB ++ pT false EA ++ pT true OB ++
        pT false OA ++ pT true ZB ++ pT false ZA'
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
          (EB ++ EA) ++ (OB ++ OA) ++ [] ++ List.replicate (zB + zA) 0 := by
        simp only [tagged, List.flatMap_append, ptM _ _ hEB_ev, ptM _ _ hEA_ev,
          ptM _ _ hOB_ev, ptM _ _ hOA_ev, ptM _ _ hZB_ev,
          ptM _ _ hZA'_ev, List.append_nil, List.append_assoc, ZB, ZA']
        rw [rep0_add1 zB (zA - 1) (zB + zA) (by omega)]
      have hO_all : ∀ x ∈ OB ++ OA, x % 2 = 1 := fun x hx => by
        simp at hx; rcases hx with h | h; exact hOB x h; exact hOA x h
      have hlen : ((EB ++ EA) ++ (OB ++ OA) ++ [] ++ List.replicate (zB + zA) 0).length =
          2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_B4_T1T2 hlen hEf_len hEf hO_all (by simp) (Or.inr (by simp; omega))
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.nil_append, List.append_nil,
          ptM _ _ hEA_ev, ptM _ _ hOA_ev, ptM _ _ hZA'_ev]
        have hZeq : ZA' ++ [0] = List.replicate zA 0 := by
          simp only [ZA', show [0] = List.replicate 1 0 from rfl, ← List.replicate_add,
            show zA - 1 + 1 = zA by omega]
        rw [List.append_assoc, hZeq]
        exact Perm.append_right _ List.perm_append_comm
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.append_nil,
          ptM _ _ hEB_ev, ptM _ _ hOB_ev, ptM _ _ hZB_ev]
        exact Perm.append_right _ List.perm_append_comm
    · rcases lsL hOA (by omega) with ⟨OA', oa, rfl, hOA'len, hoa, hOA'⟩
      have hOA'_ev : OA'.length % 2 = 0 := by simp at hOA_ev ⊢; omega
      have hO_all : ∀ x ∈ OB ++ (OA' ++ [oa]), x % 2 = 1 := fun x hx => by
        simp at hx; rcases hx with h | h | rfl; exact hOB x h; exact hOA' x h; exact hoa
      by_cases hZ0 : zA + zB = 0
      · have hzA0 : zA = 0 := by omega
        have hzB0 : zB = 0 := by omega
        subst hzA0 hzB0
        let tagged := pT true EB ++ pT false EA ++ pT true OB ++ pT false OA'
        have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [oa] =
            (EB ++ EA) ++ (OB ++ (OA' ++ [oa])) ++ [] ++ List.replicate 0 0 := by
          simp only [tagged, List.flatMap_append, ptM _ _ hEB_ev, ptM _ _ hEA_ev,
            ptM _ _ hOB_ev, ptM _ _ hOA'_ev, List.replicate_zero,
            List.append_nil, List.append_assoc]
        have hlen : ((EB ++ EA) ++ (OB ++ (OA' ++ [oa])) ++ [] ++ List.replicate 0 0).length =
            2 * tagged.length + 1 := by
          rw [← hflat, List.length_append, tagged_flatMap_length]; simp
        obtain ⟨aa⟩ := altAlloc_B4_T1T2 hlen hEf_len hEf hO_all (by simp) (Or.inr (by simp; omega))
        rw [← hflat] at aa
        refine m1TP aa ?_ ?_
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.nil_append, List.append_nil,
            ptM _ _ hEA_ev, ptM _ _ hOA'_ev, List.replicate_zero]
          rw [List.append_assoc]; exact List.perm_append_comm
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.append_nil,
            ptM _ _ hEB_ev, ptM _ _ hOB_ev, List.replicate_zero]
          exact List.perm_append_comm
      · have hzA_ge2 : 2 ≤ zA := by
          have hpar : ((OA' ++ [oa]).length + OB.length) % 2 = 1 := by simp; omega
          simp only [hpar, true_and, show 1 ≤ zA + zB by omega, ite_true] at hZZ; omega
        let ZA' := List.replicate (zA - 2) 0
        have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
        let tagged := pT true EB ++ pT false EA ++ pT true OB ++ pT false OA' ++
          [(false, oa, 0)] ++ pT true ZB ++ pT false ZA'
        have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
            (EB ++ EA) ++ (OB ++ (OA' ++ [oa])) ++ [] ++ List.replicate (zB + zA) 0 := by
          simp only [tagged, List.flatMap_append, ptM _ _ hEB_ev, ptM _ _ hEA_ev,
            ptM _ _ hOB_ev, ptM _ _ hOA'_ev, ptM _ _ hZB_ev,
            ptM _ _ hZA'_ev, List.flatMap_cons, List.append_nil,
            List.nil_append, List.append_assoc, List.cons_append, ZB, ZA']
          rw [rep0_add2 zB (zA - 2) (zB + zA) (by omega)]
        have hlen : ((EB ++ EA) ++ (OB ++ (OA' ++ [oa])) ++ [] ++ List.replicate (zB + zA) 0).length =
            2 * tagged.length + 1 := by
          rw [← hflat, List.length_append, tagged_flatMap_length]; simp
        obtain ⟨aa⟩ := altAlloc_B4_T1T2 hlen hEf_len hEf hO_all (by simp) (Or.inr (by simp; omega))
        rw [← hflat] at aa
        refine m1TP aa ?_ ?_
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
            ptM _ _ hEA_ev, ptM _ _ hOA'_ev, ptM _ _ hZA'_ev,
            List.filter_cons, List.filter_nil, Bool.not_false, ite_true, List.flatMap_cons]
          have hZeq : (0 :: ZA') ++ [0] = List.replicate zA 0 := by
            simp only [ZA', show (0 :: List.replicate (zA - 2) 0) = List.replicate 1 0 ++ List.replicate (zA - 2) 0 from rfl,
              show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
          have heq : ((EA ++ OA' ++ [oa, 0]) ++ ZA') ++ [0] = EA ++ (OA' ++ [oa]) ++ ((0 :: ZA') ++ [0]) := by
            simp [List.append_assoc]
          rw [heq, hZeq]
          exact Perm.append_right _ List.perm_append_comm
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.append_nil,
            ptM _ _ hEB_ev, ptM _ _ hOB_ev, ptM _ _ hZB_ev,
            List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false]
          exact Perm.append_right _ List.perm_append_comm
  ·
    have hOA_ev : OA.length % 2 = 0 := by omega
    have hzA_od : zA % 2 = 1 := by omega
    rcases lsL hOB (by omega) with ⟨OB', ob, rfl, hOB'len, hob, hOB'⟩
    have hOB'_ev : OB'.length % 2 = 0 := by simp at hOB_od ⊢; omega
    let ZB' := List.replicate (zB - 1) 0
    let ZA' := List.replicate (zA - 1) 0
    have hZB'_ev : ZB'.length % 2 = 0 := by simp [ZB']; omega
    have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
    let tagged := pT true EB ++ pT false EA ++ pT true OB' ++ pT false OA ++
      [(true, ob, 0)] ++ pT true ZB' ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        (EB ++ EA) ++ (OB' ++ OA ++ [ob]) ++ [] ++ List.replicate (zB + zA) 0 := by
      simp only [tagged, List.flatMap_append, ptM _ _ hEB_ev, ptM _ _ hEA_ev,
        ptM _ _ hOB'_ev, ptM _ _ hOA_ev, ptM _ _ hZB'_ev,
        ptM _ _ hZA'_ev, List.flatMap_cons, List.append_nil,
        List.nil_append, List.append_assoc, List.cons_append, ZB', ZA']
      rw [rep0_add2 (zB - 1) (zA - 1) (zB + zA) (by omega)]
    have hO_all : ∀ x ∈ OB' ++ OA ++ [ob], x % 2 = 1 := fun x hx => by
      simp at hx; rcases hx with h | h | rfl; exact hOB' x h; exact hOA x h; exact hob
    have hlen : ((EB ++ EA) ++ (OB' ++ OA ++ [ob]) ++ [] ++ List.replicate (zB + zA) 0).length =
        2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B4_T1T2 hlen hEf_len hEf hO_all (by simp) (Or.inr (by simp; omega))
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.nil_append, List.append_nil,
        ptM _ _ hEA_ev, ptM _ _ hOA_ev, ptM _ _ hZA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false]
      have hZeq : ZA' ++ [0] = List.replicate zA 0 := by
        simp only [ZA', show [0] = List.replicate 1 0 from rfl, ← List.replicate_add,
          show zA - 1 + 1 = zA by omega]
      rw [List.append_assoc, hZeq]
      exact Perm.append_right _ List.perm_append_comm
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.append_nil,
        ptM _ _ hEB_ev, ptM _ _ hOB'_ev, ptM _ _ hZB'_ev,
        List.filter_cons, List.filter_nil, ite_true, List.flatMap_cons]
      have hZeq : 0 :: ZB' = List.replicate zB 0 := by
        simp only [ZB', show (0 :: List.replicate (zB - 1) 0) = List.replicate 1 0 ++ List.replicate (zB - 1) 0 from rfl,
          ← List.replicate_add, show 1 + (zB - 1) = zB by omega]
      have heq : (EB ++ OB' ++ [ob, 0]) ++ ZB' = EB ++ (OB' ++ [ob]) ++ (0 :: ZB') := by
        simp [List.append_assoc]
      rw [heq, hZeq]
      exact Perm.append_right _ List.perm_append_comm

lemma m1_B4zz {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hOA_od : OA.length % 2 = 1) (hEA0 : EA.length = 0) (hzA_ev : zA % 2 = 0)
    (hOB0 : OB.length = 0) (hEB_mod : EB.length % 4 = 2) (hzB2 : zB = 2) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  have hEAn : EA = [] := List.eq_nil_of_length_eq_zero hEA0
  have hOBn : OB = [] := List.eq_nil_of_length_eq_zero hOB0
  subst hEAn hOBn hzB2
  rcases lsL2 hEB (by omega) with ⟨EB4, e0, e1, rfl, hEB4len, he0, he1, hEB4⟩
  rcases lsL hOA (by omega) with ⟨OA', oa, rfl, hOA'len, hoa, hOA'⟩
  have hEB4_ev : EB4.length % 2 = 0 := by simp at hEB_mod ⊢; omega
  have hOA'_ev : OA'.length % 2 = 0 := by simp at hOA_od ⊢; omega
  let r := EB4.length / 4
  have hr : EB4.length = 4 * r := by simp [r] at hEB_mod ⊢; omega
  by_cases hzA0 : zA = 0
  · subst hzA0
    let tagged := pT true EB4 ++ [(true, e0, 0), (true, 0, e1)] ++ pT false OA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [oa] =
        EB4 ++ [e0, 0, 0, e1] ++ (OA' ++ [oa]) ++ List.replicate 0 0 := by
      simp only [tagged, List.flatMap_append, ptM _ _ hEB4_ev, ptM _ _ hOA'_ev,
        List.flatMap_cons, List.replicate_zero, List.append_nil,
        List.append_assoc, List.cons_append, List.nil_append]
    have hlen : (EB4 ++ [e0, 0, 0, e1] ++ (OA' ++ [oa]) ++ List.replicate 0 0).length = 2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B4_mixed_OZ hlen hr hEB4 he0 (by omega) (by omega) he1 hOA (by simp)
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.nil_append, List.append_nil,
        ptM _ _ hOA'_ev, List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false,
        List.replicate_zero]
      exact Perm.refl _
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
        ptM _ _ hEB4_ev, List.filter_cons, List.filter_nil, ite_true, List.flatMap_cons]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      apply Perm.append_left
      exact Perm.cons e0 ((Perm.swap e1 0 [0]).symm.trans (Perm.cons 0 (Perm.swap 0 e1 []))).symm
  · have hzA_ge2 : 2 ≤ zA := by omega
    let ZA' := List.replicate (zA - 2) 0
    have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
    let tagged := pT true EB4 ++ [(true, e0, 0), (true, 0, e1)] ++ pT false OA' ++
      [(false, oa, 0)] ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        EB4 ++ [e0, 0, 0, e1] ++ (OA' ++ [oa]) ++ List.replicate zA 0 := by
      simp only [tagged, List.flatMap_append, ptM _ _ hEB4_ev, ptM _ _ hOA'_ev,
        ptM _ _ hZA'_ev, List.flatMap_cons, 
        List.append_assoc, List.cons_append, List.nil_append, ZA']
      rw [rep0_cons_one (zA - 2) zA (by omega)]
    have hlen : (EB4 ++ [e0, 0, 0, e1] ++ (OA' ++ [oa]) ++ List.replicate zA 0).length = 2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B4_mixed_OZ hlen hr hEB4 he0 (by omega) (by omega) he1 hOA (by simp)
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
        ptM _ _ hOA'_ev, ptM _ _ hZA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
        List.flatMap_cons]
      refine Perm.of_eq ?_
      simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
        show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
        ptM _ _ hEB4_ev, List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true,
        List.flatMap_cons]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      apply Perm.append_left
      exact Perm.cons e0 ((Perm.swap e1 0 [0]).symm.trans (Perm.cons 0 (Perm.swap 0 e1 []))).symm

lemma m1_B4z {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hOA_od : OA.length % 2 = 1) (hEA0 : EA.length = 0) (hzA_ev : zA % 2 = 0)
    (hOB0 : OB.length = 0) (hEB_mod : EB.length % 4 = 3) (hzB1 : zB = 1) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  have hEAn : EA = [] := List.eq_nil_of_length_eq_zero hEA0
  have hOBn : OB = [] := List.eq_nil_of_length_eq_zero hOB0
  subst hEAn hOBn hzB1
  rcases lsL3 hEB (by omega) with ⟨EB4, e0, e1, e2, rfl, hEB4len, he0, he1, he2, hEB4⟩
  rcases lsL hOA (by omega) with ⟨OA', oa, rfl, hOA'len, hoa, hOA'⟩
  have hEB4_ev : EB4.length % 2 = 0 := by simp at hEB_mod ⊢; omega
  have hOA'_ev : OA'.length % 2 = 0 := by simp at hOA_od ⊢; omega
  let r := EB4.length / 4
  have hr : EB4.length = 4 * r := by simp [r] at hEB_mod ⊢; omega
  by_cases hzA0 : zA = 0
  · subst hzA0
    let tagged := pT true EB4 ++ [(true, e0, e1), (true, 0, e2)] ++ pT false OA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [oa] =
        EB4 ++ [e0, e1, 0, e2] ++ (OA' ++ [oa]) ++ List.replicate 0 0 := by
      simp only [tagged, List.flatMap_append, ptM _ _ hEB4_ev, ptM _ _ hOA'_ev,
        List.flatMap_cons, List.replicate_zero, List.append_nil,
        List.append_assoc, List.cons_append, List.nil_append]
    have hlen : (EB4 ++ [e0, e1, 0, e2] ++ (OA' ++ [oa]) ++ List.replicate 0 0).length = 2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B4_mixed_OZ hlen hr hEB4 he0 he1.2 (by omega) he2 hOA (by simp)
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.nil_append, List.append_nil,
        ptM _ _ hOA'_ev, List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false,
        List.replicate_zero]
      exact Perm.refl _
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
        ptM _ _ hEB4_ev, List.filter_cons, List.filter_nil, ite_true, List.flatMap_cons]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      apply Perm.append_left
      exact Perm.cons e0 (Perm.cons e1 (Perm.swap e2 0 []))
  · have hzA_ge2 : 2 ≤ zA := by omega
    let ZA' := List.replicate (zA - 2) 0
    have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
    let tagged := pT true EB4 ++ [(true, e0, e1), (true, 0, e2)] ++ pT false OA' ++
      [(false, oa, 0)] ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        EB4 ++ [e0, e1, 0, e2] ++ (OA' ++ [oa]) ++ List.replicate zA 0 := by
      simp only [tagged, List.flatMap_append, ptM _ _ hEB4_ev, ptM _ _ hOA'_ev,
        ptM _ _ hZA'_ev, List.flatMap_cons, 
        List.append_assoc, List.cons_append, List.nil_append, ZA']
      rw [rep0_cons_one (zA - 2) zA (by omega)]
    have hlen : (EB4 ++ [e0, e1, 0, e2] ++ (OA' ++ [oa]) ++ List.replicate zA 0).length = 2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B4_mixed_OZ hlen hr hEB4 he0 he1.2 (by omega) he2 hOA (by simp)
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
        ptM _ _ hOA'_ev, ptM _ _ hZA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
        List.flatMap_cons]
      refine Perm.of_eq ?_
      simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
        show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
        ptM _ _ hEB4_ev, List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true,
        List.flatMap_cons]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      apply Perm.append_left
      exact Perm.cons e0 (Perm.cons e1 (Perm.swap e2 0 []))

lemma m1_S4oo {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hE4 : (EA.length + EB.length) % 4 = 2) (hO_od : (OA.length + OB.length) % 2 = 1)
    (hOB_ev : OB.length % 2 = 0) (hOB_ge2 : 2 ≤ OB.length)
    (hEB_ev : EB.length % 2 = 0) (hEB_ge2 : 2 ≤ EB.length)
    (hzB_ev : zB % 2 = 0) (hz : zB = 0 ∨ 1 ≤ zA) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  have hEA_ev : EA.length % 2 = 0 := by omega
  have hOA_od : OA.length % 2 = 1 := by omega
  have hzA_ev : zA % 2 = 0 := by omega
  rcases lsL2 hEB hEB_ge2 with ⟨EB', e0, e1, rfl, hEB'len, he0, he1, hEB'⟩
  rcases lsL2 hOB hOB_ge2 with ⟨OB', ob0, ob1, rfl, hOB'len, hob0, hob1, hOB'⟩
  rcases lsL hOA (by omega) with ⟨OA', oa0, rfl, hOA'len, hoa0, hOA'⟩
  have hEB'_ev : EB'.length % 2 = 0 := by simp at hEB_ev ⊢; omega
  have hOB'_ev : OB'.length % 2 = 0 := by simp at hOB_ev ⊢; omega
  have hOA'_ev : OA'.length % 2 = 0 := by simp at hOA_od ⊢; omega
  let E4 := EB' ++ EA
  let Op := OB' ++ OA' ++ [ob0]
  let r := E4.length / 4
  have hE4_len : E4.length = 4 * r := by simp [E4, r] at hE4 ⊢; omega
  have hE4_mem : ∀ x ∈ E4, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    simp [E4] at hx; rcases hx with h | h; exact hEB' x h; exact hEA x h
  have hOp_mem : ∀ x ∈ Op, x % 2 = 1 := fun x hx => by
    simp [Op] at hx; rcases hx with h | h | rfl; exact hOB' x h; exact hOA' x h; exact hob0
  by_cases hzA0 : zA = 0
  · have hzB0 : zB = 0 := by rcases hz with h | h; exact h; omega
    subst hzA0 hzB0
    let tagged := pT true EB' ++ pT false EA ++ pT true OB' ++ pT false OA' ++
      [(true, ob0, e0), (true, e1, ob1)]
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [oa0] =
        E4 ++ Op ++ [e0, e1, ob1, oa0] ++ List.replicate 0 0 := by
      simp only [tagged, E4, Op, List.flatMap_append, ptM _ _ hEB'_ev,
        ptM _ _ hEA_ev, ptM _ _ hOB'_ev, ptM _ _ hOA'_ev,
        List.flatMap_cons, List.flatMap_nil, List.replicate_zero, List.append_nil,
        List.append_assoc, List.cons_append, List.nil_append]
    have hlen : (E4 ++ Op ++ [e0, e1, ob1, oa0] ++ List.replicate 0 0).length = 2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B4_B1_S4 hlen hE4_len hE4_mem hOp_mem he0 he1.2 (by omega) hoa0
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.nil_append, List.append_nil,
        ptM _ _ hEA_ev, ptM _ _ hOA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false, List.replicate_zero]
      rw [List.append_assoc]; exact List.perm_append_comm
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.append_nil,
        ptM _ _ hEB'_ev, ptM _ _ hOB'_ev,
        List.filter_cons, List.filter_nil, ite_true, List.flatMap_cons, List.replicate_zero]
      have hp1 : ((EB' ++ OB') ++ [ob0, e0, e1, ob1]).Perm ((OB' ++ [ob0, ob1]) ++ (EB' ++ [e0, e1])) := by
        have hswap : ([ob0, e0, e1, ob1] : List ℕ).Perm ([ob0, ob1] ++ [e0, e1]) := by
          refine Perm.cons ob0 ?_
          exact (Perm.cons e0 (Perm.swap ob1 e1 [])).trans (Perm.swap ob1 e0 [e1])
        refine (Perm.append_left _ hswap).trans ?_
        simp only [List.append_assoc]
        rw [← List.append_assoc EB' OB']
        refine (Perm.append_right _ List.perm_append_comm).trans ?_
        simp only [List.append_assoc]
        apply Perm.append_left
        rw [← List.append_assoc EB' [ob0, ob1]]
        refine (Perm.append_right _ List.perm_append_comm).trans ?_
        simp only [List.append_assoc]
        exact Perm.refl _
      simpa [List.append_assoc] using hp1
  · have hzA_ge2 : 2 ≤ zA := by omega
    let ZB := List.replicate zB 0
    let ZA' := List.replicate (zA - 2) 0
    have hZB_ev : ZB.length % 2 = 0 := by simp [ZB, hzB_ev]
    have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
    let tagged := pT true EB' ++ pT false EA ++ pT true OB' ++ pT false OA' ++
      [(true, ob0, e0), (true, e1, ob1), (false, oa0, 0)] ++ pT true ZB ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        E4 ++ Op ++ [e0, e1, ob1, oa0] ++ List.replicate (zB + zA) 0 := by
      simp only [tagged, E4, Op, List.flatMap_append, ptM _ _ hEB'_ev,
        ptM _ _ hEA_ev, ptM _ _ hOB'_ev, ptM _ _ hOA'_ev,
        ptM _ _ hZB_ev, ptM _ _ hZA'_ev, List.flatMap_cons, 
        List.append_assoc, List.cons_append, List.nil_append, ZB, ZA']
      rw [rep0_add2 zB (zA - 2) (zB + zA) (by omega)]
    have hlen : (E4 ++ Op ++ [e0, e1, ob1, oa0] ++ List.replicate (zB + zA) 0).length =
        2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B4_B1_S4 hlen hE4_len hE4_mem hOp_mem he0 he1.2 (by omega) hoa0
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
        ptM _ _ hEA_ev, ptM _ _ hOA'_ev, ptM _ _ hZA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
        List.flatMap_cons]
      have hZeq : (0 :: ZA') ++ [0] = List.replicate zA 0 := by
        simp only [ZA', show (0 :: List.replicate (zA - 2) 0) = List.replicate 1 0 ++ List.replicate (zA - 2) 0 from rfl,
          show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
      have heq : ((EA ++ OA' ++ [oa0, 0]) ++ ZA') ++ [0] = EA ++ (OA' ++ [oa0]) ++ ((0 :: ZA') ++ [0]) := by
        simp [List.append_assoc]
      rw [heq, hZeq]
      exact Perm.append_right _ List.perm_append_comm
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.append_nil,
        ptM _ _ hEB'_ev, ptM _ _ hOB'_ev, ptM _ _ hZB_ev,
        List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons]
      have hp1 : ((EB' ++ OB') ++ [ob0, e0, e1, ob1]).Perm ((OB' ++ [ob0, ob1]) ++ (EB' ++ [e0, e1])) := by
        have hswap : ([ob0, e0, e1, ob1] : List ℕ).Perm ([ob0, ob1] ++ [e0, e1]) := by
          refine Perm.cons ob0 ?_
          exact (Perm.cons e0 (Perm.swap ob1 e1 [])).trans (Perm.swap ob1 e0 [e1])
        refine (Perm.append_left _ hswap).trans ?_
        simp only [List.append_assoc]
        rw [← List.append_assoc EB' OB']
        refine (Perm.append_right _ List.perm_append_comm).trans ?_
        simp only [List.append_assoc]
        apply Perm.append_left
        rw [← List.append_assoc EB' [ob0, ob1]]
        refine (Perm.append_right _ List.perm_append_comm).trans ?_
        simp only [List.append_assoc]
        exact Perm.refl _
      simpa [ZB, List.append_assoc] using Perm.append_right ZB hp1

lemma m1_S4eo {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hE4 : (EA.length + EB.length) % 4 = 3) (hO_ev : (OA.length + OB.length) % 2 = 0)
    (hOB_od : OB.length % 2 = 1)
    (hcase : (EB.length % 2 = 1 ∧ zB % 2 = 0 ∧ (zB = 0 ∨ 2 ≤ zA)) ∨
      (EB.length % 2 = 0 ∧ zB % 2 = 1 ∧ 1 ≤ zA)) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  have hOA_od : OA.length % 2 = 1 := by omega
  rcases lsL hOA (by omega) with ⟨OA', oa, rfl, hOA'len, hoa, hOA'⟩
  rcases lsL hOB (by omega) with ⟨OB', ob, rfl, hOB'len, hob, hOB'⟩
  have hOA'_ev : OA'.length % 2 = 0 := by simp at hOA_od ⊢; omega
  have hOB'_ev : OB'.length % 2 = 0 := by simp at hOB_od ⊢; omega
  rcases hcase with ⟨hEB_od, hzB_ev, hz⟩ | ⟨hEB_ev, hzB_od, hzA_ge⟩
  ·
    have hEA_ev : EA.length % 2 = 0 := by omega
    have hzA_ev : zA % 2 = 0 := by simp at hA_odd; omega
    have hEall : ∀ x ∈ EB ++ EA, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      simp at hx; rcases hx with h | h; exact hEB x h; exact hEA x h
    rcases lsL3 hEall (by simp; omega) with ⟨E4, e0, e1, e2, hEeq, hE4len, he0, he1, he2, hE4⟩
    let r := E4.length / 4
    have hE4_r : E4.length = 4 * r := by simp [r] at hE4len ⊢; omega
    have hobEB_ev : (ob :: EB).length % 2 = 0 := by simp; omega
    let Op := OA' ++ OB' ++ [ob]
    have hOp_mem : ∀ x ∈ Op, x % 2 = 1 := fun x hx => by
      simp [Op] at hx; rcases hx with h | h | rfl; exact hOA' x h; exact hOB' x h; exact hob
    by_cases hzA0 : zA = 0
    · have hzB0 : zB = 0 := by rcases hz with h | h; exact h; omega
      subst hzA0 hzB0
      let tagged := pT false OA' ++ pT true OB' ++ pT true (ob :: EB) ++ pT false EA
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [oa] =
          Op ++ E4 ++ [e0, e1, e2, oa] ++ List.replicate 0 0 := by
        simp only [tagged, Op, List.flatMap_append, ptM _ _ hOA'_ev,
          ptM _ _ hOB'_ev, ptM _ _ hobEB_ev, ptM _ _ hEA_ev,
          List.replicate_zero, List.append_nil]
        have h1 : OA' ++ OB' ++ (ob :: EB) ++ EA ++ [oa] = (OA' ++ OB' ++ [ob]) ++ (EB ++ EA) ++ [oa] := by
          simp [List.append_assoc]
        rw [h1, hEeq]; simp [List.append_assoc]
      have hlen : (Op ++ E4 ++ [e0, e1, e2, oa] ++ List.replicate 0 0).length = 2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_B1_B4_S4 hlen hE4_r hOp_mem hE4 he0 he1.2 (by omega) hoa
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.append_nil,
          ptM _ _ hOA'_ev, ptM _ _ hEA_ev, List.replicate_zero]
        simp only [List.append_assoc]; exact Perm.append_left _ List.perm_append_comm
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.nil_append, List.append_nil,
          ptM _ _ hOB'_ev, ptM _ _ hobEB_ev, List.replicate_zero]
        exact Perm.of_eq (by simp [List.append_assoc])
    · have hzA_ge2 : 2 ≤ zA := by omega
      let ZB := List.replicate zB 0
      let ZA' := List.replicate (zA - 2) 0
      have hZB_ev : ZB.length % 2 = 0 := by simp [ZB, hzB_ev]
      have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
      let tagged := pT false OA' ++ pT true OB' ++ pT true (ob :: EB) ++ pT false EA ++
        [(false, oa, 0)] ++ pT true ZB ++ pT false ZA'
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
          Op ++ E4 ++ [e0, e1, e2, oa] ++ List.replicate (zB + zA) 0 := by
        simp only [tagged, Op, List.flatMap_append, ptM _ _ hOA'_ev,
          ptM _ _ hOB'_ev, ptM _ _ hobEB_ev, ptM _ _ hEA_ev,
          ptM _ _ hZB_ev, ptM _ _ hZA'_ev, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hZ : (0 :: ZB) ++ ZA' ++ [0] = List.replicate (zB + zA) 0 := by
          simp only [ZB, ZA', show (0 :: List.replicate zB 0) = List.replicate 1 0 ++ List.replicate zB 0 from rfl,
            show [0] = List.replicate 1 0 from rfl, ← List.replicate_add]; congr 1; omega
        have h1 : (((((OA' ++ OB') ++ (ob :: EB)) ++ EA) ++ [oa, 0]) ++ ZB ++ ZA') ++ [0] =
            ((OA' ++ OB' ++ [ob]) ++ (EB ++ EA) ++ [oa]) ++ ((0 :: ZB) ++ ZA' ++ [0]) := by
          simp [List.append_assoc]
        rw [h1, hEeq, hZ]; simp [List.append_assoc]
      have hlen : (Op ++ E4 ++ [e0, e1, e2, oa] ++ List.replicate (zB + zA) 0).length =
          2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_B1_B4_S4 hlen hE4_r hOp_mem hE4 he0 he1.2 (by omega) hoa
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.flatMap_nil, List.append_nil,
          ptM _ _ hOA'_ev, ptM _ _ hEA_ev, ptM _ _ hZA'_ev,
          List.filter_cons, List.filter_nil, Bool.not_false, ite_true, List.flatMap_cons]
        have hZeq : (0 :: ZA') ++ [0] = List.replicate zA 0 := by
          simp only [ZA', show (0 :: List.replicate (zA - 2) 0) = List.replicate 1 0 ++ List.replicate (zA - 2) 0 from rfl,
            show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
        have heq : ((OA' ++ EA ++ [oa, 0]) ++ ZA') ++ [0] = (OA' ++ (EA ++ [oa])) ++ ((0 :: ZA') ++ [0]) := by
          simp [List.append_assoc]
        rw [heq, hZeq]
        apply Perm.append_right
        have : OA' ++ (EA ++ [oa]) = OA' ++ EA ++ [oa] := by simp [List.append_assoc]
        rw [this]; simp only [List.append_assoc]
        exact Perm.append_left _ List.perm_append_comm
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.nil_append, List.append_nil,
          ptM _ _ hOB'_ev, ptM _ _ hobEB_ev, ptM _ _ hZB_ev,
          List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false]
        exact Perm.of_eq (by simp [ZB, List.append_assoc])
  ·
    have hEA_od : EA.length % 2 = 1 := by omega
    have hzA_od : zA % 2 = 1 := by simp at hA_odd; omega
    have hEall : ∀ x ∈ EA ++ EB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      simp at hx; rcases hx with h | h; exact hEA x h; exact hEB x h
    rcases lsL3 hEall (by simp; omega) with ⟨E4, e0, e1, e2, hEeq, hE4len, he0, he1, he2, hE4⟩
    let r := E4.length / 4
    have hE4_r : E4.length = 4 * r := by simp [r] at hE4len ⊢; omega
    have hoaEA_ev : (oa :: EA).length % 2 = 0 := by simp; omega
    let Op := OB' ++ OA' ++ [oa]
    have hOp_mem : ∀ x ∈ Op, x % 2 = 1 := fun x hx => by
      simp [Op] at hx; rcases hx with h | h | rfl; exact hOB' x h; exact hOA' x h; exact hoa
    let ZB' := List.replicate (zB - 1) 0
    let ZA' := List.replicate (zA - 1) 0
    have hZB'_ev : ZB'.length % 2 = 0 := by simp [ZB']; omega
    have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
    let tagged := pT true OB' ++ pT false OA' ++ pT false (oa :: EA) ++ pT true EB ++
      [(true, ob, 0)] ++ pT true ZB' ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        Op ++ E4 ++ [e0, e1, e2, ob] ++ List.replicate (zB + zA) 0 := by
      simp only [tagged, Op, List.flatMap_append, ptM _ _ hOB'_ev,
        ptM _ _ hOA'_ev, ptM _ _ hoaEA_ev, ptM _ _ hEB_ev,
        ptM _ _ hZB'_ev, ptM _ _ hZA'_ev, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hZ : (0 :: ZB') ++ ZA' ++ [0] = List.replicate (zB + zA) 0 := by
        simp only [ZB', ZA',
          show (0 :: List.replicate (zB - 1) 0) = List.replicate 1 0 ++ List.replicate (zB - 1) 0 from rfl,
          show [0] = List.replicate 1 0 from rfl, ← List.replicate_add]; congr 1; omega
      have h1 : (((((OB' ++ OA') ++ (oa :: EA)) ++ EB) ++ [ob, 0]) ++ ZB' ++ ZA') ++ [0] =
          ((OB' ++ OA' ++ [oa]) ++ (EA ++ EB) ++ [ob]) ++ ((0 :: ZB') ++ ZA' ++ [0]) := by
        simp [List.append_assoc]
      rw [h1, hEeq, hZ]; simp [List.append_assoc]
    have hlen : (Op ++ E4 ++ [e0, e1, e2, ob] ++ List.replicate (zB + zA) 0).length =
        2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B1_B4_S4 hlen hE4_r hOp_mem hE4 he0 he1.2 (by omega) hob
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.nil_append, List.append_nil,
        ptM _ _ hOA'_ev, ptM _ _ hoaEA_ev, ptM _ _ hZA'_ev,
        List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false]
      refine Perm.of_eq ?_
      simp only [List.append_assoc, List.cons_append, List.nil_append, ZA',
        show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show zA - 1 + 1 = zA by omega]
    · simp only [tagged, List.filter_append, ptT, ptF,
        List.flatMap_append, List.flatMap_nil, List.append_nil,
        ptM _ _ hOB'_ev, ptM _ _ hEB_ev, ptM _ _ hZB'_ev,
        List.filter_cons, List.filter_nil, ite_true, List.flatMap_cons]
      have hZeq : 0 :: ZB' = List.replicate zB 0 := by
        simp only [ZB', show (0 :: List.replicate (zB - 1) 0) = List.replicate 1 0 ++ List.replicate (zB - 1) 0 from rfl,
          ← List.replicate_add, show 1 + (zB - 1) = zB by omega]
      have heq : (OB' ++ EB ++ [ob, 0]) ++ ZB' = (OB' ++ (EB ++ [ob])) ++ (0 :: ZB') := by
        simp [List.append_assoc]
      rw [heq, hZeq]
      apply Perm.append_right
      rw [List.append_assoc]
      exact Perm.append_left _ List.perm_append_comm

lemma m1_S5 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hE4 : (EA.length + EB.length) % 4 = 1) (hO_ev : (OA.length + OB.length) % 2 = 0)
    (hO_ge4 : 4 ≤ OA.length + OB.length) (hOB_od : OB.length % 2 = 1)
    (hcase : (EB.length % 2 = 1 ∧ zB % 2 = 0 ∧ (zB = 0 ∨ 2 ≤ zA)) ∨
      (EB.length % 2 = 0 ∧ zB % 2 = 1 ∧ 1 ≤ zA)) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  have hOA_od : OA.length % 2 = 1 := by omega
  rcases hcase with ⟨hEB_od, hzB_ev, hz⟩ | ⟨hEB_ev, hzB_od, hzA_ge⟩
  ·
    have hEA_ev : EA.length % 2 = 0 := by omega
    have hzA_ev : zA % 2 = 0 := by omega
    rcases lsL hEB (by omega) with ⟨EB', e0, rfl, hEB'len, he0, hEB'⟩
    have hEB'_ev : EB'.length % 2 = 0 := by simp at hEB_od ⊢; omega
    let E4 := EA ++ EB'
    let r := E4.length / 4
    have hE4_r : E4.length = 4 * r := by simp [E4, r] at hE4 ⊢; omega
    have hE4_mem : ∀ x ∈ E4, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      simp [E4] at hx; rcases hx with h | h; exact hEA x h; exact hEB' x h
    have hsplitO : ∃ (OA' OB' : List ℕ) (o1 o2 o3 o4 : ℕ) (b23 : Bool),
        OA'.length % 2 = 0 ∧ OB'.length % 2 = 0 ∧
        (∀ x ∈ OA', x % 2 = 1) ∧ (∀ x ∈ OB', x % 2 = 1) ∧
        o1 % 2 = 1 ∧ o2 % 2 = 1 ∧ o3 % 2 = 1 ∧ o4 % 2 = 1 ∧
        OA.Perm (OA' ++ (if b23 then [] else [o2, o3]) ++ [o4]) ∧
        OB.Perm (OB' ++ [o1] ++ (if b23 then [o2, o3] else [])) := by
      by_cases hOA3 : 3 ≤ OA.length
      · rcases lsL3 hOA hOA3 with ⟨OA', o2, o3, o4, rfl, _, ho2, ho3, ho4, hOA'⟩
        rcases lsL hOB (by omega) with ⟨OB', o1, rfl, _, ho1, hOB'⟩
        exact ⟨OA', OB', o1, o2, o3, o4, false, by simp at hOA_od ⊢; omega, by simp at hOB_od ⊢; omega,
          hOA', hOB', ho1, ho2, ho3, ho4, Perm.of_eq (by simp [List.append_assoc]),
          Perm.of_eq (by simp)⟩
      · have hOB3 : 3 ≤ OB.length := by omega
        rcases lsL hOA (by omega) with ⟨OA', o4, rfl, _, ho4, hOA'⟩
        rcases lsL3 hOB hOB3 with ⟨OB', o1, o2, o3, rfl, _, ho1, ho2, ho3, hOB'⟩
        exact ⟨OA', OB', o1, o2, o3, o4, true, by simp at hOA_od ⊢; omega, by simp at hOB_od ⊢; omega,
          hOA', hOB', ho1, ho2, ho3, ho4, Perm.of_eq (by simp),
          Perm.of_eq (by simp [List.append_assoc])⟩
    rcases hsplitO with ⟨OA', OB', o1, o2, o3, o4, b23, hOA'_ev, hOB'_ev, hOA', hOB', ho1, ho2, ho3, ho4, hOAp, hOBp⟩
    let Op := OA' ++ OB'
    have hOp_mem : ∀ x ∈ Op, x % 2 = 1 := fun x hx => by
      simp [Op] at hx; rcases hx with h | h; exact hOA' x h; exact hOB' x h
    by_cases hzA0 : zA = 0
    · have hzB0 : zB = 0 := by rcases hz with h | h; exact h; omega
      subst hzA0 hzB0
      let tagged := pT false OA' ++ pT true OB' ++ pT false EA ++ pT true EB' ++
        [(true, e0, o1), (b23, o2, o3)]
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [o4] =
          Op ++ E4 ++ [e0, o1, o2, o3, o4] ++ List.replicate 0 0 := by
        simp only [tagged, Op, E4, List.flatMap_append, ptM _ _ hOA'_ev,
          ptM _ _ hOB'_ev, ptM _ _ hEA_ev, ptM _ _ hEB'_ev,
          List.flatMap_cons, List.flatMap_nil, List.replicate_zero, List.append_nil,
          List.append_assoc, List.cons_append, List.nil_append]
      have hlen : (Op ++ E4 ++ [e0, o1, o2, o3, o4] ++ List.replicate 0 0).length = 2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_B1_B4_S5 hlen hE4_r hOp_mem hE4_mem he0 ho1 ho2 ho3 (by omega)
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · cases b23
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.append_nil,
            ptM _ _ hOA'_ev, ptM _ _ hEA_ev,
            List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
            List.flatMap_cons, List.replicate_zero]
          have hp : (OA' ++ EA ++ [o2, o3, o4]).Perm ((OA' ++ [o2, o3] ++ [o4]) ++ EA) := by
            simp only [List.append_assoc]; apply Perm.append_left; exact List.perm_append_comm
          exact (Perm.of_eq (by simp [List.append_assoc])).trans
            (hp.trans (Perm.append_right EA (by simpa using hOAp.symm)))
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.append_nil,
            ptM _ _ hOA'_ev, ptM _ _ hEA_ev,
            List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ite_false, List.replicate_zero]
          have hp : (OA' ++ EA ++ [o4]).Perm ((OA' ++ [] ++ [o4]) ++ EA) := by
            simp only [List.append_assoc, List.nil_append]; apply Perm.append_left; exact List.perm_append_comm
          exact hp.trans (Perm.append_right EA (by simpa using hOAp.symm))
      · cases b23
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
            ptM _ _ hOB'_ev, ptM _ _ hEB'_ev,
            List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons, List.replicate_zero]
          have hp : (OB' ++ EB' ++ [e0, o1]).Perm ((OB' ++ [o1] ++ []) ++ (EB' ++ [e0])) := by
            have h1 : ([e0, o1] : List ℕ).Perm ([o1] ++ [e0]) := Perm.swap o1 e0 []
            refine (Perm.append_left _ h1).trans ?_
            simp only [List.append_assoc, List.append_nil]
            apply Perm.append_left
            rw [← List.append_assoc]
            refine (Perm.append_right _ List.perm_append_comm).trans ?_
            simp only [List.append_assoc]; exact Perm.refl _
          exact hp.trans (Perm.append_right _ (by simpa using hOBp.symm))
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
            ptM _ _ hOB'_ev, ptM _ _ hEB'_ev,
            List.filter_cons, List.filter_nil, ite_true, List.flatMap_cons, List.replicate_zero]
          have hp : (OB' ++ EB' ++ [e0, o1, o2, o3]).Perm ((OB' ++ [o1] ++ [o2, o3]) ++ (EB' ++ [e0])) := by
            have h1 : ([e0, o1, o2, o3] : List ℕ).Perm ([o1, o2, o3] ++ [e0]) := by
              exact (Perm.swap o1 e0 [o2, o3]).trans
                (Perm.cons o1 ((Perm.swap o2 e0 [o3]).trans
                  (Perm.cons o2 (Perm.swap o3 e0 []))))
            refine (Perm.append_left _ h1).trans ?_
            simp only [List.append_assoc]
            apply Perm.append_left
            rw [← List.append_assoc]
            refine (Perm.append_right _ List.perm_append_comm).trans ?_
            simp only [List.append_assoc]; exact Perm.refl _
          exact hp.trans (Perm.append_right _ (by simpa using hOBp.symm))
    · have hzA_ge2 : 2 ≤ zA := by omega
      let ZB := List.replicate zB 0
      let ZA' := List.replicate (zA - 2) 0
      have hZB_ev : ZB.length % 2 = 0 := by simp [ZB, hzB_ev]
      have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
      let tagged := pT false OA' ++ pT true OB' ++ pT false EA ++ pT true EB' ++
        [(true, e0, o1), (b23, o2, o3), (false, o4, 0)] ++ pT true ZB ++ pT false ZA'
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
          Op ++ E4 ++ [e0, o1, o2, o3, o4] ++ List.replicate (zB + zA) 0 := by
        simp only [tagged, Op, E4, List.flatMap_append, ptM _ _ hOA'_ev,
          ptM _ _ hOB'_ev, ptM _ _ hEA_ev, ptM _ _ hEB'_ev,
          ptM _ _ hZB_ev, ptM _ _ hZA'_ev, List.flatMap_cons, 
          List.append_assoc, List.cons_append, List.nil_append, ZB, ZA']
        rw [rep0_add2 zB (zA - 2) (zB + zA) (by omega)]
      have hlen : (Op ++ E4 ++ [e0, o1, o2, o3, o4] ++ List.replicate (zB + zA) 0).length =
          2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_B1_B4_S5 hlen hE4_r hOp_mem hE4_mem he0 ho1 ho2 ho3 (by omega)
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · have hZeq : (0 :: ZA') ++ [0] = List.replicate zA 0 := by
          simp only [ZA', show (0 :: List.replicate (zA - 2) 0) = List.replicate 1 0 ++ List.replicate (zA - 2) 0 from rfl,
            show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
        cases b23
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
            ptM _ _ hOA'_ev, ptM _ _ hEA_ev, ptM _ _ hZA'_ev,
            List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
            List.flatMap_cons, List.cons_append]
          have heq : ((OA' ++ EA ++ [o2, o3, o4, 0]) ++ ZA') ++ [0] = (OA' ++ EA ++ [o2, o3, o4]) ++ ((0 :: ZA') ++ [0]) := by
            simp [List.append_assoc]
          rw [heq, hZeq]
          apply Perm.append_right
          have hp : (OA' ++ EA ++ [o2, o3, o4]).Perm ((OA' ++ [o2, o3] ++ [o4]) ++ EA) := by
            simp only [List.append_assoc]; apply Perm.append_left; exact List.perm_append_comm
          exact hp.trans (Perm.append_right EA (by simpa using hOAp.symm))
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.append_nil,
            ptM _ _ hOA'_ev, ptM _ _ hEA_ev, ptM _ _ hZA'_ev,
            List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
            List.flatMap_cons]
          have heq : ((OA' ++ EA ++ [o4, 0]) ++ ZA') ++ [0] = (OA' ++ EA ++ [o4]) ++ ((0 :: ZA') ++ [0]) := by
            simp [List.append_assoc]
          rw [heq, hZeq]
          apply Perm.append_right
          have hp : (OA' ++ EA ++ [o4]).Perm ((OA' ++ [] ++ [o4]) ++ EA) := by
            simp only [List.append_assoc, List.nil_append]; apply Perm.append_left; exact List.perm_append_comm
          exact hp.trans (Perm.append_right EA (by simpa using hOAp.symm))
      · cases b23
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
            ptM _ _ hOB'_ev, ptM _ _ hEB'_ev, ptM _ _ hZB_ev,
            List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons]
          apply Perm.append_right ZB
          have hp : (OB' ++ EB' ++ [e0, o1]).Perm ((OB' ++ [o1] ++ []) ++ (EB' ++ [e0])) := by
            have h1 : ([e0, o1] : List ℕ).Perm ([o1] ++ [e0]) := Perm.swap o1 e0 []
            refine (Perm.append_left _ h1).trans ?_
            simp only [List.append_assoc, List.append_nil]
            apply Perm.append_left
            rw [← List.append_assoc]
            refine (Perm.append_right _ List.perm_append_comm).trans ?_
            simp only [List.append_assoc]; exact Perm.refl _
          exact hp.trans (Perm.append_right _ (by simpa using hOBp.symm))
        · simp only [tagged, List.filter_append, ptT, ptF,
            List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
            ptM _ _ hOB'_ev, ptM _ _ hEB'_ev, ptM _ _ hZB_ev,
            List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons]
          apply Perm.append_right ZB
          have hp : (OB' ++ EB' ++ [e0, o1, o2, o3]).Perm ((OB' ++ [o1] ++ [o2, o3]) ++ (EB' ++ [e0])) := by
            have h1 : ([e0, o1, o2, o3] : List ℕ).Perm ([o1, o2, o3] ++ [e0]) := by
              exact (Perm.swap o1 e0 [o2, o3]).trans
                (Perm.cons o1 ((Perm.swap o2 e0 [o3]).trans
                  (Perm.cons o2 (Perm.swap o3 e0 []))))
            refine (Perm.append_left _ h1).trans ?_
            simp only [List.append_assoc]
            apply Perm.append_left
            rw [← List.append_assoc]
            refine (Perm.append_right _ List.perm_append_comm).trans ?_
            simp only [List.append_assoc]; exact Perm.refl _
          exact hp.trans (Perm.append_right _ (by simpa using hOBp.symm))
  ·
    have hEA_od : EA.length % 2 = 1 := by omega
    have hzA_od : zA % 2 = 1 := by omega
    rcases lsL hEA (by omega) with ⟨EA', e0, rfl, hEA'len, he0, hEA'⟩
    have hEA'_ev : EA'.length % 2 = 0 := by simp at hEA_od ⊢; omega
    let E4 := EB ++ EA'
    let r := E4.length / 4
    have hE4_r : E4.length = 4 * r := by simp [E4, r] at hE4 ⊢; omega
    have hE4_mem : ∀ x ∈ E4, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
      simp [E4] at hx; rcases hx with h | h; exact hEB x h; exact hEA' x h
    have hsplitO : ∃ (OA' OB' : List ℕ) (o1 o2 o3 o4 : ℕ) (b23 : Bool),
        OA'.length % 2 = 0 ∧ OB'.length % 2 = 0 ∧
        (∀ x ∈ OA', x % 2 = 1) ∧ (∀ x ∈ OB', x % 2 = 1) ∧
        o1 % 2 = 1 ∧ o2 % 2 = 1 ∧ o3 % 2 = 1 ∧ o4 % 2 = 1 ∧
        OA.Perm (OA' ++ [o1] ++ (if b23 then [] else [o2, o3])) ∧
        OB.Perm (OB' ++ (if b23 then [o2, o3] else []) ++ [o4]) := by
      by_cases hOA3 : 3 ≤ OA.length
      · rcases lsL3 hOA hOA3 with ⟨OA', o1, o2, o3, rfl, _, ho1, ho2, ho3, hOA'⟩
        rcases lsL hOB (by omega) with ⟨OB', o4, rfl, _, ho4, hOB'⟩
        exact ⟨OA', OB', o1, o2, o3, o4, false, by simp at hOA_od ⊢; omega, by simp at hOB_od ⊢; omega,
          hOA', hOB', ho1, ho2, ho3, ho4, Perm.of_eq (by simp [List.append_assoc]),
          Perm.of_eq (by simp)⟩
      · have hOB3 : 3 ≤ OB.length := by omega
        rcases lsL hOA (by omega) with ⟨OA', o1, rfl, _, ho1, hOA'⟩
        rcases lsL3 hOB hOB3 with ⟨OB', o2, o3, o4, rfl, _, ho2, ho3, ho4, hOB'⟩
        exact ⟨OA', OB', o1, o2, o3, o4, true, by simp at hOA_od ⊢; omega, by simp at hOB_od ⊢; omega,
          hOA', hOB', ho1, ho2, ho3, ho4, Perm.of_eq (by simp),
          Perm.of_eq (by simp [List.append_assoc])⟩
    rcases hsplitO with ⟨OA', OB', o1, o2, o3, o4, b23, hOA'_ev, hOB'_ev, hOA', hOB', ho1, ho2, ho3, ho4, hOAp, hOBp⟩
    let Op := OA' ++ OB'
    have hOp_mem : ∀ x ∈ Op, x % 2 = 1 := fun x hx => by
      simp [Op] at hx; rcases hx with h | h; exact hOA' x h; exact hOB' x h
    let ZB' := List.replicate (zB - 1) 0
    let ZA' := List.replicate (zA - 1) 0
    have hZB'_ev : ZB'.length % 2 = 0 := by simp [ZB']; omega
    have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
    let tagged := pT false OA' ++ pT true OB' ++ pT true EB ++ pT false EA' ++
      [(false, e0, o1), (b23, o2, o3), (true, o4, 0)] ++ pT true ZB' ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        Op ++ E4 ++ [e0, o1, o2, o3, o4] ++ List.replicate (zB + zA) 0 := by
      simp only [tagged, Op, E4, List.flatMap_append, ptM _ _ hOA'_ev,
        ptM _ _ hOB'_ev, ptM _ _ hEB_ev, ptM _ _ hEA'_ev,
        ptM _ _ hZB'_ev, ptM _ _ hZA'_ev, List.flatMap_cons, 
        List.append_assoc, List.cons_append, List.nil_append, ZB', ZA']
      rw [rep0_add2 (zB - 1) (zA - 1) (zB + zA) (by omega)]
    have hlen : (Op ++ E4 ++ [e0, o1, o2, o3, o4] ++ List.replicate (zB + zA) 0).length =
        2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B1_B4_S5 hlen hE4_r hOp_mem hE4_mem he0 ho1 ho2 ho3 (by omega)
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · have hZeq : ZA' ++ [0] = List.replicate zA 0 := by
        simp only [ZA', show [0] = List.replicate 1 0 from rfl, ← List.replicate_add,
          show zA - 1 + 1 = zA by omega]
      cases b23
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
          ptM _ _ hOA'_ev, ptM _ _ hEA'_ev, ptM _ _ hZA'_ev,
          List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
          List.flatMap_cons, List.cons_append]
        rw [List.append_assoc, hZeq]
        apply Perm.append_right
        have hp : (OA' ++ EA' ++ [e0, o1, o2, o3]).Perm ((OA' ++ [o1] ++ [o2, o3]) ++ (EA' ++ [e0])) := by
          have h1 : ([e0, o1, o2, o3] : List ℕ).Perm ([o1, o2, o3] ++ [e0]) :=
            (Perm.swap o1 e0 [o2, o3]).trans
              (Perm.cons o1 ((Perm.swap o2 e0 [o3]).trans
                (Perm.cons o2 (Perm.swap o3 e0 []))))
          refine (Perm.append_left _ h1).trans ?_
          simp only [List.append_assoc]; apply Perm.append_left
          rw [← List.append_assoc]
          refine (Perm.append_right _ List.perm_append_comm).trans ?_
          simp only [List.append_assoc]; exact Perm.refl _
        exact hp.trans (Perm.append_right _ (by simpa using hOAp.symm))
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.flatMap_nil, List.append_nil,
          ptM _ _ hOA'_ev, ptM _ _ hEA'_ev, ptM _ _ hZA'_ev,
          List.filter_cons, List.filter_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
          List.flatMap_cons]
        rw [List.append_assoc, hZeq]
        apply Perm.append_right
        have hp : (OA' ++ EA' ++ [e0, o1]).Perm ((OA' ++ [o1] ++ []) ++ (EA' ++ [e0])) := by
          have h1 : ([e0, o1] : List ℕ).Perm ([o1] ++ [e0]) := Perm.swap o1 e0 []
          refine (Perm.append_left _ h1).trans ?_
          simp only [List.append_assoc, List.append_nil]; apply Perm.append_left
          rw [← List.append_assoc]
          refine (Perm.append_right _ List.perm_append_comm).trans ?_
          simp only [List.append_assoc]; exact Perm.refl _
        exact hp.trans (Perm.append_right _ (by simpa using hOAp.symm))
    · have hZeq : 0 :: ZB' = List.replicate zB 0 := by
        simp only [ZB', show (0 :: List.replicate (zB - 1) 0) = List.replicate 1 0 ++ List.replicate (zB - 1) 0 from rfl,
          ← List.replicate_add, show 1 + (zB - 1) = zB by omega]
      cases b23
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
          ptM _ _ hOB'_ev, ptM _ _ hEB_ev, ptM _ _ hZB'_ev,
          List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons]
        have heq : (OB' ++ EB ++ [o4, 0]) ++ ZB' = (OB' ++ EB ++ [o4]) ++ (0 :: ZB') := by
          simp [List.append_assoc]
        rw [heq, hZeq]
        apply Perm.append_right
        have hp : (OB' ++ EB ++ [o4]).Perm ((OB' ++ [] ++ [o4]) ++ EB) := by
          simp only [List.append_assoc, List.nil_append]; apply Perm.append_left; exact List.perm_append_comm
        exact hp.trans (Perm.append_right EB (by simpa using hOBp.symm))
      · simp only [tagged, List.filter_append, ptT, ptF,
          List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_nil,
          ptM _ _ hOB'_ev, ptM _ _ hEB_ev, ptM _ _ hZB'_ev,
          List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons,
          List.cons_append]
        have heq : (OB' ++ EB ++ [o2, o3, o4, 0]) ++ ZB' = (OB' ++ EB ++ [o2, o3, o4]) ++ (0 :: ZB') := by
          simp [List.append_assoc]
        rw [heq, hZeq]
        apply Perm.append_right
        have hp : (OB' ++ EB ++ [o2, o3, o4]).Perm ((OB' ++ [o2, o3] ++ [o4]) ++ EB) := by
          simp only [List.append_assoc]; apply Perm.append_left; exact List.perm_append_comm
        exact hp.trans (Perm.append_right EB (by simpa using hOBp.symm))

lemma ptEv (b : Bool) (L : List ℕ)
    (hL : ∀ x ∈ L, 2 ≤ x ∧ x % 2 = 0) :
    ∀ t ∈ pT b L, (2 ≤ t.2.1 ∧ t.2.1 % 2 = 0) ∧ (2 ≤ t.2.2 ∧ t.2.2 % 2 = 0) := by
  match L with
  | [] => simp [pT]
  | [x] => simp [pT]
  | x :: y :: rest =>
    intro t ht
    simp only [pT, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨hL x (by simp), hL y (by simp)⟩
    · exact ptEv b rest (fun z hz => hL z (by simp [hz])) t ht

lemma m1_S7 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hA_odd : (OA.length + EA.length + zA) % 2 = 1)
    (hE4 : (EA.length + EB.length) % 4 = 1) (hE_ge5 : 5 ≤ EA.length + EB.length)
    (hOA1 : OA.length = 1) (hOB1 : OB.length = 1)
    (hcase : (EB.length % 2 = 1 ∧ zB % 2 = 0 ∧ (zB = 0 ∨ 2 ≤ zA)) ∨
      (EB.length % 2 = 0 ∧ zB % 2 = 1 ∧ 1 ≤ zA)) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  rcases List.length_eq_one_iff.mp hOA1 with ⟨oa, rfl⟩
  rcases List.length_eq_one_iff.mp hOB1 with ⟨ob, rfl⟩
  have hoa : oa % 2 = 1 := hOA oa (by simp)
  have hob : ob % 2 = 1 := hOB ob (by simp)
  have splitP : ∀ (P : List (Bool × ℕ × ℕ)),
      2 ≤ P.length →
      (∀ t ∈ P, (2 ≤ t.2.1 ∧ t.2.1 % 2 = 0) ∧ (2 ≤ t.2.2 ∧ t.2.2 % 2 = 0)) →
      ∃ (P_front : List (Bool × ℕ × ℕ)) (p_last : Bool × ℕ × ℕ) (E4 : List ℕ) (e0 e1 : ℕ),
        P = P_front ++ [p_last] ∧
        P_front.flatMap (fun t => [t.2.1, t.2.2]) = E4 ++ [e0, e1] ∧
        E4.length = 2 * P.length - 4 ∧
        (∀ x ∈ E4, 2 ≤ x ∧ x % 2 = 0) ∧
        (2 ≤ e0 ∧ e0 % 2 = 0) ∧ (2 ≤ e1 ∧ e1 % 2 = 0) ∧
        (2 ≤ p_last.2.1 ∧ p_last.2.1 % 2 = 0) ∧ (2 ≤ p_last.2.2 ∧ p_last.2.2 % 2 = 0) := by
    intro P hPlen hPmem
    let P_front := P.take (P.length - 1)
    let p_last := P[P.length - 1]'(by omega)
    have hPeq : P = P_front ++ [p_last] := by
      have h1 := (List.take_append_drop (P.length - 1) P).symm
      have hd : P.drop (P.length - 1) = [p_last] := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0; simp [List.getElem_drop, p_last]
      rwa [hd] at h1
    have hPf_flat_mem : ∀ x ∈ P_front.flatMap (fun t => [t.2.1, t.2.2]), 2 ≤ x ∧ x % 2 = 0 := by
      intro x hx
      rw [List.mem_flatMap] at hx
      rcases hx with ⟨t, ht, hx⟩
      have hm := hPmem t (List.mem_of_mem_take ht)
      simp at hx; rcases hx with rfl | rfl; exact hm.1; exact hm.2
    have hPf_len : (P_front.flatMap (fun t => [t.2.1, t.2.2])).length = 2 * P.length - 2 := by
      rw [tagged_flatMap_length]; simp [P_front]; omega
    rcases lsL2 hPf_flat_mem (by omega) with ⟨E4, e0, e1, hE4eq, hE4len, he0, he1, hE4⟩
    have hpl := hPmem p_last (List.getElem_mem _)
    exact ⟨P_front, p_last, E4, e0, e1, hPeq, hE4eq, by omega, hE4, he0, he1, hpl.1, hpl.2⟩
  rcases hcase with ⟨hEB_od, hzB_ev, hz⟩ | ⟨hEB_ev, hzB_od, hzA_ge⟩
  ·
    have hEA_ev : EA.length % 2 = 0 := by omega
    have hzA_ev : zA % 2 = 0 := by simp at hA_odd; omega
    rcases lsL hEB (by omega) with ⟨EB', e3, rfl, hEB'len, he3, hEB'⟩
    have hEB'_ev : EB'.length % 2 = 0 := by simp at hEB_od ⊢; omega
    let P := pT true EB' ++ pT false EA
    have hPlen : P.length = (EB'.length + EA.length) / 2 := by
      simp [P, ptL true EB' hEB'_ev, ptL false EA hEA_ev]; omega
    have hPmem : ∀ t ∈ P, (2 ≤ t.2.1 ∧ t.2.1 % 2 = 0) ∧ (2 ≤ t.2.2 ∧ t.2.2 % 2 = 0) := by
      intro t ht; simp [P] at ht
      rcases ht with h | h
      · exact ptEv true EB' hEB' t h
      · exact ptEv false EA hEA t h
    rcases splitP P (by simp at hE_ge5; omega) hPmem with
      ⟨P_front, p_last, E4, e0, e1, hPeq, hPf_flat, hE4len, hE4, he0, he1, he4, he5⟩
    let r := E4.length / 4
    have hE4_r : E4.length = 4 * r := by simp [r] at hE4len ⊢; omega
    have hP_filter_A : ((P_front ++ [p_last]).filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) = EA := by
      rw [← hPeq]
      simp [P, List.filter_append, ptT, ptF, ptM _ _ hEA_ev]
    have hP_filter_B : ((P_front ++ [p_last]).filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) = EB' := by
      rw [← hPeq]
      simp [P, List.filter_append, ptT, ptF, ptM _ _ hEB'_ev]
    by_cases hzA0 : zA = 0
    · have hzB0 : zB = 0 := by rcases hz with h | h; exact h; omega
      subst hzA0 hzB0
      let tagged := P_front ++ [(true, ob, e3), p_last]
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [oa] =
          E4 ++ [e0, e1, ob, e3, p_last.2.1, p_last.2.2, oa] ++ List.replicate 0 0 := by
        simp only [tagged, List.flatMap_append, hPf_flat, List.flatMap_cons, List.flatMap_nil,
          List.replicate_zero, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      have hlen : (E4 ++ [e0, e1, ob, e3, p_last.2.1, p_last.2.2, oa] ++ List.replicate 0 0).length =
          2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_B4_S7 hlen hE4_r hE4 he0 he1 hob he3 he4 he5 hoa
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · have hf : tagged.filter (fun t => !t.1) = (P_front ++ [p_last]).filter (fun t => !t.1) := by
          simp [tagged, List.filter_append, List.filter_cons]
        rw [hf, hP_filter_A]
        simp only [List.replicate_zero, List.append_nil]
        exact List.perm_append_comm
      · have hf : (tagged.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) =
            ((P_front.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2])) ++ [ob, e3] ++
            (([p_last].filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2])) := by
          simp [tagged, List.filter_append, List.filter_cons, List.filter_nil, List.flatMap_append, List.append_assoc]
        rw [hf]
        have hp1 : ((P_front.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [ob, e3] ++
            ([p_last].filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2])).Perm
            (((P_front ++ [p_last]).filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [ob, e3]) := by
          simp only [List.filter_append, List.flatMap_append, List.append_assoc]
          apply Perm.append_left; exact List.perm_append_comm
        refine hp1.trans ?_
        rw [hP_filter_B]
        simp only [List.replicate_zero, List.append_nil]
        exact List.perm_append_comm.trans
          (Perm.cons ob (List.perm_append_comm : ([e3] ++ EB').Perm (EB' ++ [e3])))
    · have hzA_ge2 : 2 ≤ zA := by omega
      let ZB := List.replicate zB 0
      let ZA' := List.replicate (zA - 2) 0
      have hZB_ev : ZB.length % 2 = 0 := by simp [ZB, hzB_ev]
      have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
      let tagged := P_front ++ [(true, ob, e3), p_last, (false, oa, 0)] ++ pT true ZB ++ pT false ZA'
      have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
          E4 ++ [e0, e1, ob, e3, p_last.2.1, p_last.2.2, oa] ++ List.replicate (zB + zA) 0 := by
        simp only [tagged, List.flatMap_append, hPf_flat, ptM _ _ hZB_ev,
          ptM _ _ hZA'_ev, List.flatMap_cons, 
          List.append_assoc, List.cons_append, List.nil_append, ZB, ZA']
        rw [rep0_add2 zB (zA - 2) (zB + zA) (by omega)]
      have hlen : (E4 ++ [e0, e1, ob, e3, p_last.2.1, p_last.2.2, oa] ++ List.replicate (zB + zA) 0).length =
          2 * tagged.length + 1 := by
        rw [← hflat, List.length_append, tagged_flatMap_length]; simp
      obtain ⟨aa⟩ := altAlloc_B4_S7 hlen hE4_r hE4 he0 he1 hob he3 he4 he5 hoa
      rw [← hflat] at aa
      refine m1TP aa ?_ ?_
      · have hZeq : (0 :: ZA') ++ [0] = List.replicate zA 0 := by
          simp only [ZA', show (0 :: List.replicate (zA - 2) 0) = List.replicate 1 0 ++ List.replicate (zA - 2) 0 from rfl,
            show [0] = List.replicate 1 0 from rfl, ← List.replicate_add, show 1 + (zA - 2) + 1 = zA by omega]
        have hf : (tagged.filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
            ((P_front ++ [p_last]).filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [oa] ++
            ((0 :: ZA') ++ [0]) := by
          cases hb : p_last.1 <;>
            simp [tagged, hb, List.filter_append, ptT, ptF,
              List.flatMap_append, ptM _ _ hZA'_ev, List.append_assoc]
        rw [hf, hP_filter_A, hZeq]
        exact Perm.append_right _ List.perm_append_comm
      · have hf : (tagged.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) =
            ((P_front.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [ob, e3] ++
            ([p_last].filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2])) ++ ZB := by
          cases hb : p_last.1 <;>
            simp [tagged, hb, List.filter_append, ptT, ptF,
              List.flatMap_append, ptM _ _ hZB_ev, List.append_assoc]
        rw [hf]
        apply Perm.append_right ZB
        have hp1 : ((P_front.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [ob, e3] ++
            ([p_last].filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2])).Perm
            (((P_front ++ [p_last]).filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [ob, e3]) := by
          simp only [List.filter_append, List.flatMap_append, List.append_assoc]
          apply Perm.append_left; exact List.perm_append_comm
        refine hp1.trans ?_
        rw [hP_filter_B]
        exact List.perm_append_comm.trans
          (Perm.cons ob (List.perm_append_comm : ([e3] ++ EB').Perm (EB' ++ [e3])))
  ·
    have hEA_od : EA.length % 2 = 1 := by omega
    have hzA_od : zA % 2 = 1 := by simp at hA_odd; omega
    rcases lsL hEA (by omega) with ⟨EA', e3, rfl, hEA'len, he3, hEA'⟩
    have hEA'_ev : EA'.length % 2 = 0 := by simp at hEA_od ⊢; omega
    let P := pT true EB ++ pT false EA'
    have hPlen : P.length = (EB.length + EA'.length) / 2 := by
      simp [P, ptL true EB hEB_ev, ptL false EA' hEA'_ev]; omega
    have hPmem : ∀ t ∈ P, (2 ≤ t.2.1 ∧ t.2.1 % 2 = 0) ∧ (2 ≤ t.2.2 ∧ t.2.2 % 2 = 0) := by
      intro t ht; simp [P] at ht
      rcases ht with h | h
      · exact ptEv true EB hEB t h
      · exact ptEv false EA' hEA' t h
    rcases splitP P (by simp at hE_ge5; omega) hPmem with
      ⟨P_front, p_last, E4, e0, e1, hPeq, hPf_flat, hE4len, hE4, he0, he1, he4, he5⟩
    let r := E4.length / 4
    have hE4_r : E4.length = 4 * r := by simp [r] at hE4len ⊢; omega
    have hP_filter_A : ((P_front ++ [p_last]).filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) = EA' := by
      rw [← hPeq]
      simp [P, List.filter_append, ptT, ptF, ptM _ _ hEA'_ev]
    have hP_filter_B : ((P_front ++ [p_last]).filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) = EB := by
      rw [← hPeq]
      simp [P, List.filter_append, ptT, ptF, ptM _ _ hEB_ev]
    let ZB' := List.replicate (zB - 1) 0
    let ZA' := List.replicate (zA - 1) 0
    have hZB'_ev : ZB'.length % 2 = 0 := by simp [ZB']; omega
    have hZA'_ev : ZA'.length % 2 = 0 := by simp [ZA']; omega
    let tagged := P_front ++ [(false, oa, e3), p_last, (true, ob, 0)] ++ pT true ZB' ++ pT false ZA'
    have hflat : tagged.flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
        E4 ++ [e0, e1, oa, e3, p_last.2.1, p_last.2.2, ob] ++ List.replicate (zB + zA) 0 := by
      simp only [tagged, List.flatMap_append, hPf_flat, ptM _ _ hZB'_ev,
        ptM _ _ hZA'_ev, List.flatMap_cons, 
        List.append_assoc, List.cons_append, List.nil_append, ZB', ZA']
      rw [rep0_add2 (zB - 1) (zA - 1) (zB + zA) (by omega)]
    have hlen : (E4 ++ [e0, e1, oa, e3, p_last.2.1, p_last.2.2, ob] ++ List.replicate (zB + zA) 0).length =
        2 * tagged.length + 1 := by
      rw [← hflat, List.length_append, tagged_flatMap_length]; simp
    obtain ⟨aa⟩ := altAlloc_B4_S7 hlen hE4_r hE4 he0 he1 hoa he3 he4 he5 hob
    rw [← hflat] at aa
    refine m1TP aa ?_ ?_
    · have hZeq : ZA' ++ [0] = List.replicate zA 0 := by
        simp only [ZA', show [0] = List.replicate 1 0 from rfl, ← List.replicate_add,
          show zA - 1 + 1 = zA by omega]
      have hf : (tagged.filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [0] =
          ((P_front.filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [oa, e3] ++
          ([p_last].filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2])) ++ (ZA' ++ [0]) := by
        cases hb : p_last.1 <;>
          simp [tagged, hb, List.filter_append, ptT, ptF,
            List.flatMap_append, ptM _ _ hZA'_ev, List.append_assoc]
      rw [hf, hZeq]
      apply Perm.append_right
      have hp1 : ((P_front.filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [oa, e3] ++
          ([p_last].filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2])).Perm
          (((P_front ++ [p_last]).filter (fun t => !t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [oa, e3]) := by
        simp only [List.filter_append, List.flatMap_append, List.append_assoc]
        apply Perm.append_left; exact List.perm_append_comm
      refine hp1.trans ?_
      rw [hP_filter_A]
      exact List.perm_append_comm.trans
        (Perm.cons oa (List.perm_append_comm : ([e3] ++ EA').Perm (EA' ++ [e3])))
    · have hZeq : 0 :: ZB' = List.replicate zB 0 := by
        simp only [ZB', show (0 :: List.replicate (zB - 1) 0) = List.replicate 1 0 ++ List.replicate (zB - 1) 0 from rfl,
          ← List.replicate_add, show 1 + (zB - 1) = zB by omega]
      have hf : (tagged.filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) =
          ((P_front ++ [p_last]).filter (fun t => t.1)).flatMap (fun t => [t.2.1, t.2.2]) ++ [ob] ++ (0 :: ZB') := by
        cases hb : p_last.1 <;>
          simp [tagged, hb, List.filter_append, ptT, ptF,
            List.flatMap_append, ptM _ _ hZB'_ev, List.append_assoc]
      rw [hf, hP_filter_B, hZeq]
      exact Perm.append_right _ List.perm_append_comm

def m1Ok (oA eA zA oB eB zB : ℕ) : Prop :=
  (oA + eA + zA) % 2 = 1 ∧ (oB + eB + zB) % 2 = 0 ∧
  ((oB % 2 = 0 ∧ eB % 2 = 0 ∧ zB % 2 = 0 ∧
      eB / 2 ≤ (eA + eB - if (oA + oB) % 2 = 1 ∧ 1 ≤ eA + eB then 1 else 0) / 2 ∧
      zB / 2 ≤ (zA + zB - if (oA + oB + (eA + eB)) % 2 = 1 ∧ 1 ≤ zA + zB then 1 else 0) / 2) ∨
   (oB % 2 = 1 ∧ eB % 2 = 1 ∧ zB % 2 = 0 ∧ (oA + oB) % 2 = 1 ∧
      zB / 2 ≤ (zA + zB - if (oA + oB + (eA + eB)) % 2 = 1 ∧ 1 ≤ zA + zB then 1 else 0) / 2) ∨
   (oB % 2 = 0 ∧ eB % 2 = 1 ∧ zB % 2 = 1 ∧ (oA + oB + (eA + eB)) % 2 = 1) ∨
   (oB % 2 = 1 ∧ eB % 2 = 0 ∧ zB % 2 = 1 ∧ eA = 0 ∧ eB = 0 ∧ (oA + oB) % 2 = 1) ∨
   (eA % 2 = 0 ∧ eB % 2 = 0 ∧ (eA + eB) % 4 = 0 ∧ 1 ≤ oA + oB ∧
      ((oB % 2 = 0 ∧ zB % 2 = 0 ∧
          zB / 2 ≤ (zA + zB - if (oA + oB) % 2 = 1 ∧ 1 ≤ zA + zB then 1 else 0) / 2) ∨
       (oB % 2 = 1 ∧ zB % 2 = 1 ∧ (oA + oB) % 2 = 1 ∧ 1 ≤ zA + zB))) ∨
   (oA % 2 = 1 ∧ eA = 0 ∧ zA % 2 = 0 ∧ oB = 0 ∧ eB % 4 = 2 ∧ zB = 2) ∨
   (oA % 2 = 1 ∧ eA = 0 ∧ zA % 2 = 0 ∧ oB = 0 ∧ eB % 4 = 3 ∧ zB = 1) ∨
   ((eA + eB) % 4 = 2 ∧ (oA + oB) % 2 = 1 ∧ oB % 2 = 0 ∧ 2 ≤ oB ∧ eB % 2 = 0 ∧ 2 ≤ eB ∧
      zB % 2 = 0 ∧ (zB = 0 ∨ 1 ≤ zA)) ∨
   ((eA + eB) % 4 = 3 ∧ (oA + oB) % 2 = 0 ∧ oB % 2 = 1 ∧
      ((eB % 2 = 1 ∧ zB % 2 = 0 ∧ (zB = 0 ∨ 2 ≤ zA)) ∨
       (eB % 2 = 0 ∧ zB % 2 = 1 ∧ 1 ≤ zA))) ∨
   ((eA + eB) % 4 = 1 ∧ (oA + oB) % 2 = 0 ∧ 4 ≤ oA + oB ∧ oB % 2 = 1 ∧
      ((eB % 2 = 1 ∧ zB % 2 = 0 ∧ (zB = 0 ∨ 2 ≤ zA)) ∨
       (eB % 2 = 0 ∧ zB % 2 = 1 ∧ 1 ≤ zA))) ∨
   ((eA + eB) % 4 = 1 ∧ 5 ≤ eA + eB ∧ oA = 1 ∧ oB = 1 ∧
      ((eB % 2 = 1 ∧ zB % 2 = 0 ∧ (zB = 0 ∨ 2 ≤ zA)) ∨
       (eB % 2 = 0 ∧ zB % 2 = 1 ∧ 1 ≤ zA))))

lemma core_m1 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (h : m1Ok OA.length EA.length zA OB.length EB.length zB) :
    ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0),
      d.r₀ = 0 ∧ d.r₁ = d.M := by
  rcases h with ⟨hAo, _, hcases⟩
  rcases hcases with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, _, _, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact m1_T1T2_000 hOA hEA hOB hEB hAo h1 h2 h3 h4 h5
  · exact m1_T1T2_110 hOA hEA hOB hEB hAo h1 h2 h3 h4 h5
  · exact m1_T1T2_011 hOA hEA hOB hEB hAo h1 h2 h3 h4
  · exact m1_T1T2_101 hOA hOB hAo h4 h5 h1 (by omega) h6
  · exact m1_B4_allE hOA hEA hOB hEB hAo h1 h2 h3 h4 h5
  · exact m1_B4zz hOA hEB h1 h2 h3 h4 h5 h6
  · exact m1_B4z hOA hEB h1 h2 h3 h4 h5 h6
  · exact m1_S4oo hOA hEA hOB hEB hAo h1 h2 h3 h4 h5 h6 h7 h8
  · exact m1_S4eo hOA hEA hOB hEB hAo h1 h2 h3 h4
  · exact m1_S5 hOA hEA hOB hEB hAo h1 h2 h3 h4 h5
  · exact m1_S7 hOA hEA hOB hEB hAo h1 h2 h3 h4 h5

lemma peelB_m1 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (do_ de_ zB' : ℕ) (hsum : do_ + de_ ≤ 1)
    (hdo : do_ ≤ OB.length) (hde : de_ ≤ EB.length) (hz : zB' ≤ zB)
    (h : m1Ok OA.length EA.length zA (OB.length - do_) (EB.length - de_) zB' ∨
      m1Ok (OB.length - do_) (EB.length - de_) zB' OA.length EA.length zA) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  have solve_either : ∀ {OB' EB' : List ℕ},
      (∀ x ∈ OB', x % 2 = 1) → (∀ x ∈ EB', 2 ≤ x ∧ x % 2 = 0) →
      (m1Ok OA.length EA.length zA OB'.length EB'.length zB' ∨
        m1Ok OB'.length EB'.length zB' OA.length EA.length zA) →
      ∃ d : D5 (OA ++ EA ++ List.replicate zA 0) (OB' ++ EB' ++ List.replicate zB' 0),
        d.r₀ = 0 ∧ d.r₁ = d.M := by
    intro OB' EB' hOB' hEB' h'
    rcases h' with h1 | h2
    · exact core_m1 hOA hEA hOB' hEB' h1
    · exact d5_r0_r1_swap (core_m1 hOB' hEB' hOA hEA h2)
  have hZperm : ∀ (X : List ℕ),
      (List.replicate (zB - zB') 0 ++ (X ++ List.replicate zB' 0)).Perm (X ++ List.replicate zB 0) := by
    intro X
    refine List.perm_append_comm.trans ?_
    simp only [List.append_assoc]
    apply Perm.append_left
    exact Perm.of_eq (by rw [← List.replicate_add, Nat.add_sub_cancel' hz])
  by_cases hdo1 : do_ = 1
  · have hde0 : de_ = 0 := by omega
    subst hdo1 hde0
    rcases lsF hOB hdo with ⟨ob, OB', rfl, hOB'len, _, hOB'⟩
    have h' : m1Ok OA.length EA.length zA OB'.length EB.length zB' ∨
        m1Ok OB'.length EB.length zB' OA.length EA.length zA := by
      have hlen1 : (ob :: OB').length - 1 = OB'.length := by simp
      rwa [hlen1] at h
    obtain ⟨d⟩ := d5_add_B_branch (solve_either hOB' hEB h') (zB - zB') ob
    have hp : (ob :: List.replicate (zB - zB') 0 ++ (OB' ++ EB ++ List.replicate zB' 0)).Perm
        ((ob :: OB') ++ EB ++ List.replicate zB 0) := by
      simp only [List.cons_append]
      exact Perm.cons ob (by simpa [List.append_assoc] using hZperm (OB' ++ EB))
    exact ⟨d.perm (Perm.refl _) hp⟩
  · have hdo0 : do_ = 0 := by omega
    subst hdo0
    by_cases hde1 : de_ = 1
    · subst hde1
      rcases lsF hEB hde with ⟨eb, EB', rfl, hEB'len, _, hEB'⟩
      have h' : m1Ok OA.length EA.length zA OB.length EB'.length zB' ∨
          m1Ok OB.length EB'.length zB' OA.length EA.length zA := by
        have hlen1 : (eb :: EB').length - 1 = EB'.length := by simp
        rwa [hlen1] at h
      obtain ⟨d⟩ := d5_add_B_branch (solve_either hOB hEB' h') (zB - zB') eb
      have hp : (eb :: List.replicate (zB - zB') 0 ++ (OB ++ EB' ++ List.replicate zB' 0)).Perm
          (OB ++ (eb :: EB') ++ List.replicate zB 0) := by
        simp only [List.cons_append]
        refine (Perm.cons eb (hZperm (OB ++ EB'))).trans ?_
        simp only [List.append_assoc]
        exact List.perm_middle.symm
      exact ⟨d.perm (Perm.refl _) hp⟩
    · have hde0 : de_ = 0 := by omega
      subst hde0
      have h' : m1Ok OA.length EA.length zA OB.length EB.length zB' ∨
          m1Ok OB.length EB.length zB' OA.length EA.length zA := by simpa using h
      obtain ⟨d⟩ := d5_add_B_zeros (solve_either hOB hEB h') (zB - zB')
      exact ⟨d.perm (Perm.refl _) (hZperm (OB ++ EB))⟩

lemma peelA_m1 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (do_ de_ zA' : ℕ) (hsum : do_ + de_ ≤ 1)
    (hdo : do_ ≤ OA.length) (hde : de_ ≤ EA.length) (hz : zA' ≤ zA)
    (h : m1Ok (OA.length - do_) (EA.length - de_) zA' OB.length EB.length zB ∨
      m1Ok OB.length EB.length zB (OA.length - do_) (EA.length - de_) zA') :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  obtain ⟨d⟩ := peelB_m1 hOB hEB hOA hEA do_ de_ zA' hsum hdo hde hz h.symm
  exact ⟨d.swap⟩

lemma engine_b_zeroA {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hOA0 : OA.length = 0) (hEA0 : EA.length = 0) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  have hOAn : OA = [] := List.eq_nil_of_length_eq_zero hOA0
  have hEAn : EA = [] := List.eq_nil_of_length_eq_zero hEA0
  subst hOAn hEAn
  simp only [List.nil_append]
  by_cases hd4 : 1 ≤ zB ∨ (OB.length + EB.length) % 2 = 1 ∨
      (OB.length = 0 ∧ EB.length = 0) ∨ (OB.length = 0 ∧ EB.length = 6)
  · obtain ⟨d4⟩ := d4_of_parity hOB hEB hd4
    exact ⟨d4.attachCat0 zA⟩
  · have hzB0 : zB = 0 := by omega
    have hpar : (OB.length + EB.length) % 2 = 0 := by omega
    subst hzB0
    simp only [List.replicate_zero, List.append_nil]
    by_cases hzA0 : zA = 0
    · subst hzA0
      obtain ⟨d4⟩ := d4_of_parity hOB hEB (z := 1) (Or.inl (by omega))
      have hp : (OB ++ EB ++ List.replicate 1 0).Perm (0 :: (OB ++ EB)) := by
        rw [show List.replicate 1 0 = [0] from rfl]
        exact List.perm_append_comm
      exact (d4.perm hp).toD5LeavesA
    · by_cases hzA_od : zA % 2 = 1
      · have hO' : ∀ x ∈ zA :: OB, x % 2 = 1 := fun x hx => by
          simp at hx; rcases hx with rfl | h; exact hzA_od; exact hOB x h
        obtain ⟨d4⟩ := d4_of_parity hO' hEB (z := 0) (Or.inr (Or.inl (by simp; omega)))
        exact (d4.perm (by simp)).toD5LeavesA
      · have hE' : ∀ x ∈ zA :: EB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
          simp at hx; rcases hx with rfl | h; exact ⟨by omega, by omega⟩; exact hEB x h
        obtain ⟨d4⟩ := d4_of_parity hOB hE' (z := 0) (Or.inr (Or.inl (by simp; omega)))
        have hp : (OB ++ (zA :: EB) ++ List.replicate 0 0).Perm (zA :: (OB ++ EB)) := by
          simp only [List.replicate_zero, List.append_nil]
          exact List.perm_middle
        exact (d4.perm hp).toD5LeavesA

lemma engine_b_le1A_d4B {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hle1 : OA.length + EA.length ≤ 1)
    (hd4 : 1 ≤ zB ∨ (OB.length + EB.length) % 2 = 1 ∨
      (OB.length = 0 ∧ EB.length = 0) ∨ (OB.length = 0 ∧ EB.length = 6)) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  by_cases h0 : OA.length + EA.length = 0
  · exact engine_b_zeroA hOB hEB (by omega) (by omega)
  · obtain ⟨d4⟩ := d4_of_parity hOB hEB hd4
    by_cases hO1 : OA.length = 1
    · have hEn : EA = [] := List.eq_nil_of_length_eq_zero (by omega)
      rcases List.length_eq_one_iff.mp hO1 with ⟨a, rfl⟩
      subst hEn
      simpa using (⟨d4.attachCat1 zA a⟩ : Nonempty (D5 (a :: List.replicate zA 0) _))
    · have hOn : OA = [] := List.eq_nil_of_length_eq_zero (by omega)
      rcases List.length_eq_one_iff.mp (show EA.length = 1 by omega) with ⟨a, rfl⟩
      subst hOn
      simpa using (⟨d4.attachCat1 zA a⟩ : Nonempty (D5 (a :: List.replicate zA 0) _))

lemma engine_b_f1_f2 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hzA : zA = 0) (hzB : zB = 0)
    (h : (EA.length = 0 ∧ OB.length = 0 ∧ OA.length % 2 = 1 ∧ EB.length % 4 = 2 ∧ 2 ≤ EB.length) ∨
      (OA.length = 1 ∧ EA.length = 0 ∧ OB.length = 1 ∧ EB.length = 1)) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  subst hzA hzB
  rcases h with ⟨hEA0, hOB0, hOA_od, hEB_mod, hEB_ge2⟩ | ⟨hOA1, hEA0, hOB1, hEB1⟩
  · have hEAn : EA = [] := List.eq_nil_of_length_eq_zero hEA0
    have hOBn : OB = [] := List.eq_nil_of_length_eq_zero hOB0
    subst hEAn hOBn
    simp only [List.append_nil, List.nil_append, List.replicate_zero]
    by_cases h2 : EB.length = 2
    · rcases List.length_eq_two.mp h2 with ⟨e1, e2, rfl⟩
      exact diam5_oddA_2evenB hOA_od hOA (hEB e1 (by simp)) (hEB e2 (by simp))
    · by_cases h6 : EB.length = 6 ∧ OA.length = 1
      · obtain ⟨d⟩ := engine_b_le1A_d4B (OA := OA) (EA := []) (OB := []) (EB := EB) (zA := 0) (zB := 0)
          (by simp) hEB (by simp [h6.2]) (Or.inr (Or.inr (Or.inr ⟨rfl, h6.1⟩)))
        simpa using (⟨d⟩ : Nonempty (D5 (OA ++ [] ++ List.replicate 0 0) ([] ++ EB ++ List.replicate 0 0)))
      · exact diam5_balanced_r1_0 (k := OA.length / 2) (r := (EB.length - 2) / 4)
          (by omega) (by omega) (by omega) hOA hEB
  · have hEAn : EA = [] := List.eq_nil_of_length_eq_zero hEA0
    rcases List.length_eq_one_iff.mp hOA1 with ⟨a, rfl⟩
    rcases List.length_eq_one_iff.mp hOB1 with ⟨b, rfl⟩
    rcases List.length_eq_one_iff.mp hEB1 with ⟨c, rfl⟩
    subst hEAn
    simp only [List.append_nil, List.replicate_zero]
    obtain ⟨d⟩ := diam5_o1_o1e1 a b c (hOA a (by simp)) (hOB b (by simp))
    exact ⟨d.perm (Perm.refl _) (Perm.swap b c [])⟩

lemma m1Z0 {oA eA zA oB eB : ℕ}
    (hAo : (oA + eA + zA) % 2 = 1) (hBe : (oB + eB) % 2 = 0) :
    m1Ok oA eA zA oB eB 0 ∨
    (eA = 0 ∧ zA % 2 = 0 ∧ oB = 0 ∧ oA % 2 = 1 ∧ eB % 4 = 2 ∧ 2 ≤ eB) ∨
    (oA = 1 ∧ eA = 0 ∧ zA % 2 = 0 ∧ oB = 1 ∧ eB = 1) ∨
    (oA % 2 = 1 ∧ eA % 2 = 1 ∧ zA % 2 = 1 ∧ oB % 2 = 1 ∧ eB % 2 = 1) := by
  by_cases heB : eB % 2 = 0
  · by_cases hok : (oA + oB) % 2 = 0 ∨ eA + eB = 0 ∨ 1 ≤ eA
    · left; refine ⟨hAo, by omega, Or.inl ?_⟩
      refine ⟨by omega, heB, by omega, ?_, Nat.zero_le _⟩
      split_ifs <;> omega
    · have heA0 : eA = 0 := by omega
      have hOod : (oA + oB) % 2 = 1 := by omega
      have heB2 : 2 ≤ eB := by omega
      by_cases heB4 : eB % 4 = 0
      · left; refine ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
        exact ⟨by omega, heB, by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
      · by_cases hoB2 : 2 ≤ oB
        · left; refine ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))⟩
          exact ⟨by omega, hOod, by omega, hoB2, heB, heB2, by omega, Or.inl rfl⟩
        · right; left; omega
  ·
    by_cases hOod : (oA + oB) % 2 = 1
    · left; refine ⟨hAo, by omega, Or.inr (Or.inl ?_)⟩
      exact ⟨by omega, by omega, by omega, hOod, by omega⟩
    ·
      by_cases hzA : zA % 2 = 1
      · right; right; right; omega
      ·
        by_cases hE3 : (eA + eB) % 4 = 3
        · left; refine ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))⟩
          exact ⟨hE3, by omega, by omega, Or.inl ⟨by omega, by omega, Or.inl rfl⟩⟩
        · by_cases hO4 : 4 ≤ oA + oB
          · left; refine ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))⟩
            exact ⟨by omega, by omega, hO4, by omega, Or.inl ⟨by omega, by omega, Or.inl rfl⟩⟩
          · by_cases hE5 : 5 ≤ eA + eB
            · left; refine ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))⟩
              exact ⟨by omega, hE5, by omega, by omega, Or.inl ⟨by omega, by omega, Or.inl rfl⟩⟩
            · right; right; left; omega

lemma diam5_z0_z0 {OA EA OB EB : List ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0) :
    Nonempty (D5 (OA ++ EA ++ List.replicate 0 0) (OB ++ EB ++ List.replicate 0 0)) := by
  by_cases hA0 : OA.length + EA.length = 0
  · exact engine_b_zeroA hOB hEB (by omega) (by omega)
  by_cases hB0 : OB.length + EB.length = 0
  · obtain ⟨d⟩ := engine_b_zeroA (OA := OB) (EA := EB) (zA := 0) hOA hEA (by omega) (by omega); exact ⟨d.swap⟩
  by_cases hAp : (OA.length + EA.length) % 2 = 1
  · by_cases hBp : (OB.length + EB.length) % 2 = 0
    · rcases m1Z0 (zA := 0) (by omega) hBp with hm1 | hf1 | hf2 | hf3
      · rcases core_m1 hOA hEA hOB hEB hm1 with ⟨d, _, _⟩; exact ⟨d⟩
      · exact engine_b_f1_f2 hOA hOB hEB rfl rfl (Or.inl ⟨hf1.1, hf1.2.2.1, hf1.2.2.2.1, hf1.2.2.2.2.1, hf1.2.2.2.2.2⟩)
      · exact engine_b_f1_f2 hOA hOB hEB rfl rfl (Or.inr ⟨hf2.1, hf2.2.1, hf2.2.2.2.1, hf2.2.2.2.2⟩)
      · omega
    ·
      by_cases heA : 1 ≤ EA.length
      · by_cases hoB : 1 ≤ OB.length
        · rcases m1Z0 (oA := OA.length) (eA := EA.length) (zA := 0)
              (oB := OB.length - 1) (eB := EB.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
          · exact peelB_m1 hOA hEA hOB hEB 1 0 0 (by omega) hoB (by omega) (by omega) (Or.inl hm1)
          · omega
          · omega
          · omega
        · rcases m1Z0 (oA := OA.length) (eA := EA.length) (zA := 0)
              (oB := OB.length) (eB := EB.length - 1) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
          · exact peelB_m1 hOA hEA hOB hEB 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1)
          · omega
          · omega
          · omega
      · by_cases heB : 1 ≤ EB.length
        · by_cases hoA : 1 ≤ OA.length
          · rcases m1Z0 (oA := OB.length) (eA := EB.length) (zA := 0)
                (oB := OA.length - 1) (eB := EA.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
            · exact peelA_m1 hOA hEA hOB hEB 1 0 0 (by omega) hoA (by omega) (by omega) (Or.inr hm1)
            · omega
            · omega
            · omega
          · omega
        · rcases m1Z0 (oA := OA.length) (eA := EA.length) (zA := 0)
              (oB := OB.length - 1) (eB := EB.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
          · exact peelB_m1 hOA hEA hOB hEB 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1)
          · omega
          · omega
          · omega
  · by_cases hBp : (OB.length + EB.length) % 2 = 1
    · rcases m1Z0 (oA := OB.length) (eA := EB.length) (zA := 0)
          (oB := OA.length) (eB := EA.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
      · rcases core_m1 hOB hEB hOA hEA hm1 with ⟨d, _, _⟩; exact ⟨d.swap⟩
      · obtain ⟨d⟩ := engine_b_f1_f2 hOB hOA hEA rfl rfl (Or.inl ⟨hf1.1, hf1.2.2.1, hf1.2.2.2.1, hf1.2.2.2.2.1, hf1.2.2.2.2.2⟩)
        exact ⟨d.swap⟩
      · obtain ⟨d⟩ := engine_b_f1_f2 hOB hOA hEA rfl rfl (Or.inr ⟨hf2.1, hf2.2.1, hf2.2.2.2.1, hf2.2.2.2.2⟩)
        exact ⟨d.swap⟩
      · omega
    ·
      by_cases hBsafe : 2 ≤ OB.length ∨ (OB.length = 1 ∧ 3 ≤ EB.length)
      · by_cases hoA : 1 ≤ OA.length
        · rcases m1Z0 (oA := OA.length - 1) (eA := EA.length) (zA := 0)
              (oB := OB.length) (eB := EB.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
          · exact peelA_m1 hOA hEA hOB hEB 1 0 0 (by omega) hoA (by omega) (by omega) (Or.inl hm1)
          · omega
          · omega
          · omega
        · rcases m1Z0 (oA := OA.length) (eA := EA.length - 1) (zA := 0)
              (oB := OB.length) (eB := EB.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
          · exact peelA_m1 hOA hEA hOB hEB 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1)
          · omega
          · omega
          · omega
      · by_cases hoA1 : 1 ≤ OA.length
        ·
          by_cases heA1 : 1 ≤ EA.length
          ·
            rcases m1Z0 (oA := OA.length - 1) (eA := EA.length) (zA := 0)
                (oB := OB.length) (eB := EB.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
            · exact peelA_m1 hOA hEA hOB hEB 1 0 0 (by omega) hoA1 (by omega) (by omega) (Or.inl hm1)
            · omega
            · omega
            · omega
          ·
            by_cases hoB : 1 ≤ OB.length
            · rcases m1Z0 (oA := OB.length - 1) (eA := EB.length) (zA := 0)
                  (oB := OA.length) (eB := EA.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
              · exact peelB_m1 hOA hEA hOB hEB 1 0 0 (by omega) hoB (by omega) (by omega) (Or.inr hm1)
              · omega
              · omega
              · omega
            · rcases m1Z0 (oA := OB.length) (eA := EB.length - 1) (zA := 0)
                  (oB := OA.length) (eB := EA.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
              · exact peelB_m1 hOA hEA hOB hEB 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr hm1)
              · omega
              · omega
              · omega
        ·
          rcases m1Z0 (oA := OA.length) (eA := EA.length - 1) (zA := 0)
              (oB := OB.length) (eB := EB.length) (by omega) (by omega) with hm1 | hf1 | hf2 | hf3
          · exact peelA_m1 hOA hEA hOB hEB 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1)
          · omega
          · omega
          · omega

lemma diam5_oddA_zBge1 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hAo : (OA.length + EA.length + zA) % 2 = 1)
    (hAge2 : 2 ≤ OA.length + EA.length) (hBge1 : 1 ≤ OB.length + EB.length) (hzB : 1 ≤ zB) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  by_cases hBe : (OB.length + EB.length) % 2 = 0
  · rcases m1Z0 hAo hBe with hm1 | hf1 | hf2 | hf3
    · exact peelB_m1 hOA hEA hOB hEB 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1)
    ·
      by_cases hzB2 : 2 ≤ zB
      · have hcm : m1Ok OA.length EA.length zA OB.length EB.length 2 := by
          refine ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
          omega
        exact peelB_m1 hOA hEA hOB hEB 0 0 2 (by omega) (by omega) (by omega) hzB2 (Or.inl hcm)
      · have hzB1 : zB = 1 := by omega
        have hcm : m1Ok OB.length EB.length zB (OA.length - 1) EA.length 0 := by
          refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega, ?_, Nat.zero_le _⟩⟩
          split_ifs <;> omega
        exact peelA_m1 hOA hEA hOB hEB 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
    · omega
    ·
      by_cases hE3 : (EA.length + (EB.length - 1)) % 4 = 3
      · have hcm : m1Ok OA.length EA.length zA OB.length (EB.length - 1) 1 :=
          ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hE3, by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩))))))))⟩
        exact peelB_m1 hOA hEA hOB hEB 0 1 1 (by omega) (by omega) (by omega) hzB (Or.inl hcm)
      · by_cases hO4 : 4 ≤ OA.length + OB.length
        · have hcm : m1Ok OA.length EA.length zA OB.length (EB.length - 1) 1 :=
            ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by omega, by omega, hO4, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩)))))))))⟩
          exact peelB_m1 hOA hEA hOB hEB 0 1 1 (by omega) (by omega) (by omega) hzB (Or.inl hcm)
        · by_cases hE5 : 5 ≤ EA.length + (EB.length - 1)
          · have hcm : m1Ok OA.length EA.length zA OB.length (EB.length - 1) 1 :=
              ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨by omega, hE5, by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩)))))))))⟩
            exact peelB_m1 hOA hEA hOB hEB 0 1 1 (by omega) (by omega) (by omega) hzB (Or.inl hcm)
          ·
            have hcm : m1Ok OA.length EA.length zA (OB.length - 1) EB.length 1 :=
              ⟨hAo, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))⟩
            exact peelB_m1 hOA hEA hOB hEB 1 0 1 (by omega) (by omega) (by omega) hzB (Or.inl hcm)
  ·
    by_cases hoB_od : OB.length % 2 = 1
    · rcases m1Z0 (oA := OA.length) (eA := EA.length) (zA := zA)
          (oB := OB.length - 1) (eB := EB.length) hAo (by omega) with hm1 | hf1 | hf2 | hf3
      · exact peelB_m1 hOA hEA hOB hEB 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1)
      ·
        rcases m1Z0 (oA := OA.length) (eA := EA.length) (zA := zA)
            (oB := OB.length) (eB := EB.length - 1) hAo (by omega) with hm1' | hf1' | hf2' | hf3'
        · exact peelB_m1 hOA hEA hOB hEB 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1')
        · omega
        · omega
        · omega
      · omega
      · omega
    · rcases m1Z0 (oA := OA.length) (eA := EA.length) (zA := zA)
          (oB := OB.length) (eB := EB.length - 1) hAo (by omega) with hm1 | hf1 | hf2 | hf3
      · exact peelB_m1 hOA hEA hOB hEB 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1)
      ·
        have hcm : m1Ok OA.length EA.length zA OB.length EB.length 1 :=
          ⟨hAo, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by omega, by omega, by omega, by omega, by omega, rfl⟩))))))⟩
        exact peelB_m1 hOA hEA hOB hEB 0 0 1 (by omega) (by omega) (by omega) hzB (Or.inl hcm)
      · omega
      · omega

lemma diam5_ee_zA0_zBge1 {OA EA OB EB : List ℕ} {zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hAe : (OA.length + EA.length) % 2 = 0)
    (hAge2 : 2 ≤ OA.length + EA.length) (hBge1 : 1 ≤ OB.length + EB.length) (hzB : 1 ≤ zB) :
    Nonempty (D5 (OA ++ EA ++ List.replicate 0 0) (OB ++ EB ++ List.replicate zB 0)) := by
  by_cases hBo : (OB.length + EB.length) % 2 = 1
  · rcases m1Z0 (oA := OB.length) (eA := EB.length) (zA := 0)
        (oB := OA.length) (eB := EA.length) (by omega) hAe with hm1 | hf1 | hf2 | hf3
    · exact peelB_m1 hOA hEA hOB hEB 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr hm1)
    ·
      have hcm : m1Ok (OB.length - 1) EB.length 1 OA.length EA.length 0 := by
        refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega, ?_, Nat.zero_le _⟩⟩
        split_ifs <;> omega
      exact peelB_m1 hOA hEA hOB hEB 1 0 1 (by omega) (by omega) (by omega) hzB (Or.inr hcm)
    ·
      have hcm : m1Ok (OB.length - 1) EB.length 1 OA.length EA.length 0 :=
        ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩)⟩
      exact peelB_m1 hOA hEA hOB hEB 1 0 1 (by omega) (by omega) (by omega) hzB (Or.inr hcm)
    · omega
  · rcases m1Z0 (oA := OB.length) (eA := EB.length) (zA := 1)
        (oB := OA.length) (eB := EA.length) (by omega) hAe with hm1 | hf1 | hf2 | hf3
    · exact peelB_m1 hOA hEA hOB hEB 0 0 1 (by omega) (by omega) (by omega) hzB (Or.inr hm1)
    · omega
    · omega
    ·
      rcases m1Z0 (oA := OB.length - 1) (eA := EB.length) (zA := 0)
          (oB := OA.length) (eB := EA.length) (by omega) hAe with hm1' | hf1' | hf2' | hf3'
      · exact peelB_m1 hOA hEA hOB hEB 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr hm1')
      · omega
      · omega
      · omega

lemma diam5_ee_zge1_ordered {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hAe : (OA.length + EA.length + zA) % 2 = 0) (hBe : (OB.length + EB.length + zB) % 2 = 0)
    (hAge2 : 2 ≤ OA.length + EA.length) (hBge2 : 2 ≤ OB.length + EB.length)
    (hzA : 1 ≤ zA) (hzB : 1 ≤ zB)
    (hord : (OA.length % 2 = 0 ∧ EA.length % 2 = 0 ∧ zA % 2 = 0) ∨
      (OA.length % 2 = 1 ∧ EA.length % 2 = 1 ∧ zA % 2 = 0 ∧ ¬(OB.length % 2 = 0 ∧ EB.length % 2 = 0 ∧ zB % 2 = 0)) ∨
      (OA.length % 2 = 0 ∧ EA.length % 2 = 1 ∧ zA % 2 = 1 ∧ zB % 2 = 1) ∨
      (OA.length % 2 = 1 ∧ EA.length % 2 = 0 ∧ zA % 2 = 1 ∧ OB.length % 2 = 1 ∧ EB.length % 2 = 0 ∧ zB % 2 = 1)) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  rcases hord with ⟨hoA, heA, hzA0⟩ | ⟨hoA, heA, hzA0, hnot0⟩ | ⟨hoA, heA, hzA1, hzB1⟩ | ⟨hoA, heA, hzA1, hoB, heB, hzB1⟩
  ·
    by_cases hzB0 : zB % 2 = 0
    ·
      have hcm : m1Ok OB.length EB.length (zB - 1) OA.length EA.length zA := by
        refine ⟨by omega, by omega, Or.inl ⟨hoA, heA, hzA0, ?_, ?_⟩⟩
        · split_ifs <;> omega
        · split_ifs <;> omega
      exact peelB_m1 hOA hEA hOB hEB 0 0 (zB - 1) (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
    · by_cases heB1 : EB.length % 2 = 1
      ·
        have hcm : m1Ok OB.length (EB.length - 1) zB OA.length EA.length zA := by
          refine ⟨by omega, by omega, Or.inl ⟨hoA, heA, hzA0, ?_, ?_⟩⟩
          · split_ifs <;> omega
          · split_ifs <;> omega
        exact peelB_m1 hOA hEA hOB hEB 0 1 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
      ·
        have hcm : m1Ok (OB.length - 1) EB.length zB OA.length EA.length zA := by
          refine ⟨by omega, by omega, Or.inl ⟨hoA, heA, hzA0, ?_, ?_⟩⟩
          · split_ifs <;> omega
          · split_ifs <;> omega
        exact peelB_m1 hOA hEA hOB hEB 1 0 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
  ·
    by_cases hoB1 : OB.length % 2 = 1
    ·
      have hcm : m1Ok (OB.length - 1) EB.length zB OA.length EA.length zA := by
        refine ⟨by omega, by omega, Or.inr (Or.inl ⟨hoA, heA, hzA0, by omega, ?_⟩)⟩
        split_ifs <;> omega
      exact peelB_m1 hOA hEA hOB hEB 1 0 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
    ·
      have hcm : m1Ok OB.length (EB.length - 1) zB OA.length EA.length zA := by
        refine ⟨by omega, by omega, Or.inr (Or.inl ⟨hoA, heA, hzA0, by omega, ?_⟩)⟩
        split_ifs <;> omega
      exact peelB_m1 hOA hEA hOB hEB 0 1 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
  ·
    by_cases heB1 : EB.length % 2 = 1
    ·
      have hcm : m1Ok OB.length (EB.length - 1) zB OA.length EA.length zA :=
        ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨hoA, heA, hzA1, by omega⟩))⟩
      exact peelB_m1 hOA hEA hOB hEB 0 1 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
    ·
      have hcm : m1Ok (OB.length - 1) EB.length zB OA.length EA.length zA :=
        ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨hoA, heA, hzA1, by omega⟩))⟩
      exact peelB_m1 hOA hEA hOB hEB 1 0 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
  ·
    by_cases heB2 : 2 ≤ EB.length
    ·
      by_cases hE3 : (EB.length - 1 + EA.length) % 4 = 3
      · have hcm : m1Ok OB.length (EB.length - 1) zB OA.length EA.length zA :=
          ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hE3, by omega, hoA, Or.inr ⟨heA, hzA1, hzB⟩⟩))))))))⟩
        exact peelB_m1 hOA hEA hOB hEB 0 1 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
      · by_cases hO4 : 4 ≤ OB.length + OA.length
        · have hcm : m1Ok OB.length (EB.length - 1) zB OA.length EA.length zA :=
            ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by omega, by omega, hO4, hoA, Or.inr ⟨heA, hzA1, hzB⟩⟩)))))))))⟩
          exact peelB_m1 hOA hEA hOB hEB 0 1 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
        ·
          have hcm : m1Ok OB.length (EB.length - 1) zB OA.length EA.length zA :=
            ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by omega, by omega, by omega, by omega, Or.inr ⟨heA, hzA1, hzB⟩⟩)))))))))⟩
          exact peelB_m1 hOA hEA hOB hEB 0 1 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)
    · by_cases heA2 : 2 ≤ EA.length
      ·
        by_cases hE3 : (EA.length - 1 + EB.length) % 4 = 3
        · have hcm : m1Ok OA.length (EA.length - 1) zA OB.length EB.length zB :=
            ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hE3, by omega, hoB, Or.inr ⟨heB, hzB1, hzA⟩⟩))))))))⟩
          exact peelA_m1 hOA hEA hOB hEB 0 1 zA (by omega) (by omega) (by omega) (by omega) (Or.inl hcm)
        · by_cases hO4 : 4 ≤ OA.length + OB.length
          · have hcm : m1Ok OA.length (EA.length - 1) zA OB.length EB.length zB :=
              ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨by omega, by omega, hO4, hoB, Or.inr ⟨heB, hzB1, hzA⟩⟩)))))))))⟩
            exact peelA_m1 hOA hEA hOB hEB 0 1 zA (by omega) (by omega) (by omega) (by omega) (Or.inl hcm)
          · omega
      ·
        have hcm : m1Ok (OB.length - 1) EB.length zB OA.length EA.length zA :=
          ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hoA, heA, hzA1, by omega, by omega, by omega⟩)))⟩
        exact peelB_m1 hOA hEA hOB hEB 1 0 zB (by omega) (by omega) (by omega) (by omega) (Or.inr hcm)

lemma diam5_oddA_evenB_zB0 {OA EA OB EB : List ℕ} {zA : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hAo : (OA.length + EA.length + zA) % 2 = 1) (hBe : (OB.length + EB.length) % 2 = 0)
    (hzA1 : 1 ≤ zA) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate 0 0)) := by
  rcases m1Z0 hAo hBe with hm1 | hf1 | hf2 | hf3
  · rcases core_m1 hOA hEA hOB hEB hm1 with ⟨d, _, _⟩; exact ⟨d⟩
  · have hcm : m1Ok (OA.length - 1) EA.length 1 OB.length EB.length 0 := by
      refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega, ?_, Nat.zero_le _⟩⟩
      split_ifs <;> omega
    exact peelA_m1 hOA hEA hOB hEB 1 0 1 (by omega) (by omega) (by omega) hzA1 (Or.inl hcm)
  · have hcm : m1Ok (OA.length - 1) EA.length 1 OB.length EB.length 0 :=
      ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Nat.zero_le _⟩)⟩
    exact peelA_m1 hOA hEA hOB hEB 1 0 1 (by omega) (by omega) (by omega) hzA1 (Or.inl hcm)
  · by_cases h1111 : OA.length = 1 ∧ EA.length = 1 ∧ OB.length = 1 ∧ EB.length = 1
    · have hcm : m1Ok (OA.length - 1) EA.length 0 OB.length EB.length 0 :=
        ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Nat.zero_le _⟩)⟩
      exact peelA_m1 hOA hEA hOB hEB 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hcm)
    · rcases m1Z0 (oA := OA.length) (eA := EA.length - 1) (zA := 0)
          (oB := OB.length) (eB := EB.length) (by omega) hBe with hm1' | hf1' | hf2' | hf3'
      · exact peelA_m1 hOA hEA hOB hEB 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hm1')
      · omega
      · omega
      · omega

lemma diam5_ee_zge1_oddZ {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hAe : (OA.length + EA.length + zA) % 2 = 0) (hBe : (OB.length + EB.length + zB) % 2 = 0)
    (hAge2 : 2 ≤ OA.length + EA.length) (hBge2 : 2 ≤ OB.length + EB.length)
    (hzA : 1 ≤ zA) (hzB : 1 ≤ zB)
    (hzA1 : zA % 2 = 1) (hzB1 : zB % 2 = 1) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  by_cases hA011 : OA.length % 2 = 0 ∧ EA.length % 2 = 1
  · exact diam5_ee_zge1_ordered hOA hEA hOB hEB hAe hBe hAge2 hBge2 hzA hzB
      (Or.inr (Or.inr (Or.inl ⟨hA011.1, hA011.2, hzA1, hzB1⟩)))
  by_cases hB011 : OB.length % 2 = 0 ∧ EB.length % 2 = 1
  · obtain ⟨d⟩ := diam5_ee_zge1_ordered hOB hEB hOA hEA hBe hAe hBge2 hAge2 hzB hzA
      (Or.inr (Or.inr (Or.inl ⟨hB011.1, hB011.2, hzB1, hzA1⟩)))
    exact ⟨d.swap⟩
  exact diam5_ee_zge1_ordered hOA hEA hOB hEB hAe hBe hAge2 hBge2 hzA hzB
    (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hzA1, by omega, by omega, hzB1⟩)))

lemma diam5_ee_zge1 {OA EA OB EB : List ℕ} {zA zB : ℕ}
    (hOA : ∀ x ∈ OA, x % 2 = 1) (hEA : ∀ x ∈ EA, 2 ≤ x ∧ x % 2 = 0)
    (hOB : ∀ x ∈ OB, x % 2 = 1) (hEB : ∀ x ∈ EB, 2 ≤ x ∧ x % 2 = 0)
    (hAe : (OA.length + EA.length + zA) % 2 = 0) (hBe : (OB.length + EB.length + zB) % 2 = 0)
    (hAge2 : 2 ≤ OA.length + EA.length) (hBge2 : 2 ≤ OB.length + EB.length)
    (hzA : 1 ≤ zA) (hzB : 1 ≤ zB) :
    Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) := by
  by_cases hA000 : OA.length % 2 = 0 ∧ EA.length % 2 = 0 ∧ zA % 2 = 0
  · exact diam5_ee_zge1_ordered hOA hEA hOB hEB hAe hBe hAge2 hBge2 hzA hzB (Or.inl hA000)
  by_cases hB000 : OB.length % 2 = 0 ∧ EB.length % 2 = 0 ∧ zB % 2 = 0
  · obtain ⟨d⟩ := diam5_ee_zge1_ordered hOB hEB hOA hEA hBe hAe hBge2 hAge2 hzB hzA (Or.inl hB000)
    exact ⟨d.swap⟩
  by_cases hzA0 : zA % 2 = 0
  · exact diam5_ee_zge1_ordered hOA hEA hOB hEB hAe hBe hAge2 hBge2 hzA hzB
      (Or.inr (Or.inl ⟨by omega, by omega, hzA0, hB000⟩))
  by_cases hzB0 : zB % 2 = 0
  · obtain ⟨d⟩ := diam5_ee_zge1_ordered hOB hEB hOA hEA hBe hAe hBge2 hAge2 hzB hzA
      (Or.inr (Or.inl ⟨by omega, by omega, hzB0, hA000⟩))
    exact ⟨d.swap⟩
  exact diam5_ee_zge1_oddZ hOA hEA hOB hEB hAe hBe hAge2 hBge2 hzA hzB (by omega) (by omega)

theorem diam5_graceful (A B : List ℕ) : Nonempty (D5 A B) := by
  rcases splitParity A with ⟨OA, EA, zA, hOA, hEA, hpA⟩
  rcases splitParity B with ⟨OB, EB, zB, hOB, hEB, hpB⟩
  suffices h : Nonempty (D5 (OA ++ EA ++ List.replicate zA 0) (OB ++ EB ++ List.replicate zB 0)) by
    rcases h with ⟨d⟩
    exact ⟨d.perm hpA.symm hpB.symm⟩
  by_cases hz : zA + zB = 0
  · have hzA0 : zA = 0 := by omega
    have hzB0 : zB = 0 := by omega
    subst hzA0 hzB0
    exact diam5_z0_z0 hOA hEA hOB hEB
  by_cases hA0 : OA.length + EA.length = 0
  · exact engine_b_zeroA hOB hEB (by omega) (by omega)
  by_cases hB0 : OB.length + EB.length = 0
  · obtain ⟨d⟩ := engine_b_zeroA (OA := OB) (EA := EB) (zA := zB) hOA hEA (by omega) (by omega)
    exact ⟨d.swap⟩
  by_cases hA1 : OA.length + EA.length ≤ 1 ∧ 1 ≤ zB
  · exact engine_b_le1A_d4B hOB hEB hA1.1 (Or.inl hA1.2)
  by_cases hB1 : OB.length + EB.length ≤ 1 ∧ 1 ≤ zA
  · obtain ⟨d⟩ := engine_b_le1A_d4B (OA := OB) (EA := EB) (zA := zB) hOA hEA hB1.1 (Or.inl hB1.2)
    exact ⟨d.swap⟩
  have hAge2_of_zB : 1 ≤ zB → 2 ≤ OA.length + EA.length := fun h => by
    by_contra hlt; exact hA1 ⟨by omega, h⟩
  have hBge2_of_zA : 1 ≤ zA → 2 ≤ OB.length + EB.length := fun h => by
    by_contra hlt; exact hB1 ⟨by omega, h⟩
  by_cases hAo : (OA.length + EA.length + zA) % 2 = 1
  · by_cases hzB : 1 ≤ zB
    · exact diam5_oddA_zBge1 hOA hEA hOB hEB hAo (hAge2_of_zB hzB) (by omega) hzB
    · have hzB0 : zB = 0 := by omega
      subst hzB0
      have hzA1 : 1 ≤ zA := by omega
      by_cases hBo : (OB.length + EB.length) % 2 = 1
      · obtain ⟨d⟩ := diam5_oddA_zBge1 (zA := 0) hOB hEB hOA hEA (by omega) (hBge2_of_zA hzA1) (by omega) hzA1
        exact ⟨d.swap⟩
      · exact diam5_oddA_evenB_zB0 hOA hEA hOB hEB hAo (by omega) hzA1
  · by_cases hBo : (OB.length + EB.length + zB) % 2 = 1
    · by_cases hzA : 1 ≤ zA
      · obtain ⟨d⟩ := diam5_oddA_zBge1 hOB hEB hOA hEA hBo (hBge2_of_zA hzA) (by omega) hzA
        exact ⟨d.swap⟩
      · have hzA0 : zA = 0 := by omega
        subst hzA0
        have hzB1 : 1 ≤ zB := by omega
        obtain ⟨d⟩ := diam5_oddA_evenB_zB0 hOB hEB hOA hEA hBo (by omega) hzB1
        exact ⟨d.swap⟩
    · by_cases hzA0 : zA = 0
      · subst hzA0
        have hzB1 : 1 ≤ zB := by omega
        exact diam5_ee_zA0_zBge1 hOA hEA hOB hEB (by omega) (hAge2_of_zB hzB1) (by omega) hzB1
      · by_cases hzB0 : zB = 0
        · subst hzB0
          have hzA1 : 1 ≤ zA := by omega
          obtain ⟨d⟩ := diam5_ee_zA0_zBge1 hOB hEB hOA hEA (by omega) (hBge2_of_zA hzA1) (by omega) hzA1
          exact ⟨d.swap⟩
        · exact diam5_ee_zge1 hOA hEA hOB hEB (by omega) (by omega) (hAge2_of_zB (by omega))
            (hBge2_of_zA (by omega)) (by omega) (by omega)

lemma int_natAbs_sub_eq_distNat (a b : ℕ) : Int.natAbs ((a : ℤ) - (b : ℤ)) = distNat a b := rfl

lemma perm_align {α β : Type*} [DecidableEq α] (f : α → ℕ) (g : β → ℕ) :
    ∀ {la : List α} {lb : List β}, (la.map f).Perm (lb.map g) →
      ∃ la' : List α, la'.Perm la ∧ List.Forall₂ (fun a b => f a = g b) la' lb := by
  intro la lb
  induction lb generalizing la with
  | nil =>
    intro h
    have hnil : la = [] := List.eq_nil_of_length_eq_zero (by simpa using h.length_eq)
    subst hnil
    exact ⟨[], Perm.refl _, List.Forall₂.nil⟩
  | cons b lb' ih =>
    intro h
    have hmem : g b ∈ la.map f := h.symm.subset (by simp)
    rcases List.mem_map.mp hmem with ⟨a, ha, hfa⟩
    have hperm : la.Perm (a :: la.erase a) := List.perm_cons_erase ha
    have hmap : (f a :: (la.erase a).map f).Perm (g b :: lb'.map g) :=
      (hperm.symm.map f).trans h
    rw [hfa] at hmap
    obtain ⟨la', hla'_perm, hfor⟩ := ih hmap.cons_inv
    exact ⟨a :: la', (Perm.cons a hla'_perm).trans hperm.symm, List.Forall₂.cons hfa hfor⟩

lemma tree_path_length_eq_dist {V : Type} (T : SimpleGraph V) (hT : T.IsTree)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist u v
  have hEq : p = q := (hT.existsUnique_path u v).unique hp hq
  rw [hEq, hqlen]

lemma walk_dist_getVert_le {V : Type} (T : SimpleGraph V) {u v : V}
    (q : T.Walk u v) : ∀ i ≤ q.length, T.dist u (q.getVert i) ≤ i ∧ T.dist (q.getVert i) v ≤ q.length - i := by
  induction q with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp
  | @cons x y z hxy tail ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [Walk.getVert_zero, dist_self, Nat.zero_le, Nat.sub_zero, true_and]
      exact T.dist_le (Walk.cons hxy tail)
    | succ j =>
      simp only [Walk.getVert_cons_succ, Walk.length_cons] at hi ⊢
      have hj := ih j (by omega)
      constructor
      · calc T.dist x (tail.getVert j)
            ≤ T.dist x y + T.dist y (tail.getVert j) := hxy.reachable.dist_triangle_left _
          _ ≤ 1 + j := by rw [T.dist_eq_one_iff_adj.mpr hxy]; omega
          _ = j + 1 := by omega
      · simpa using hj.2

lemma tree_adj_dist_split {V : Type} [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    {r₀ r₁ : V} (hadj : T.Adj r₀ r₁) (v : V) :
    T.dist r₁ v = T.dist r₀ v + 1 ∨ T.dist r₀ v = T.dist r₁ v + 1 := by
  obtain ⟨p₀, hp₀, hp₀len⟩ := hT.connected.exists_path_of_dist r₀ v
  by_cases hr₁ : r₁ ∈ p₀.support
  · right
    have htake : p₀.takeUntil r₁ hr₁ = Walk.cons hadj Walk.nil :=
      (hT.existsUnique_path r₀ r₁).unique (hp₀.takeUntil hr₁)
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))
    have hdrop_len : (p₀.dropUntil r₁ hr₁).length = T.dist r₁ v :=
      tree_path_length_eq_dist T hT _ (hp₀.dropUntil hr₁)
    have hspec := congrArg Walk.length (p₀.take_spec hr₁)
    rw [Walk.length_append, htake, hdrop_len, hp₀len] at hspec
    simp at hspec; omega
  · left
    have hq : (Walk.cons hadj.symm p₀).IsPath :=
      (Walk.cons_isPath_iff hadj.symm p₀).mpr ⟨hp₀, hr₁⟩
    have hlen := tree_path_length_eq_dist T hT _ hq
    simp [hp₀len] at hlen; omega

lemma tree_side_path_all_side {V : Type} [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    {r₀ r₁ v : V} (hadj : T.Adj r₀ r₁) (hside : T.dist r₁ v = T.dist r₀ v + 1)
    {p : T.Walk r₀ v} (hp : p.IsPath) :
    ∀ w ∈ p.support, T.dist r₁ w = T.dist r₀ w + 1 := by
  have hr₁_not : r₁ ∉ p.support := by
    intro hr₁
    have htake : p.takeUntil r₁ hr₁ = Walk.cons hadj Walk.nil :=
      (hT.existsUnique_path r₀ r₁).unique (hp.takeUntil hr₁)
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))
    have hdrop_len : (p.dropUntil r₁ hr₁).length = T.dist r₁ v :=
      tree_path_length_eq_dist T hT _ (hp.dropUntil hr₁)
    have hplen : p.length = T.dist r₀ v := tree_path_length_eq_dist T hT p hp
    have hspec := congrArg Walk.length (p.take_spec hr₁)
    rw [Walk.length_append, htake, hdrop_len, hplen] at hspec
    simp at hspec; omega
  intro w hw
  have hsub : (p.takeUntil w hw).IsPath := hp.takeUntil hw
  have hr₁_sub : r₁ ∉ (p.takeUntil w hw).support :=
    fun h => hr₁_not (p.support_takeUntil_subset_support hw h)
  have hq : (Walk.cons hadj.symm (p.takeUntil w hw)).IsPath :=
    (Walk.cons_isPath_iff hadj.symm _).mpr ⟨hsub, hr₁_sub⟩
  have h1 := tree_path_length_eq_dist T hT _ hsub
  have h2 := tree_path_length_eq_dist T hT _ hq
  simp [h1] at h2; omega

lemma tree_diam5_exists_bicenter {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (hedge : ∃ u v, T.Adj u v) (hdiam : ∀ u v, T.dist u v ≤ 5) :
    ∃ r₀ r₁ : V, T.Adj r₀ r₁ ∧ ∀ v : V, min (T.dist r₀ v) (T.dist r₁ v) ≤ 2 := by
  rcases hedge with ⟨u₀, v₀, hadj0⟩
  have hne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(u₀, v₀), Finset.mem_univ _⟩
  obtain ⟨⟨x, y⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p => T.dist p.1 p.2) hne
  let D := T.dist x y
  have hD_ge1 : 1 ≤ D := by
    have h1 : T.dist u₀ v₀ ≤ D := hmax (u₀, v₀) (Finset.mem_univ _)
    rw [T.dist_eq_one_iff_adj.mpr hadj0] at h1; exact h1
  have hD_le5 : D ≤ 5 := hdiam x y
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist x y
  let k := (D - 1) / 2
  have hk_lt : k < q.length := by omega
  let r₀ := q.getVert k
  let r₁ := q.getVert (k + 1)
  have hadj : T.Adj r₀ r₁ := q.adj_getVert_succ hk_lt
  have hxr₀_le : T.dist x r₀ ≤ k := (walk_dist_getVert_le T q k (by omega)).1
  have hr₁y_le : T.dist r₁ y ≤ D - (k + 1) := by
    simpa [hqlen] using (walk_dist_getVert_le T q (k + 1) (by omega)).2
  have htri : D ≤ T.dist x r₀ + T.dist r₀ r₁ + T.dist r₁ y := by
    calc D = T.dist x y := rfl
      _ ≤ T.dist x r₀ + T.dist r₀ y := hT.connected.dist_triangle
      _ ≤ T.dist x r₀ + (T.dist r₀ r₁ + T.dist r₁ y) := Nat.add_le_add_left hT.connected.dist_triangle _
      _ = T.dist x r₀ + T.dist r₀ r₁ + T.dist r₁ y := (Nat.add_assoc _ _ _).symm
  have hr01 : T.dist r₀ r₁ = 1 := T.dist_eq_one_iff_adj.mpr hadj
  have hxr₀_eq : T.dist x r₀ = k := by omega
  have hr₁y_eq : T.dist r₁ y = D - (k + 1) := by omega
  have hxr₁_eq : T.dist x r₁ = k + 1 := by
    have hle : T.dist x r₁ ≤ k + 1 := (walk_dist_getVert_le T q (k + 1) (by omega)).1
    have htri2 : D ≤ T.dist x r₁ + T.dist r₁ y := hT.connected.dist_triangle
    omega
  have hr₀y_eq : T.dist r₀ y = D - k := by
    have hle : T.dist r₀ y ≤ D - k := by simpa [hqlen] using (walk_dist_getVert_le T q k (by omega)).2
    have htri2 : D ≤ T.dist x r₀ + T.dist r₀ y := hT.connected.dist_triangle
    omega
  refine ⟨r₀, r₁, hadj, fun v => ?_⟩
  rcases tree_adj_dist_split T hT hadj v with hside0 | hside1
  ·
    obtain ⟨p₀, hp₀, hp₀len⟩ := hT.connected.exists_path_of_dist r₀ v
    obtain ⟨q₁, hq₁, hq₁len⟩ := hT.connected.exists_path_of_dist r₁ y
    have hdisj : ∀ w ∈ p₀.reverse.support, w ∉ q₁.support := by
      intro w hw1 hw2
      rw [Walk.support_reverse, List.mem_reverse] at hw1
      have h1 := tree_side_path_all_side T hT hadj hside0 hp₀ w hw1
      have h2 := tree_side_path_all_side T hT hadj.symm (by omega) hq₁ w hw2
      omega
    have hcomb_nodup : (p₀.reverse.append (Walk.cons hadj q₁)).support.Nodup := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      rw [List.nodup_append]
      refine ⟨hp₀.reverse.support_nodup, hq₁.support_nodup, fun a ha b hb hab => ?_⟩
      subst hab; exact hdisj a ha hb
    have hcomb_path : (p₀.reverse.append (Walk.cons hadj q₁)).IsPath :=
      Walk.IsPath.mk' hcomb_nodup
    have hlen := tree_path_length_eq_dist T hT _ hcomb_path
    have hleD : T.dist v y ≤ D := hmax (v, y) (Finset.mem_univ _)
    simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons, hp₀len, hq₁len, hr₁y_eq] at hlen
    have : T.dist r₀ v ≤ 2 := by omega
    exact le_trans (min_le_left _ _) this
  ·
    obtain ⟨p₁, hp₁, hp₁len⟩ := hT.connected.exists_path_of_dist r₁ v
    obtain ⟨q₀, hq₀, hq₀len⟩ := hT.connected.exists_path_of_dist r₀ x
    have hdisj : ∀ w ∈ p₁.reverse.support, w ∉ q₀.support := by
      intro w hw1 hw2
      rw [Walk.support_reverse, List.mem_reverse] at hw1
      have h1 := tree_side_path_all_side T hT hadj.symm hside1 hp₁ w hw1
      have h2 := tree_side_path_all_side T hT hadj
        (by rw [T.dist_comm (u := r₁) (v := x), T.dist_comm (u := r₀) (v := x)]; omega) hq₀ w hw2
      omega
    have hcomb_nodup : (p₁.reverse.append (Walk.cons hadj.symm q₀)).support.Nodup := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      rw [List.nodup_append]
      refine ⟨hp₁.reverse.support_nodup, hq₀.support_nodup, fun a ha b hb hab => ?_⟩
      subst hab; exact hdisj a ha hb
    have hcomb_path : (p₁.reverse.append (Walk.cons hadj.symm q₀)).IsPath :=
      Walk.IsPath.mk' hcomb_nodup
    have hlen := tree_path_length_eq_dist T hT _ hcomb_path
    have hleD : T.dist v x ≤ D := hmax (v, x) (Finset.mem_univ _)
    simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons, hp₁len, hq₀len] at hlen
    rw [T.dist_comm (u := r₀) (v := x), hxr₀_eq] at hlen
    have : T.dist r₁ v ≤ 2 := by omega
    exact le_trans (min_le_right _ _) this

lemma tree_bicenter_leaf_props {V : Type} (T : SimpleGraph V) (hT : T.IsTree)
    {r₀ r₁ w l : V} (hadj : T.Adj r₀ r₁) (hw : T.Adj r₀ w ∧ w ≠ r₁) (hl : T.Adj w l ∧ l ≠ r₀) :
    T.dist r₀ l = 2 ∧ T.dist r₁ l = 3 ∧
      ∀ w' : V, T.Adj r₀ w' → T.Adj w' l → w' = w := by
  have hp2 : (Walk.cons hw.1 (Walk.cons hl.1 Walk.nil)).IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨Walk.IsPath.nil, by simp [hl.1.ne]⟩, ?_⟩
    simp [hw.1.ne, hl.2.symm]
  have hd0 : T.dist r₀ l = 2 := by
    simpa using (tree_path_length_eq_dist T hT _ hp2).symm
  have hr₁_ne_l : r₁ ≠ l := by
    intro heq; subst heq
    have h1 : Walk.cons hw.1 (Walk.cons hl.1 Walk.nil) = Walk.cons hadj Walk.nil :=
      (hT.existsUnique_path r₀ r₁).unique hp2
        ((Walk.cons_isPath_iff hadj Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hadj.ne]⟩)
    have := congrArg Walk.length h1; simp at this
  have hp3 : (Walk.cons hadj.symm (Walk.cons hw.1 (Walk.cons hl.1 Walk.nil))).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hp2, by simp [hadj.ne.symm, hw.2.symm, hr₁_ne_l]⟩
  have hd1 : T.dist r₁ l = 3 := by
    simpa using (tree_path_length_eq_dist T hT _ hp3).symm
  refine ⟨hd0, hd1, fun w' hw' hl' => ?_⟩
  have hp2' : (Walk.cons hw' (Walk.cons hl' Walk.nil)).IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨Walk.IsPath.nil, by simp [hl'.ne]⟩, ?_⟩
    simp [hw'.ne, hl.2.symm]
  have heq := (hT.existsUnique_path r₀ l).unique hp2' hp2
  have hsnd := congrArg Walk.snd heq
  simpa using hsnd

lemma tree_bicenter_dist2_parent {V : Type} (T : SimpleGraph V) (hT : T.IsTree)
    {r₀ r₁ v : V} (hadj : T.Adj r₀ r₁) (hd0 : T.dist r₀ v = 2) (hd1 : T.dist r₁ v = 3) :
    ∃ w : V, (T.Adj r₀ w ∧ w ≠ r₁) ∧ (T.Adj w v ∧ v ≠ r₀) := by
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist r₀ v
  rw [hd0] at hplen
  match p with
  | .cons h1 (.cons h2 .nil) =>
    rename_i w
    have hvne : v ≠ r₀ := by
      intro h; subst h; simp at hd0
    have hwne : w ≠ r₁ := by
      intro h
      rw [h] at h2
      have hle : T.dist r₁ v = 1 := T.dist_eq_one_iff_adj.mpr h2
      omega
    exact ⟨w, ⟨h1, hwne⟩, ⟨h2, hvne⟩⟩
  | .nil => simp at hplen
  | .cons _ .nil => simp at hplen
  | .cons _ (.cons _ (.cons _ _)) => simp at hplen

lemma zipWith_flatten_map_fst {V : Type} (L : V → List V) :
    ∀ (ch : List (ℕ × List ℕ)) (N : List V),
      List.Forall₂ (fun p w => p.2.length = (L w).length) ch N →
      (List.zipWith (fun p w => (w, p.1) :: (L w).zip p.2) ch N).flatten.map Prod.fst =
        N.flatMap (fun w => w :: L w) := by
  intro ch N hfor
  induction hfor with
  | nil => simp
  | @cons p w ch' N' hlen _ ih =>
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.map_append, List.map_cons,
      List.flatMap_cons, List.cons_append, ih]
    congr 2
    rw [List.map_fst_zip (by omega)]

lemma zipWith_flatten_map_snd {V : Type} (L : V → List V) :
    ∀ (ch : List (ℕ × List ℕ)) (N : List V),
      List.Forall₂ (fun p w => p.2.length = (L w).length) ch N →
      (List.zipWith (fun p w => (w, p.1) :: (L w).zip p.2) ch N).flatten.map Prod.snd =
        ch.flatMap (fun p => p.1 :: p.2) := by
  intro ch N hfor
  induction hfor with
  | nil => simp
  | @cons p w ch' N' hlen _ ih =>
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.map_append, List.map_cons,
      List.flatMap_cons, List.cons_append, ih]
    congr 2
    rw [List.map_snd_zip (by omega)]

lemma zipWith_edges_weights {V : Type} (L : V → List V) (f : V → ℕ) (r : V) (fr : ℕ)
    (hfr : f r = fr) :
    ∀ (ch : List (ℕ × List ℕ)) (N : List V),
      List.Forall₂ (fun p w => p.2.length = (L w).length) ch N →
      (∀ x ∈ (List.zipWith (fun p w => (w, p.1) :: (L w).zip p.2) ch N).flatten, f x.1 = x.2) →
      (N.flatMap (fun w => s(r, w) :: (L w).map (fun l => s(w, l)))).map
        (fun e => e.lift ⟨fun u v => distNat (f u) (f v), fun _ _ => distNat_comm _ _⟩) =
        ch.flatMap (fun p => distNat fr p.1 :: p.2.map (distNat p.1)) := by
  intro ch N hfor hf
  induction hfor with
  | nil => simp
  | @cons p w ch' N' hlen _ ih =>
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.mem_append, List.mem_cons] at hf
    have hfw : f w = p.1 := hf (w, p.1) (Or.inl (Or.inl rfl))
    have hfl : ∀ x ∈ (L w).zip p.2, f x.1 = x.2 := fun x hx => hf x (Or.inl (Or.inr hx))
    have ih' := ih (fun x hx => hf x (Or.inr hx))
    simp only [List.flatMap_cons, List.map_append, List.map_cons, Sym2.lift_mk, hfr, hfw, ih']
    congr 2
    have haux : ∀ (ls : List V) (ns : List ℕ), ls.length = ns.length →
        (∀ x ∈ ls.zip ns, f x.1 = x.2) →
        (ls.map (fun l => s(w, l))).map
          (fun e => e.lift ⟨fun u v => distNat (f u) (f v), fun _ _ => distNat_comm _ _⟩) =
        ns.map (distNat p.1) := by
      intro ls
      induction ls with
      | nil =>
        intro ns hln _; cases ns with | nil => rfl | cons _ _ => simp at hln
      | cons l lt ihl =>
        intro ns hln hfl'
        cases ns with
        | nil => simp at hln
        | cons n nt =>
          simp only [List.map_cons, Sym2.lift_mk, hfw]
          have h1 : f l = n := hfl' (l, n) (by simp)
          rw [h1, ihl nt (by simp at hln; omega) (fun x hx => hfl' x (by simp [hx]))]
    exact haux (L w) p.2 hlen.symm hfl

theorem tree_diam5_graceful {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hedge : ∃ u v, T.Adj u v) (hdiam : ∀ u v : V, T.dist u v ≤ 5) :
    let m := T.edgeFinset.card
    ∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ m) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m := by
  intro m
  obtain ⟨r₀, r₁, hadj, hbound⟩ := tree_diam5_exists_bicenter T hT hedge hdiam
  let N₀ : List V := (Finset.univ.filter (fun w => T.Adj r₀ w ∧ w ≠ r₁)).toList
  let L₀ : V → List V := fun w => (Finset.univ.filter (fun l => T.Adj w l ∧ l ≠ r₀)).toList
  let N₁ : List V := (Finset.univ.filter (fun w => T.Adj r₁ w ∧ w ≠ r₀)).toList
  let L₁ : V → List V := fun w => (Finset.univ.filter (fun l => T.Adj w l ∧ l ≠ r₁)).toList
  have hN₀_nd : N₀.Nodup := Finset.nodup_toList _
  have hN₁_nd : N₁.Nodup := Finset.nodup_toList _
  have hL₀_nd : ∀ w, (L₀ w).Nodup := fun w => Finset.nodup_toList _
  have hL₁_nd : ∀ w, (L₁ w).Nodup := fun w => Finset.nodup_toList _
  have hN₀_mem : ∀ w, w ∈ N₀ ↔ T.Adj r₀ w ∧ w ≠ r₁ := fun w => by simp [N₀]
  have hN₁_mem : ∀ w, w ∈ N₁ ↔ T.Adj r₁ w ∧ w ≠ r₀ := fun w => by simp [N₁]
  have hL₀_mem : ∀ w l, l ∈ L₀ w ↔ T.Adj w l ∧ l ≠ r₀ := fun w l => by simp [L₀]
  have hL₁_mem : ∀ w l, l ∈ L₁ w ↔ T.Adj w l ∧ l ≠ r₁ := fun w l => by simp [L₁]
  have hd_N₀ : ∀ w ∈ N₀, T.dist r₀ w = 1 ∧ T.dist r₁ w = 2 := by
    intro w hw; rw [hN₀_mem] at hw
    have h1 : T.dist r₀ w = 1 := T.dist_eq_one_iff_adj.mpr hw.1
    have hp2 : (Walk.cons hadj.symm (Walk.cons hw.1 Walk.nil)).IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨Walk.IsPath.nil, by simp [hw.1.ne]⟩, by simp [hadj.ne.symm, hw.2.symm]⟩
    exact ⟨h1, by simpa using (tree_path_length_eq_dist T hT _ hp2).symm⟩
  have hd_N₁ : ∀ w ∈ N₁, T.dist r₁ w = 1 ∧ T.dist r₀ w = 2 := by
    intro w hw; rw [hN₁_mem] at hw
    have h1 : T.dist r₁ w = 1 := T.dist_eq_one_iff_adj.mpr hw.1
    have hp2 : (Walk.cons hadj (Walk.cons hw.1 Walk.nil)).IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨Walk.IsPath.nil, by simp [hw.1.ne]⟩, by simp [hadj.ne, hw.2.symm]⟩
    exact ⟨h1, by simpa using (tree_path_length_eq_dist T hT _ hp2).symm⟩
  have hd_L₀ : ∀ w ∈ N₀, ∀ l ∈ L₀ w, T.dist r₀ l = 2 ∧ T.dist r₁ l = 3 := by
    intro w hw l hl; rw [hN₀_mem] at hw; rw [hL₀_mem] at hl
    have hp := tree_bicenter_leaf_props T hT hadj hw hl
    exact ⟨hp.1, hp.2.1⟩
  have hd_L₁ : ∀ w ∈ N₁, ∀ l ∈ L₁ w, T.dist r₁ l = 2 ∧ T.dist r₀ l = 3 := by
    intro w hw l hl; rw [hN₁_mem] at hw; rw [hL₁_mem] at hl
    have hp := tree_bicenter_leaf_props T hT hadj.symm hw hl
    exact ⟨hp.1, hp.2.1⟩
  let verts₀ := N₀.flatMap (fun w => w :: L₀ w)
  let verts₁ := N₁.flatMap (fun w => w :: L₁ w)
  let verts : List V := r₀ :: r₁ :: (verts₀ ++ verts₁)
  have hdisj_L₀ : ∀ w₁ ∈ N₀, ∀ w₂ ∈ N₀, w₁ ≠ w₂ → ∀ x, x ∈ L₀ w₁ → x ∉ L₀ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hne x hx1 hx2
    rw [hN₀_mem] at hw₁ hw₂; rw [hL₀_mem] at hx1 hx2
    exact hne ((tree_bicenter_leaf_props T hT hadj hw₁ hx1).2.2 w₂ hw₂.1 hx2.1).symm
  have hdisj_L₁ : ∀ w₁ ∈ N₁, ∀ w₂ ∈ N₁, w₁ ≠ w₂ → ∀ x, x ∈ L₁ w₁ → x ∉ L₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hne x hx1 hx2
    rw [hN₁_mem] at hw₁ hw₂; rw [hL₁_mem] at hx1 hx2
    exact hne ((tree_bicenter_leaf_props T hT hadj.symm hw₁ hx1).2.2 w₂ hw₂.1 hx2.1).symm
  have hverts₀_nd : verts₀.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun w hw => List.nodup_cons.mpr ⟨fun hmem => ?_, hL₀_nd w⟩, ?_⟩
    · have h1 := (hd_N₀ w hw).1; have h2 := (hd_L₀ w hw w hmem).1; omega
    · refine hN₀_nd.imp_of_mem fun {w₁ w₂} hw₁ hw₂ hne x hx1 hx2 => ?_
      simp only [List.mem_cons] at hx1 hx2
      rcases hx1 with h1 | hx1 <;> rcases hx2 with h2 | hx2
      · exact hne (h1.symm.trans h2)
      · rw [h1] at hx2; have ha := (hd_N₀ w₁ hw₁).1; have hb := (hd_L₀ w₂ hw₂ w₁ hx2).1; omega
      · rw [h2] at hx1; have ha := (hd_L₀ w₁ hw₁ w₂ hx1).1; have hb := (hd_N₀ w₂ hw₂).1; omega
      · exact hdisj_L₀ w₁ hw₁ w₂ hw₂ hne x hx1 hx2
  have hverts₁_nd : verts₁.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun w hw => List.nodup_cons.mpr ⟨fun hmem => ?_, hL₁_nd w⟩, ?_⟩
    · have h1 := (hd_N₁ w hw).1; have h2 := (hd_L₁ w hw w hmem).1; omega
    · refine hN₁_nd.imp_of_mem fun {w₁ w₂} hw₁ hw₂ hne x hx1 hx2 => ?_
      simp only [List.mem_cons] at hx1 hx2
      rcases hx1 with h1 | hx1 <;> rcases hx2 with h2 | hx2
      · exact hne (h1.symm.trans h2)
      · rw [h1] at hx2; have ha := (hd_N₁ w₁ hw₁).1; have hb := (hd_L₁ w₂ hw₂ w₁ hx2).1; omega
      · rw [h2] at hx1; have ha := (hd_L₁ w₁ hw₁ w₂ hx1).1; have hb := (hd_N₁ w₂ hw₂).1; omega
      · exact hdisj_L₁ w₁ hw₁ w₂ hw₂ hne x hx1 hx2
  have hv₀_side : ∀ x ∈ verts₀, T.dist r₀ x < T.dist r₁ x ∧ 1 ≤ T.dist r₀ x := by
    intro x hx; rw [List.mem_flatMap] at hx
    rcases hx with ⟨w, hw, hx⟩; simp only [List.mem_cons] at hx
    rcases hx with hEq | hx
    · rw [hEq]; have h := hd_N₀ w hw; omega
    · have h := hd_L₀ w hw x hx; omega
  have hv₁_side : ∀ x ∈ verts₁, T.dist r₁ x < T.dist r₀ x ∧ 1 ≤ T.dist r₁ x := by
    intro x hx; rw [List.mem_flatMap] at hx
    rcases hx with ⟨w, hw, hx⟩; simp only [List.mem_cons] at hx
    rcases hx with hEq | hx
    · rw [hEq]; have h := hd_N₁ w hw; omega
    · have h := hd_L₁ w hw x hx; omega
  have hverts_nd : verts.Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, hverts₀_nd, hverts₁_nd, fun a ha b hb hab => ?_⟩
    · intro h; simp only [List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · exact hadj.ne h
      · have := (hv₀_side r₀ h).2; simp at this
      · have := (hv₁_side r₀ h).1; simp [T.dist_eq_one_iff_adj.mpr hadj.symm] at this
    · intro h; simp only [List.mem_append] at h
      rcases h with h | h
      · have := (hv₀_side r₁ h).1; simp [T.dist_eq_one_iff_adj.mpr hadj] at this
      · have := (hv₁_side r₁ h).2; simp at this
    · subst hab; have h1 := (hv₀_side a ha).1; have h2 := (hv₁_side a hb).1; omega
  have hverts_mem : ∀ v : V, v ∈ verts := by
    intro v
    have hb := hbound v
    rcases tree_adj_dist_split T hT hadj v with hside0 | hside1
    · have hd0_le2 : T.dist r₀ v ≤ 2 := by omega
      by_cases h0 : T.dist r₀ v = 0
      · have heq : r₀ = v := (hT.connected.dist_eq_zero_iff).mp h0
        subst heq; simp [verts]
      · by_cases h1 : T.dist r₀ v = 1
        · have hadjv : T.Adj r₀ v := T.dist_eq_one_iff_adj.mp h1
          have hne : v ≠ r₁ := by intro h; subst h; simp at hside0
          have hvN : v ∈ N₀ := (hN₀_mem v).mpr ⟨hadjv, hne⟩
          simp only [verts, List.mem_cons, List.mem_append]
          right; right; left; exact List.mem_flatMap.mpr ⟨v, hvN, by simp⟩
        · have hd0 : T.dist r₀ v = 2 := by omega
          have hd1 : T.dist r₁ v = 3 := by omega
          obtain ⟨w, hw, hlv⟩ := tree_bicenter_dist2_parent T hT hadj hd0 hd1
          simp only [verts, List.mem_cons, List.mem_append]
          right; right; left
          exact List.mem_flatMap.mpr ⟨w, (hN₀_mem w).mpr hw, by simp [(hL₀_mem w v).mpr hlv]⟩
    · have hd1_le2 : T.dist r₁ v ≤ 2 := by omega
      by_cases h0 : T.dist r₁ v = 0
      · have heq : r₁ = v := (hT.connected.dist_eq_zero_iff).mp h0
        subst heq; simp [verts]
      · by_cases h1 : T.dist r₁ v = 1
        · have hadjv : T.Adj r₁ v := T.dist_eq_one_iff_adj.mp h1
          have hne : v ≠ r₀ := by intro h; subst h; simp at hside1
          have hvN : v ∈ N₁ := (hN₁_mem v).mpr ⟨hadjv, hne⟩
          simp only [verts, List.mem_cons, List.mem_append]
          right; right; right; exact List.mem_flatMap.mpr ⟨v, hvN, by simp⟩
        · have hd1 : T.dist r₁ v = 2 := by omega
          have hd0 : T.dist r₀ v = 3 := by omega
          obtain ⟨w, hw, hlv⟩ := tree_bicenter_dist2_parent T hT hadj.symm hd1 hd0
          simp only [verts, List.mem_cons, List.mem_append]
          right; right; right
          exact List.mem_flatMap.mpr ⟨w, (hN₁_mem w).mpr hw, by simp [(hL₁_mem w v).mpr hlv]⟩
  let A := N₀.map (fun w => (L₀ w).length)
  let B := N₁.map (fun w => (L₁ w).length)
  obtain ⟨d⟩ := diam5_graceful A B
  obtain ⟨chA', hchA'_perm, hforA⟩ := perm_align (fun p : ℕ × List ℕ => p.2.length) (fun w => (L₀ w).length) d.hLenA
  obtain ⟨chB', hchB'_perm, hforB⟩ := perm_align (fun p : ℕ × List ℕ => p.2.length) (fun w => (L₁ w).length) d.hLenB
  let pairsA := (List.zipWith (fun p w => (w, p.1) :: (L₀ w).zip p.2) chA' N₀).flatten
  let pairsB := (List.zipWith (fun p w => (w, p.1) :: (L₁ w).zip p.2) chB' N₁).flatten
  let pairs : List (V × ℕ) := (r₀, d.r₀) :: (r₁, d.r₁) :: (pairsA ++ pairsB)
  have hpairs_fst : pairs.map Prod.fst = verts := by
    simp only [pairs, pairsA, pairsB, verts, verts₀, verts₁, List.map_cons, List.map_append,
      zipWith_flatten_map_fst L₀ chA' N₀ hforA, zipWith_flatten_map_fst L₁ chB' N₁ hforB]
  let labels := d.r₀ :: d.r₁ :: (chA'.flatMap (fun p => p.1 :: p.2) ++ chB'.flatMap (fun p => p.1 :: p.2))
  have hpairs_snd : pairs.map Prod.snd = labels := by
    simp only [pairs, pairsA, pairsB, labels, List.map_cons, List.map_append,
      zipWith_flatten_map_snd L₀ chA' N₀ hforA, zipWith_flatten_map_snd L₁ chB' N₁ hforB]
  have hlabels_perm : labels.Perm (List.range (d.M + 1)) := by
    have h1 : labels.Perm (d.r₀ :: d.r₁ :: (d.chA.flatMap (fun p => p.1 :: p.2) ++ d.chB.flatMap (fun p => p.1 :: p.2))) :=
      Perm.cons d.r₀ (Perm.cons d.r₁
        ((hchA'_perm.flatMap_right _).append (hchB'_perm.flatMap_right _)))
    exact h1.trans d.hVerts
  have hlabels_nd : labels.Nodup := hlabels_perm.nodup_iff.mpr List.nodup_range
  have hm_eq : d.M = m := by
    have hcardV : verts.length = Fintype.card V := by
      have htf : verts.toFinset = Finset.univ := by
        ext v; simp [hverts_mem v]
      rw [← List.toFinset_card_of_nodup hverts_nd, htf, Finset.card_univ]
    have hlen1 : verts.length = d.M + 1 := by
      calc verts.length = (pairs.map Prod.fst).length := by rw [hpairs_fst]
        _ = pairs.length := List.length_map _
        _ = (pairs.map Prod.snd).length := (List.length_map _).symm
        _ = labels.length := by rw [hpairs_snd]
        _ = (List.range (d.M + 1)).length := hlabels_perm.length_eq
        _ = d.M + 1 := List.length_range
    have htree_card := hT.card_edgeFinset
    dsimp only [m]; omega
  have hex : ∀ v : V, ∃ n : ℕ, (v, n) ∈ pairs := by
    intro v
    have hv : v ∈ pairs.map Prod.fst := by rw [hpairs_fst]; exact hverts_mem v
    rcases List.mem_map.mp hv with ⟨⟨v', n⟩, hmem, heq⟩
    simp only at heq; subst heq; exact ⟨n, hmem⟩
  let f : V → ℕ := fun v => Classical.choose (hex v)
  have hf_mem : ∀ v : V, (v, f v) ∈ pairs := fun v => Classical.choose_spec (hex v)
  have nodup_map_inj : ∀ {α β : Type} {l : List α} {g : α → β}, (l.map g).Nodup →
      ∀ {x y : α}, x ∈ l → y ∈ l → g x = g y → x = y := by
    intro α β l g hnd
    induction l with
    | nil => intro x _ hx; simp at hx
    | cons a t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      intro x y hx hy hgx
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨y, hy, hgx.symm⟩)
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨x, hx, hgx⟩)
      · exact ih hnd.2 hx hy hgx
  have hf_uniq : ∀ (v : V) (n : ℕ), (v, n) ∈ pairs → f v = n := by
    intro v n hmem
    have hnd : (pairs.map Prod.fst).Nodup := by rw [hpairs_fst]; exact hverts_nd
    exact congrArg Prod.snd (nodup_map_inj hnd (hf_mem v) hmem rfl)
  have hf_inj : Function.Injective f := by
    intro u v hEq
    have hnd : (pairs.map Prod.snd).Nodup := by rw [hpairs_snd]; exact hlabels_nd
    exact congrArg Prod.fst (nodup_map_inj hnd (hf_mem u) (hf_mem v) hEq)
  have hf_le : ∀ v : V, f v ≤ m := by
    intro v
    have hmem : f v ∈ labels := by
      rw [← hpairs_snd]; exact List.mem_map.mpr ⟨(v, f v), hf_mem v, rfl⟩
    have hrg : f v ∈ List.range (d.M + 1) := hlabels_perm.subset hmem
    rw [List.mem_range] at hrg; omega
  let edgeWeight : Sym2 V → ℕ := fun e =>
    e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
      fun u v => by
        show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
        rw [← Int.natAbs_neg, neg_sub]⟩
  have hedgeWeight_eq : ∀ e : Sym2 V,
      edgeWeight e = e.lift ⟨fun u v => distNat (f u) (f v), fun u v => distNat_comm _ _⟩ := by
    intro e
    refine Sym2.ind (fun u v => ?_) e
    exact int_natAbs_sub_eq_distNat (f u) (f v)
  let edges : List (Sym2 V) :=
    s(r₀, r₁) :: (N₀.flatMap (fun w => s(r₀, w) :: (L₀ w).map (fun l => s(w, l))) ++
      N₁.flatMap (fun w => s(r₁, w) :: (L₁ w).map (fun l => s(w, l))))
  have hedges_sub : edges.toFinset ⊆ T.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [mem_edgeFinset]
    simp only [edges, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at he
    rcases he with rfl | ⟨w, hw, he⟩ | ⟨w, hw, he⟩
    · exact hadj
    · rcases he with rfl | ⟨l, hl, rfl⟩
      · exact ((hN₀_mem w).mp hw).1
      · exact ((hL₀_mem w l).mp hl).1
    · rcases he with rfl | ⟨l, hl, rfl⟩
      · exact ((hN₁_mem w).mp hw).1
      · exact ((hL₁_mem w l).mp hl).1
  have hfr₀ : f r₀ = d.r₀ := hf_uniq r₀ d.r₀ (by simp [pairs])
  have hfr₁ : f r₁ = d.r₁ := hf_uniq r₁ d.r₁ (by simp [pairs])
  have hweights_eq : edges.map edgeWeight =
      distNat d.r₀ d.r₁ ::
        (chA'.flatMap (fun p => distNat d.r₀ p.1 :: p.2.map (distNat p.1)) ++
         chB'.flatMap (fun p => distNat d.r₁ p.1 :: p.2.map (distNat p.1))) := by
    rw [List.map_congr_left (fun e _ => hedgeWeight_eq e)]
    simp only [edges, List.map_cons, List.map_append, Sym2.lift_mk, hfr₀, hfr₁]
    congr 1; congr 1
    · exact zipWith_edges_weights L₀ f r₀ d.r₀ hfr₀ chA' N₀ hforA
        (fun x hx => hf_uniq x.1 x.2 (by simp [pairs, pairsA, hx]))
    · exact zipWith_edges_weights L₁ f r₁ d.r₁ hfr₁ chB' N₁ hforB
        (fun x hx => hf_uniq x.1 x.2 (by simp [pairs, pairsB, hx]))
  have hweights_perm : (edges.map edgeWeight).Perm (List.range' 1 d.M) := by
    rw [hweights_eq]
    have h1 : (distNat d.r₀ d.r₁ ::
        (chA'.flatMap (fun p => distNat d.r₀ p.1 :: p.2.map (distNat p.1)) ++
         chB'.flatMap (fun p => distNat d.r₁ p.1 :: p.2.map (distNat p.1)))).Perm
        (distNat d.r₀ d.r₁ ::
        (d.chA.flatMap (fun p => distNat d.r₀ p.1 :: p.2.map (distNat p.1)) ++
         d.chB.flatMap (fun p => distNat d.r₁ p.1 :: p.2.map (distNat p.1)))) :=
      Perm.cons _ ((hchA'_perm.flatMap_right _).append (hchB'_perm.flatMap_right _))
    exact h1.trans d.hWeights
  have himg_edges : edges.toFinset.image edgeWeight = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hk : edgeWeight e ∈ List.range' 1 d.M :=
        hweights_perm.subset (List.mem_map.mpr ⟨e, he, rfl⟩)
      rw [List.mem_range'] at hk
      omega
    · intro ⟨h1, h2⟩
      have hk : k ∈ List.range' 1 d.M := by
        rw [List.mem_range']; exact ⟨k - 1, by omega, by omega⟩
      have hmem := hweights_perm.symm.subset hk
      rcases List.mem_map.mp hmem with ⟨e, he, hke⟩
      exact ⟨e, he, hke⟩
  have hedges_eq : edges.toFinset = T.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le hedges_sub ?_
    calc T.edgeFinset.card = m := rfl
      _ = (Finset.Icc 1 m).card := by simp
      _ = (edges.toFinset.image edgeWeight).card := by rw [himg_edges]
      _ ≤ edges.toFinset.card := Finset.card_image_le
  refine ⟨f, hf_inj, hf_le, ?_⟩
  rw [← hedges_eq]
  exact himg_edges

end OMA.P_GracefulLabeling_graceful_tree_conjecture_R4_H1

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R4.H1 := by
  intro V _ _ T _ hTree hClaw hDiam
  rcases hClaw with ⟨c, a₁, _, _, _, _, _, hadj, _⟩
  exact OMA.P_GracefulLabeling_graceful_tree_conjecture_R4_H1.tree_diam5_graceful T hTree ⟨c, a₁, hadj⟩ hDiam
