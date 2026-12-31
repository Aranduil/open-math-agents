import OMAStatements.S_oeis_a378840_c2
import Mathlib

/-!
Proof of oeis-a378840-c2.

Method. A word is a permutation of 0, ..., N-1 written as a list; `Good o w` says that it
avoids 231 (`Av`) and follows the diamond relations (`Cn`), with positions counted from the
offset o (`rel` relates two positions of one diamond). Removing the largest value N splits a
231-avoiding word as L ++ N :: R with every value of L below every value of R (`decomp`), so
L is a word on 0, ..., m-1 and R, lowered by m, a word on 0, ..., N-m-1, and the diamond
relations hold exactly when they hold in L and in R and no relation goes from the position of
N to a later position (`glue_good`, condition `allowed`). This gives one recurrence
c(N+1) = Sum over allowed m of c(m) c(N-m) (`cnt_succ`, `c_succ`; the offset of R only
matters modulo 4, `cnt_mod`). By residues modulo 4 it becomes four recurrences (`recA` to
`recP`), that is A = 1 + x P A, Q = x P Q + A, U = x P U + Q, P = x P^2 + Q + U for the
series of c(4n), c(4n+1), c(4n+2), c(4n+3); eliminating gives A = 1 + x A^4 + x A^5
(`funeq`). The bridge `A260332_eq` reads a labeling as its reading permutation. This is the
maximum decomposition of Gaurang Kumar's written proof (Zenodo doi 10.5281/zenodo.24662423);
the last part reuses the merged proof of the parent by @rexmhall09.
-/

namespace OMA.P_a378840_c2

open Finset Classical OMA.S_oeis_a378840_c2



def rel (i j : ℕ) : Prop :=
  i / 4 = j / 4 ∧ ((i % 4 = 0 ∧ (j % 4 = 1 ∨ j % 4 = 2)) ∨ ((i % 4 = 1 ∨ i % 4 = 2) ∧ j % 4 = 3))

def Av (w : List ℕ) : Prop :=
  ∀ i j k, i < j → j < k → k < w.length → ¬ (w.getD k 0 < w.getD i 0 ∧ w.getD i 0 < w.getD j 0)

def Cn (o : ℕ) (w : List ℕ) : Prop :=
  ∀ i j, i < j → j < w.length → rel (o + i) (o + j) → w.getD i 0 < w.getD j 0

def Good (o : ℕ) (w : List ℕ) : Prop := Av w ∧ Cn o w

def allowed (o m len : ℕ) : Prop := ∀ j, m < j → j < len → ¬ rel (o + m) (o + j)

def glue (L R : List ℕ) (N : ℕ) : List ℕ := L ++ N :: R.map (· + L.length)

theorem glue_lt (L R : List ℕ) (N i : ℕ) (h : i < L.length) : (glue L R N).getD i 0 = L.getD i 0 :=
  List.getD_append _ _ _ _ h

theorem glue_eq (L R : List ℕ) (N : ℕ) : (glue L R N).getD L.length 0 = N := by
  rw [glue, List.getD_append_right _ _ _ _ le_rfl]; simp

theorem glue_gt (L R : List ℕ) (N t : ℕ) (h : t < R.length) :
    (glue L R N).getD (L.length + 1 + t) 0 = R.getD t 0 + L.length := by
  rw [glue, List.getD_append_right _ _ _ _ (by omega), show L.length + 1 + t - L.length = t + 1 by omega,
    List.getD_cons_succ]
  simp [List.getD_eq_getElem?_getD, h]

theorem glue_length (L R : List ℕ) (N : ℕ) : (glue L R N).length = L.length + 1 + R.length := by
  simp [glue]; ring

/-- The pieces of a glued word, with values: L below m, then N, then R shifted by m. -/
theorem glue_good (o : ℕ) (L R : List ℕ) (N : ℕ) (hL : ∀ x ∈ L, x < L.length)
    (hR : ∀ x ∈ R, x + L.length < N) (hN : L.length ≤ N) :
    Good o (glue L R N) ↔
      allowed o L.length (L.length + 1 + R.length) ∧ Good o L ∧ Good (o + L.length + 1) R := by
  have gL : ∀ i, i < L.length → (glue L R N).getD i 0 < L.length := fun i hi => by
    rw [glue_lt _ _ _ _ hi, List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem _)
  have gR : ∀ t, t < R.length → L.length ≤ (glue L R N).getD (L.length + 1 + t) 0 ∧
      (glue L R N).getD (L.length + 1 + t) 0 < N := fun t ht => by
    rw [glue_gt _ _ _ _ ht]
    rw [List.getD_eq_getElem _ _ ht]
    exact ⟨by omega, hR _ (List.getElem_mem _)⟩
  have gM := glue_eq L R N
  have glen := glue_length L R N
  -- position classification
  have cls : ∀ i, i < L.length + 1 + R.length → i < L.length ∨ i = L.length ∨ ∃ t, t < R.length ∧ i = L.length + 1 + t :=
    fun i hi => by
      rcases Nat.lt_trichotomy i L.length with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨i - L.length - 1, by omega, by omega⟩)
  constructor
  · rintro ⟨hav, hcn⟩
    simp only [Av, Cn, glen] at hav hcn
    refine ⟨fun j hj1 hj2 hr => ?_, ⟨fun i j k hij hjk hk => ?_, fun i j hij hj hr => ?_⟩,
      ⟨fun i j k hij hjk hk => ?_, fun i j hij hj hr => ?_⟩⟩
    · have := hcn L.length j hj1 hj2 hr
      rw [gM] at this
      obtain ⟨t, ht, rfl⟩ : ∃ t, t < R.length ∧ j = L.length + 1 + t := ⟨j - L.length - 1, by omega, by omega⟩
      have := (gR t ht).2; omega
    · have := hav i j k hij hjk (by omega)
      rwa [glue_lt L R N i (by omega), glue_lt L R N j (by omega), glue_lt L R N k (by omega)] at this
    · have := hcn i j hij (by omega) hr
      rwa [glue_lt L R N i (by omega), glue_lt L R N j (by omega)] at this
    · have := hav (L.length + 1 + i) (L.length + 1 + j) (L.length + 1 + k) (by omega) (by omega) (by omega)
      rw [glue_gt L R N i (by omega), glue_gt L R N j (by omega), glue_gt L R N k hk] at this
      omega
    · have := hcn (L.length + 1 + i) (L.length + 1 + j) (by omega) (by omega)
        (by rw [show o + (L.length + 1 + i) = o + L.length + 1 + i by ring,
          show o + (L.length + 1 + j) = o + L.length + 1 + j by ring]; exact hr)
      rw [glue_gt L R N i (by omega), glue_gt L R N j hj] at this
      omega
  · rintro ⟨hal, ⟨avL, cnL⟩, ⟨avR, cnR⟩⟩
    refine ⟨fun i j k hij hjk hk => ?_, fun i j hij hj hr => ?_⟩
    · rw [glen] at hk
      rcases cls k hk with hk' | hk' | ⟨tk, htk, rfl⟩
      · rw [glue_lt L R N i (by omega), glue_lt L R N j (by omega), glue_lt L R N k hk']
        exact avL i j k hij hjk hk'
      · subst hk'; rw [gM]; have := gL i (by omega); omega
      · rcases cls i (by omega) with hi' | hi' | ⟨ti, hti, rfl⟩
        · have := gL i hi'; have := (gR tk htk).1; omega
        · subst hi'; rw [gM]
          rcases cls j (by omega) with hj' | hj' | ⟨tj, htj, rfl⟩
          · omega
          · omega
          · have := (gR tj htj).2; omega
        · obtain ⟨tj, htj, rfl⟩ : ∃ tj, tj < R.length ∧ j = L.length + 1 + tj := ⟨j - L.length - 1, by omega, by omega⟩
          rw [glue_gt L R N ti hti, glue_gt L R N tj htj, glue_gt L R N tk htk]
          have := avR ti tj tk (by omega) (by omega) htk
          omega
    · rw [glen] at hj
      rcases cls j hj with hj' | hj' | ⟨tj, htj, rfl⟩
      · rw [glue_lt L R N i (by omega), glue_lt L R N j hj']
        exact cnL i j hij hj' hr
      · subst hj'; rw [gM]; have := gL i hij; omega
      · rcases cls i (by omega) with hi' | hi' | ⟨ti, hti, rfl⟩
        · have := gL i hi'; have := (gR tj htj).1; omega
        · subst hi'; exact absurd hr (hal _ hij (by omega))
        · rw [glue_gt L R N ti hti, glue_gt L R N tj htj]
          have := cnR ti tj (by omega) htj
            (by rw [show o + L.length + 1 + ti = o + (L.length + 1 + ti) by ring,
              show o + L.length + 1 + tj = o + (L.length + 1 + tj) by ring]; exact hr)
          omega



def PS (N : ℕ) : Finset (List ℕ) := (List.range N).permutations.toFinset

noncomputable def cnt (o N : ℕ) : ℕ := ((PS N).filter (Good o)).card

theorem mem_PS {w : List ℕ} {N : ℕ} : w ∈ PS N ↔ w.Nodup ∧ ∀ x, x ∈ w ↔ x < N := by
  rw [PS, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 List.nodup_range, fun x => by rw [h.mem_iff, List.mem_range]⟩
  · rintro ⟨h1, h2⟩
    exact (List.perm_ext_iff_of_nodup h1 List.nodup_range).2 (fun x => by rw [h2, List.mem_range])

theorem len_PS {w : List ℕ} {N : ℕ} (h : w ∈ PS N) : w.length = N := by
  rw [PS, List.mem_toFinset, List.mem_permutations] at h
  simpa using h.length_eq

/-- Values to the left of the maximum lie below values to its right. -/
theorem left_lt_right {L R : List ℕ} {N x y : ℕ} (hav : Av (L ++ N :: R)) (hx : x ∈ L) (hy : y ∈ R)
    (hxN : x < N) : ¬ y < x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hy
  intro hlt
  have := hav i L.length (L.length + 1 + t) hi (by omega) (by simp; omega)
  apply this
  rw [List.getD_append _ _ _ _ hi, List.getD_append_right _ _ _ _ (by omega),
    List.getD_append_right _ _ _ _ (by omega), show L.length + 1 + t - L.length = t + 1 by omega,
    List.getD_cons_succ, Nat.sub_self, List.getD_cons_zero, List.getD_eq_getElem _ _ ht,
    List.getD_eq_getElem _ _ hi]
  exact ⟨hlt, hxN⟩

theorem decomp {w : List ℕ} {N o : ℕ} (hw : w ∈ PS (N + 1)) (hg : Good o w) :
    ∃ L R, w = glue L R N ∧ L ∈ PS L.length ∧ R ∈ PS (N - L.length) ∧ L.length ≤ N := by
  obtain ⟨hnd, hmem⟩ := mem_PS.1 hw
  obtain ⟨L, R', rfl⟩ := List.mem_iff_append.1 ((hmem N).2 (by omega))
  have hlen := len_PS hw
  simp at hlen
  have nd := hnd
  rw [List.nodup_append] at nd
  obtain ⟨ndL, ndNR, disj⟩ := nd
  rw [List.nodup_cons] at ndNR
  have NL : N ∉ L := fun h => disj _ h _ List.mem_cons_self rfl
  have hLN : ∀ x ∈ L, x < N := fun x hx => by
    have := (hmem x).1 (by simp [hx]); have : x ≠ N := fun e => NL (e ▸ hx); omega
  have hRN : ∀ y ∈ R', y < N := fun y hy => by
    have := (hmem y).1 (by simp [hy]); have : y ≠ N := fun e => ndNR.1 (e ▸ hy); omega
  have dLR : ∀ x ∈ L, x ∉ R' := fun x hx hR => disj _ hx _ (List.mem_cons_of_mem _ hR) rfl
  have A : ∀ x ∈ L, ∀ y ∈ R', x < y := fun x hx y hy => by
    have h1 := left_lt_right hg.1 hx hy (hLN x hx)
    have : x ≠ y := fun e => dLR x hx (e ▸ hy)
    omega
  set m := L.length with hm
  have B : ∀ x ∈ L, x < m := by
    intro x hx
    by_contra hc
    have sub : range x ⊆ L.toFinset.erase x := by
      intro z hz
      rw [mem_range] at hz
      have hzw := (hmem z).2 (by have := hLN x hx; omega)
      rw [Finset.mem_erase, List.mem_toFinset]
      refine ⟨by omega, ?_⟩
      simp only [List.mem_append, List.mem_cons] at hzw
      rcases hzw with h | h | h
      · exact h
      · have := hLN x hx; omega
      · have := A x hx z h; omega
    have := card_le_card sub
    rw [card_range, card_erase_of_mem (List.mem_toFinset.2 hx), List.toFinset_card_of_nodup ndL] at this
    have : 0 < L.length := List.length_pos_of_mem hx
    omega
  have Lset : L.toFinset = range m := by
    apply eq_of_subset_of_card_le
    · intro x hx; rw [List.mem_toFinset] at hx; exact mem_range.2 (B x hx)
    · rw [card_range, List.toFinset_card_of_nodup ndL]
  have C : ∀ y ∈ R', m ≤ y := by
    intro y hy
    by_contra hc
    have : y ∈ L.toFinset := by rw [Lset]; exact mem_range.2 (by omega)
    exact dLR y (List.mem_toFinset.1 this) hy
  refine ⟨L, R'.map (· - m), ?_, ?_, ?_, by omega⟩
  · rw [glue, List.map_map]
    congr 2
    conv_lhs => rw [← List.map_id R']
    exact List.map_congr_left (fun y hy => by have := C y hy; simp; omega)
  · refine mem_PS.2 ⟨ndL, fun x => ⟨B x, fun hx => ?_⟩⟩
    have : x ∈ L.toFinset := by rw [Lset]; exact mem_range.2 hx
    exact List.mem_toFinset.1 this
  · refine mem_PS.2 ⟨ndNR.2.map_on (fun a ha b hb h => by
      have := C a ha; have := C b hb; omega), fun z => ⟨?_, fun hz => ?_⟩⟩
    · simp only [List.mem_map]
      rintro ⟨y, hy, rfl⟩
      have := hRN y hy; have := C y hy; omega
    · have hyw := (hmem (z + m)).2 (by omega)
      simp only [List.mem_append, List.mem_cons] at hyw
      simp only [List.mem_map]
      rcases hyw with h | h | h
      · have := B _ h; omega
      · omega
      · exact ⟨z + m, h, by omega⟩

theorem glue_mem {L R : List ℕ} {N : ℕ} (hL : L ∈ PS L.length) (hR : R ∈ PS (N - L.length))
    (hN : L.length ≤ N) : glue L R N ∈ PS (N + 1) := by
  obtain ⟨n1, m1⟩ := mem_PS.1 hL
  obtain ⟨n2, m2⟩ := mem_PS.1 hR
  refine mem_PS.2 ⟨?_, fun x => ?_⟩
  · rw [glue, List.nodup_append, List.nodup_cons]
    refine ⟨n1, ⟨fun h => ?_, n2.map (fun a b h => by simpa using h)⟩, ?_⟩
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      have := (m2 y).1 hy; omega
    · intro a ha b hb e
      subst e
      have := (m1 a).1 ha
      simp only [List.mem_cons, List.mem_map] at hb
      rcases hb with h | ⟨y, hy, e⟩
      · omega
      · omega
  · simp only [glue, List.mem_append, List.mem_cons, List.mem_map]
    constructor
    · rintro (h | h | ⟨y, hy, rfl⟩)
      · have := (m1 x).1 h; omega
      · omega
      · have := (m2 y).1 hy; omega
    · intro hx
      rcases Nat.lt_or_ge x L.length with h | h
      · exact Or.inl ((m1 x).2 h)
      · rcases Nat.lt_or_ge x N with h' | h'
        · exact Or.inr (Or.inr ⟨x - L.length, (m2 _).2 (by omega), by omega⟩)
        · exact Or.inr (Or.inl (by omega))

theorem glue_inj {L R L' R' : List ℕ} {N : ℕ} (hl : L.length = L'.length)
    (h : glue L R N = glue L' R' N) : L = L' ∧ R = R' := by
  rw [glue, glue] at h
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  refine ⟨h1, ?_⟩
  simp only [List.cons.injEq, true_and] at h2
  rw [hl] at h2
  exact List.map_injective_iff.2 (fun a b e => by simpa using e) h2

theorem glue_len_eq {L R L' R' : List ℕ} {N : ℕ} (hL : ∀ x ∈ L, x < N) (hR : ∀ x ∈ R, x + L.length < N)
    (hL' : ∀ x ∈ L', x < N) (hR' : ∀ x ∈ R', x + L'.length < N)
    (h : glue L R N = glue L' R' N) : L.length = L'.length := by
  by_contra hne
  wlog hlt : L.length < L'.length generalizing L R L' R'
  · exact this hL' hR' hL hR h.symm (Ne.symm hne) (by omega)
  have e := congrArg (fun w => w.getD L.length 0) h
  simp only [glue_eq] at e
  rw [glue_lt _ _ _ _ hlt] at e
  have := hL' (L'.getD L.length 0) (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _)
  omega

theorem cnt_succ (o N : ℕ) : cnt o (N + 1) =
    ∑ m ∈ (range (N + 1)).filter (fun m => allowed o m (N + 1)),
      cnt o m * cnt (o + m + 1) (N - m) := by
  have key : (PS (N + 1)).filter (Good o) =
      ((range (N + 1)).filter (fun m => allowed o m (N + 1))).biUnion (fun m =>
        (((PS m).filter (Good o)) ×ˢ ((PS (N - m)).filter (Good (o + m + 1)))).image
          (fun p => glue p.1 p.2 N)) := by
    ext w
    simp only [mem_filter, mem_biUnion, mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · rintro ⟨hw, hg⟩
      obtain ⟨L, R, rfl, hL, hR, hN⟩ := decomp hw hg
      have hR' := len_PS hR
      rw [glue_good o L R N (fun x hx => (mem_PS.1 hL).2 x |>.1 hx)
        (fun x hx => by have := ((mem_PS.1 hR).2 x).1 hx; omega) hN] at hg
      obtain ⟨hal, gL, gR⟩ := hg
      refine ⟨L.length, ⟨by omega, by rw [hR'] at hal; rwa [show L.length + 1 + (N - L.length) = N + 1 by omega] at hal⟩,
        L, R, ⟨⟨hL, gL⟩, ⟨hR, gR⟩⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hal⟩, L, R, ⟨⟨hL, gL⟩, ⟨hR, gR⟩⟩, rfl⟩
      have hLl := len_PS hL
      have hRl := len_PS hR
      subst hLl
      refine ⟨glue_mem hL hR (by omega), ?_⟩
      rw [glue_good o L R N (fun x hx => (mem_PS.1 hL).2 x |>.1 hx)
        (fun x hx => by have := ((mem_PS.1 hR).2 x).1 hx; omega) (by omega)]
      exact ⟨by rw [hRl, show L.length + 1 + (N - L.length) = N + 1 by omega]; exact hal, gL, gR⟩
  rw [cnt, key, card_biUnion]
  · refine sum_congr rfl (fun m hm => ?_)
    rw [card_image_of_injOn, card_product, cnt, cnt]
    rintro ⟨L, R⟩ hp ⟨L', R'⟩ hp' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at hp hp'
    have := glue_inj (by rw [len_PS hp.1.1, len_PS hp'.1.1]) e
    simp only at this
    simp [this]
  · intro m hm m' hm' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro w hw hw'
    simp only [mem_image, mem_product, mem_filter, Prod.exists] at hw hw'
    obtain ⟨L, R, ⟨⟨hL, _⟩, ⟨hR, _⟩⟩, rfl⟩ := hw
    obtain ⟨L', R', ⟨⟨hL', _⟩, ⟨hR', _⟩⟩, e⟩ := hw'
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hm hm'
    have l1 := len_PS hL; have l2 := len_PS hL'
    apply hne
    rw [← l1, ← l2]
    refine (glue_len_eq ?_ ?_ ?_ ?_ e).symm
    · intro x hx; have := ((mem_PS.1 hL').2 x).1 hx; omega
    · intro x hx; have := ((mem_PS.1 hR').2 x).1 hx; omega
    · intro x hx; have := ((mem_PS.1 hL).2 x).1 hx; omega
    · intro x hx; have := ((mem_PS.1 hR).2 x).1 hx; omega



theorem rel_add4 (a b : ℕ) : rel (a + 4) (b + 4) ↔ rel a b := by
  unfold rel; constructor <;> intro h <;> omega

theorem good_add4 (o : ℕ) (w : List ℕ) : Good (o + 4) w ↔ Good o w := by
  unfold Good Cn
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i j hij hj hr => h2 i j hij hj (by
      rw [show o + 4 + i = (o + i) + 4 by ring, show o + 4 + j = (o + j) + 4 by ring, rel_add4]; exact hr)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i j hij hj hr => h2 i j hij hj (by
      rw [show o + 4 + i = (o + i) + 4 by ring, show o + 4 + j = (o + j) + 4 by ring, rel_add4] at hr
      exact hr)⟩

theorem cnt_add4 (o N : ℕ) : cnt (o + 4) N = cnt o N := by
  unfold cnt; congr 1; exact filter_congr (fun w _ => good_add4 o w)

theorem cnt_mod (o N : ℕ) : cnt o N = cnt (o % 4) N := by
  induction o using Nat.strong_induction_on with
  | _ o ih =>
    rcases Nat.lt_or_ge o 4 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨p, rfl⟩ : ∃ p, o = p + 4 := ⟨o - 4, by omega⟩
      rw [cnt_add4, ih p (by omega), Nat.add_mod_right]

theorem cnt_zero (o : ℕ) : cnt o 0 = 1 := by
  have : PS 0 = {[]} := by simp [PS]
  rw [cnt, this, filter_singleton, if_pos]; · rfl
  exact ⟨fun i j k _ _ hk => absurd hk (by simp), fun i j _ hj => absurd hj (by simp)⟩

theorem cnt_one (o : ℕ) : cnt o 1 = 1 := by
  have : PS 1 = {[0]} := by simp [PS, List.range_one, List.permutations]
  rw [cnt, this, filter_singleton, if_pos]; · rfl
  exact ⟨fun i j k h1 h2 hk => by simp at hk; omega, fun i j h1 hj => by simp at hj; omega⟩

theorem allowed_iff (m len : ℕ) : allowed 0 m len ↔
    m % 4 = 3 ∨ (m % 4 = 0 ∧ len ≤ m + 1) ∨ (m % 4 = 1 ∧ len ≤ m + 2) ∨ (m % 4 = 2 ∧ len ≤ m + 1) := by
  constructor
  · intro h
    by_contra hc
    have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 := by omega
    rcases this with h0 | h0 | h0
    · exact h (m + 1) (by omega) (by omega) (by unfold rel; omega)
    · exact h (m + 2) (by omega) (by omega) (by unfold rel; omega)
    · exact h (m + 1) (by omega) (by omega) (by unfold rel; omega)
  · intro h j hj1 hj2 hr
    unfold rel at hr
    omega

noncomputable def c (n : ℕ) : ℕ := cnt 0 n

theorem c_succ (N : ℕ) : c (N + 1) =
    ∑ m ∈ (range (N + 1)).filter (fun m => m % 4 = 3 ∨ (m % 4 = 0 ∧ N + 1 ≤ m + 1) ∨
      (m % 4 = 1 ∧ N + 1 ≤ m + 2) ∨ (m % 4 = 2 ∧ N + 1 ≤ m + 1)), c m * c (N - m) := by
  rw [c, cnt_succ]
  rw [filter_congr (fun m _ => allowed_iff m (N + 1))]
  refine sum_congr rfl (fun m hm => ?_)
  rw [mem_filter] at hm
  rw [zero_add, c, c]
  congr 1
  rcases hm.2 with h | h | h | h
  · rw [cnt_mod, show (m + 1) % 4 = 0 by omega]
  · rw [show N - m = 0 by omega, cnt_zero, cnt_zero]
  · rcases Nat.lt_or_ge (N - m) 1 with h' | h'
    · rw [show N - m = 0 by omega, cnt_zero, cnt_zero]
    · rw [show N - m = 1 by omega, cnt_one, cnt_one]
  · rw [show N - m = 0 by omega, cnt_zero, cnt_zero]

theorem c_zero : c 0 = 1 := cnt_zero 0
theorem c_one : c 1 = 1 := cnt_one 0

theorem img3_inj (s : Finset ℕ) : Set.InjOn (fun i => 4 * i + 3) (s : Set ℕ) :=
  fun a _ b _ h => by simp at h; omega

theorem recA (n : ℕ) : c (4 * (n + 1)) = ∑ i ∈ range (n + 1), c (4 * i + 3) * c (4 * (n - i)) := by
  rw [show 4 * (n + 1) = (4 * n + 3) + 1 by ring, c_succ]
  have : (range (4 * n + 3 + 1)).filter (fun m => m % 4 = 3 ∨ (m % 4 = 0 ∧ 4 * n + 3 + 1 ≤ m + 1) ∨
      (m % 4 = 1 ∧ 4 * n + 3 + 1 ≤ m + 2) ∨ (m % 4 = 2 ∧ 4 * n + 3 + 1 ≤ m + 1)) =
      (range (n + 1)).image (fun i => 4 * i + 3) := by
    ext m; simp only [mem_filter, mem_range, mem_image]
    constructor
    · intro h; exact ⟨m / 4, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [this, sum_image (img3_inj _)]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  congr 2; omega

theorem recQ (k : ℕ) : c (4 * k + 1) =
    ∑ i ∈ range k, c (4 * i + 3) * c (4 * (k - 1 - i) + 1) + c (4 * k) := by
  rw [c_succ]
  have : (range (4 * k + 1)).filter (fun m => m % 4 = 3 ∨ (m % 4 = 0 ∧ 4 * k + 1 ≤ m + 1) ∨
      (m % 4 = 1 ∧ 4 * k + 1 ≤ m + 2) ∨ (m % 4 = 2 ∧ 4 * k + 1 ≤ m + 1)) =
      insert (4 * k) ((range k).image (fun i => 4 * i + 3)) := by
    ext m; simp only [mem_filter, mem_range, mem_image, mem_insert]
    constructor
    · intro h
      by_cases hm : m % 4 = 3
      · exact Or.inr ⟨m / 4, by omega, by omega⟩
      · left; omega
    · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
  rw [this, sum_insert (by simp; omega), sum_image (img3_inj _), Nat.sub_self, c_zero, mul_one, add_comm]
  congr 1
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  congr 2; omega

theorem recU (k : ℕ) : c (4 * k + 2) =
    ∑ i ∈ range k, c (4 * i + 3) * c (4 * (k - 1 - i) + 2) + c (4 * k + 1) := by
  rw [show 4 * k + 2 = (4 * k + 1) + 1 by ring, c_succ]
  have : (range (4 * k + 1 + 1)).filter (fun m => m % 4 = 3 ∨ (m % 4 = 0 ∧ 4 * k + 1 + 1 ≤ m + 1) ∨
      (m % 4 = 1 ∧ 4 * k + 1 + 1 ≤ m + 2) ∨ (m % 4 = 2 ∧ 4 * k + 1 + 1 ≤ m + 1)) =
      insert (4 * k + 1) ((range k).image (fun i => 4 * i + 3)) := by
    ext m; simp only [mem_filter, mem_range, mem_image, mem_insert]
    constructor
    · intro h
      by_cases hm : m % 4 = 3
      · exact Or.inr ⟨m / 4, by omega, by omega⟩
      · left; omega
    · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
  rw [this, sum_insert (by simp; omega), sum_image (img3_inj _), Nat.sub_self, c_zero, mul_one, add_comm]
  congr 1
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  congr 2; omega

theorem recP (k : ℕ) : c (4 * k + 3) =
    ∑ i ∈ range k, c (4 * i + 3) * c (4 * (k - 1 - i) + 3) + c (4 * k + 1) + c (4 * k + 2) := by
  rw [show 4 * k + 3 = (4 * k + 2) + 1 by ring, c_succ]
  have : (range (4 * k + 2 + 1)).filter (fun m => m % 4 = 3 ∨ (m % 4 = 0 ∧ 4 * k + 2 + 1 ≤ m + 1) ∨
      (m % 4 = 1 ∧ 4 * k + 2 + 1 ≤ m + 2) ∨ (m % 4 = 2 ∧ 4 * k + 2 + 1 ≤ m + 1)) =
      insert (4 * k + 1) (insert (4 * k + 2) ((range k).image (fun i => 4 * i + 3))) := by
    ext m; simp only [mem_filter, mem_range, mem_image, mem_insert]
    constructor
    · intro h
      by_cases hm : m % 4 = 3
      · exact Or.inr (Or.inr ⟨m / 4, by omega, by omega⟩)
      · omega
    · rintro (rfl | rfl | ⟨a, ha, rfl⟩) <;> omega
  rw [this, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_image (img3_inj _),
    show 4 * k + 2 - (4 * k + 1) = 1 by omega, show 4 * k + 2 - (4 * k + 2) = 0 by omega,
    c_zero, c_one, mul_one, mul_one]
  rw [show ∀ a b d : ℕ, a + (b + d) = d + a + b from fun a b d => by ring]
  congr 2
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  congr 2; omega



open PowerSeries

noncomputable def gA : PowerSeries ℚ := mk fun n => (c (4 * n) : ℚ)
noncomputable def gQ : PowerSeries ℚ := mk fun n => (c (4 * n + 1) : ℚ)
noncomputable def gU : PowerSeries ℚ := mk fun n => (c (4 * n + 2) : ℚ)
noncomputable def gP : PowerSeries ℚ := mk fun n => (c (4 * n + 3) : ℚ)

theorem coeff_XPG (G : PowerSeries ℚ) (g : ℕ → ℕ) (hG : G = mk fun n => (g n : ℚ)) (n : ℕ) :
    coeff (n + 1) (X * gP * G) = ∑ i ∈ range (n + 1), (c (4 * i + 3) : ℚ) * g (n - i) := by
  rw [mul_assoc, coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [gP, hG]

theorem eqA : gA = 1 + X * gP * gA := by
  ext n
  rcases n with _ | n
  · simp [gA, c_zero]
  · rw [map_add, coeff_XPG gA (fun n => c (4 * n)) rfl, coeff_one, if_neg (by omega), zero_add]
    simp only [gA, coeff_mk]
    rw [recA]; push_cast; rfl

theorem eqQ : gQ = X * gP * gQ + gA := by
  ext n
  rcases n with _ | n
  · simp [gQ, gA, c_zero, c_one]
  · rw [map_add, coeff_XPG gQ (fun n => c (4 * n + 1)) rfl]
    simp only [gA, gQ, coeff_mk]
    rw [recQ]; push_cast; rfl

theorem eqU : gU = X * gP * gU + gQ := by
  ext n
  rcases n with _ | n
  · simp only [gU, gQ, coeff_mk, map_add]
    rw [mul_assoc, coeff_zero_X_mul, zero_add, show 4 * 0 + 2 = 4 * 0 + 1 + 1 by rfl, recU 0]
    simp
  · rw [map_add, coeff_XPG gU (fun n => c (4 * n + 2)) rfl]
    simp only [gU, gQ, coeff_mk]
    rw [recU]; push_cast; rfl

theorem eqP : gP = X * gP * gP + gQ + gU := by
  ext n
  rcases n with _ | n
  · simp only [gU, gQ, gP, coeff_mk, map_add]
    rw [mul_assoc, coeff_zero_X_mul, zero_add, recP 0]
    simp
  · rw [map_add, map_add, coeff_XPG gP (fun n => c (4 * n + 3)) rfl]
    simp only [gU, gQ, gP, coeff_mk]
    rw [recP]; push_cast; rfl

theorem funeq : gA = 1 + X * gA ^ 4 + X * gA ^ 5 := by
  have h1 := eqA
  have h2 := eqQ
  have h3 := eqU
  have h4 := eqP
  -- (1 - X P) A = 1
  have t : (1 - X * gP) * gA = 1 := by linear_combination h1
  have hQ : gQ = gA ^ 2 := by linear_combination (-gQ) * t + gA * h2
  have hU : gU = gA ^ 3 := by linear_combination (-gU) * t + gA * h3 + gA * hQ
  have hP : gP = gA ^ 3 + gA ^ 4 := by linear_combination (-gP) * t + gA * h4 + gA * hQ + gA * hU
  linear_combination h1 + X * gA * hP



def pe (n : ℕ) : Fin n × Fin 4 ≃ Fin (4 * n) := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 4))

theorem pe_val {n : ℕ} (p : Fin n × Fin 4) : (pe n p : ℕ) = p.2 + 4 * p.1 := by
  simp [pe, finProdFinEquiv_apply_val]

theorem before_iff {n : ℕ} (p q : Fin n × Fin 4) : Before p q ↔ (pe n p : ℕ) < pe n q := by
  rw [pe_val, pe_val, Before, Fin.lt_def, Fin.lt_def, Fin.ext_iff]
  have := p.2.2; have := q.2.2
  constructor
  · rintro (h | ⟨h1, h2⟩) <;> omega
  · intro h
    rcases Nat.lt_trichotomy p.1.val q.1.val with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', by omega⟩
    · omega

def word {n : ℕ} (f : Fin n × Fin 4 ≃ Fin (4 * n)) : List ℕ :=
  List.ofFn fun j : Fin (4 * n) => (f ((pe n).symm j) : ℕ)

theorem word_getD {n : ℕ} (f : Fin n × Fin 4 ≃ Fin (4 * n)) (p : Fin n × Fin 4) :
    (word f).getD (pe n p) 0 = f p := by
  rw [word, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp

theorem word_len {n : ℕ} (f : Fin n × Fin 4 ≃ Fin (4 * n)) : (word f).length = 4 * n := by
  simp [word]

theorem pos_cover {n i : ℕ} (h : i < 4 * n) : ∃ p : Fin n × Fin 4, (pe n p : ℕ) = i :=
  ⟨(pe n).symm ⟨i, h⟩, by simp⟩

theorem good_iff {n : ℕ} (f : Fin n × Fin 4 ≃ Fin (4 * n)) :
    Good 0 (word f) ↔ FollowsDiamonds f ∧ Avoids231 f := by
  unfold Good Av Cn
  rw [word_len]
  constructor
  · rintro ⟨hav, hcn⟩
    refine ⟨fun k => ?_, fun p q r hpq hqr => ?_⟩
    · have hk := k.2
      have key : ∀ a b : Fin 4, rel (a + 4 * k) (b + 4 * k) → f (k, a) < f (k, b) := by
        intro a b hr
        have hab : (a : ℕ) < b := by unfold rel at hr; omega
        have := hcn (pe n (k, a)) (pe n (k, b)) (by rw [pe_val, pe_val]; exact Nat.add_lt_add_right hab _)
          (pe n (k, b)).2 (by rw [pe_val, pe_val, zero_add, zero_add]; exact hr)
        rw [word_getD, word_getD] at this
        exact this
      refine ⟨key 0 1 ?_, key 0 2 ?_, key 1 3 ?_, key 2 3 ?_⟩ <;> (unfold rel; simp; omega)
    · rw [before_iff] at hpq hqr
      have := hav _ _ _ hpq hqr (pe n r).2
      rwa [word_getD, word_getD, word_getD, Fin.lt_def, Fin.lt_def] at *
  · rintro ⟨hfd, h231⟩
    refine ⟨fun i j k hij hjk hk => ?_, fun i j hij hj hr => ?_⟩
    · obtain ⟨p, rfl⟩ := pos_cover (show i < 4 * n by omega)
      obtain ⟨q, rfl⟩ := pos_cover (show j < 4 * n by omega)
      obtain ⟨r, rfl⟩ := pos_cover hk
      rw [word_getD, word_getD, word_getD]
      have := h231 p q r ((before_iff p q).2 hij) ((before_iff q r).2 hjk)
      rwa [Fin.lt_def, Fin.lt_def] at this
    · obtain ⟨p, rfl⟩ := pos_cover (show i < 4 * n by omega)
      obtain ⟨q, rfl⟩ := pos_cover hj
      rw [word_getD, word_getD, ← Fin.lt_def]
      rw [zero_add, zero_add, pe_val, pe_val] at hr
      obtain ⟨⟨k, hk⟩, ⟨a, ha⟩⟩ := p
      obtain ⟨⟨k', hk'⟩, ⟨b, hb⟩⟩ := q
      simp only at hr
      have hkk : k' = k := by unfold rel at hr; omega
      subst hkk
      obtain ⟨h1, h2, h3, h4⟩ := hfd ⟨k', hk⟩
      unfold rel at hr
      have : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h2
      · exact h3
      · exact h4

theorem A260332_eq (n : ℕ) : A260332 n = c (4 * n) := by
  rw [A260332, Nat.card_eq_fintype_card, Fintype.card_subtype, c, cnt]
  refine card_bij (fun f _ => word f) ?_ ?_ ?_
  · intro f hf
    rw [mem_filter] at hf ⊢
    refine ⟨mem_PS.2 ⟨List.nodup_ofFn.2 (fun a b h => (pe n).symm.injective (f.injective (Fin.ext h))), fun x => ?_⟩,
      (good_iff f).2 hf.2⟩
    rw [word, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩; exact (f _).2
    · intro hx; exact ⟨pe n (f.symm ⟨x, hx⟩), by simp⟩
  · intro f _ g _ h
    ext p
    have := congrArg (fun w => w.getD (pe n p) 0) h
    simp only [word_getD] at this
    exact this
  · intro w hw
    rw [mem_filter] at hw
    obtain ⟨hnd, hmem⟩ := mem_PS.1 hw.1
    have hlen := len_PS hw.1
    let s : Fin (4 * n) → Fin (4 * n) := fun j => ⟨w[j.val]'(by omega),
      (hmem _).1 (List.getElem_mem _)⟩
    have hs : Function.Injective s := by
      intro a b h
      simp only [s, Fin.mk.injEq] at h
      exact Fin.ext ((hnd.getElem_inj_iff).1 h)
    let σ := Equiv.ofBijective s ⟨hs, Finite.injective_iff_surjective.1 hs⟩
    have hw' : word ((pe n).trans σ) = w := by
      apply List.ext_getElem (by rw [word_len, hlen])
      intro i h1 h2
      simp [word, σ, s]
      rfl
    refine ⟨(pe n).trans σ, ?_, hw'⟩
    rw [mem_filter]
    exact ⟨mem_univ _, (good_iff _).1 (hw' ▸ hw.2)⟩


end OMA.P_a378840_c2

open PowerSeries OMA.S_oeis_a378840_c2 OMA.P_a378840_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a378840_c2.main := by
  have hB : B260332 = gA := by
    ext n; simp [B260332, gA, A260332_eq]
  have fe : B260332 = 1 + X * B260332 ^ 4 + X * B260332 ^ 5 := hB ▸ funeq
  have h0 : coeff 0 B260332 = 1 := by simp [B260332, A260332_eq, c_zero]
  refine ⟨fe, ⟨h0, ?_⟩, ?_⟩
  · congr 1; linear_combination fe
  · intro A C hA hC0 hA'
    set B := B260332
    have hB := fe
    -- the merged proof of the parent (pull request 30543), with B the series of A260332
    have hC : constantCoeff C = 1 := by simpa using hC0
    set D := 1 + X * C ^ 4 * (1 + C) with hD
    have h1 : (C - D) * (C ^ 2 + C * D + D ^ 2) = 0 := by
      linear_combination hA.symm.trans hA'
    have h2 : C ^ 2 + C * D + D ^ 2 ≠ 0 := fun h => by
      have h' := congrArg constantCoeff h
      norm_num [hD, hC] at h'
    have hCeq : C = 1 + X * C ^ 4 * (1 + C) :=
      (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h2)).trans hD
    generalize hG : B ^ 3 + B ^ 2 * C + B * C ^ 2 + C ^ 3 + B ^ 4 + B ^ 3 * C +
      B ^ 2 * C ^ 2 + B * C ^ 3 + C ^ 4 = G
    have h3 : (B - C) * (1 - X * G) = 0 := by
      rw [← hG]
      linear_combination hB - hCeq
    have h4 : 1 - X * G ≠ 0 := fun h => by
      rw [← hG] at h
      simpa using congrArg constantCoeff h
    have hBC : B = C := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right h4)
    rw [hBC, hA]
