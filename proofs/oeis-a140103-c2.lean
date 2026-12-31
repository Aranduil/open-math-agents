import OMAStatements.S_oeis_a140103_c2
import Mathlib

open OMA.S_oeis_a140103_c2

namespace OMA.P_oeis_a140103_c2

inductive Lt where
  | a | b | c
  deriving DecidableEq

open Lt

def sub : Lt → List Lt
  | a => [a, b]
  | b => [a, c]
  | c => [a]

def word : ℕ → List Lt
  | 0 => [a]
  | r + 1 => (word r).flatMap sub

def rho : Lt → List Lt
  | a => [b, a]
  | b => [c, a]
  | c => [a]

def wt (f : Lt → ℕ) (w : List Lt) : ℕ := (w.map f).sum

lemma wt_append (f : Lt → ℕ) (u v : List Lt) : wt f (u ++ v) = wt f u + wt f v := by
  simp [wt]

lemma wt_cons (f : Lt → ℕ) (d : Lt) (u : List Lt) : wt f (d :: u) = f d + wt f u := by
  simp [wt]

lemma prefix_flatMap {u v : List Lt} (h : u <+: v) (g : Lt → List Lt) :
    u.flatMap g <+: v.flatMap g := by
  obtain ⟨t, rfl⟩ := h
  simp [List.flatMap_append]

lemma word_prefix_succ (r : ℕ) : word r <+: word (r+1) := by
  induction r with
  | zero => exact ⟨[b], rfl⟩
  | succ r ih => exact prefix_flatMap ih sub

lemma word_prefix {r s : ℕ} (h : r ≤ s) : word r <+: word s := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (word_prefix_succ _)

lemma word_head (r : ℕ) : ∃ rest, word r = a :: rest := by
  induction r with
  | zero => exact ⟨[], rfl⟩
  | succ r ih =>
    obtain ⟨rest, h⟩ := ih
    exact ⟨b :: rest.flatMap sub, by simp [word, h, sub]⟩

lemma length_flatMap_sub (w : List Lt) : w.length ≤ (w.flatMap sub).length := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (sub d).length := by cases d <;> simp [sub]
    omega

lemma length_word (r : ℕ) : r + 1 ≤ (word r).length := by
  induction r with
  | zero => simp [word]
  | succ r ih =>
    obtain ⟨rest, h⟩ := word_head r
    have h2 := length_flatMap_sub rest
    have e : word (r+1) = [a, b] ++ rest.flatMap sub := by
      simp [word, h, List.flatMap_cons, sub]
    rw [e, List.length_append]
    rw [h] at ih
    simp only [List.length_cons, List.length_nil] at ih ⊢
    omega

lemma a_flatMap_rho (w : List Lt) : a :: w.flatMap rho = w.flatMap sub ++ [a] := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases d <;> simp [rho, sub] <;> simpa using ih

lemma c_word_rho (s : ℕ) : (c :: word s).flatMap rho = word (s+1) ++ [a] := by
  simp only [List.flatMap_cons, rho, word]
  exact a_flatMap_rho _

def sigma (d : Lt) : List Lt := (rho d).flatMap sub

lemma c_word_sigma (s : ℕ) : (c :: word s).flatMap sigma = word (s+2) ++ [a, b] := by
  have : (c :: word s).flatMap sigma = ((c :: word s).flatMap rho).flatMap sub := by
    rw [List.flatMap_assoc]; rfl
  rw [this, c_word_rho]
  simp [List.flatMap_append, sub, word]

/-- prefix of `c` followed by the word -/
def pre (n : ℕ) : List Lt := (c :: word n).take n

lemma take_eq_of_prefix {u v : List Lt} (h : u <+: v) {i : ℕ} (hi : i ≤ u.length) :
    u.take i = v.take i := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hi]

lemma take_eq_pre (s i : ℕ) (hi : i ≤ (c :: word s).length) : (c :: word s).take i = pre i := by
  unfold pre
  rcases le_total s i with h | h
  · exact take_eq_of_prefix (List.cons_prefix_cons.2 ⟨rfl, word_prefix h⟩) hi
  · symm
    apply take_eq_of_prefix (List.cons_prefix_cons.2 ⟨rfl, word_prefix h⟩)
    have := length_word i
    simp; omega

lemma wt_ge (f : Lt → ℕ) (m : ℕ) (hf : ∀ d, m ≤ f d) (w : List Lt) : m * w.length ≤ wt f w := by
  induction w with
  | nil => simp [wt]
  | cons d w ih => rw [wt_cons]; simp only [List.length_cons]; have := hf d; nlinarith

lemma wt_pre_le (f : Lt → ℕ) (m : ℕ) (hf : ∀ d, m ≤ f d) {i j : ℕ} (hij : i ≤ j) :
    wt f (pre i) + m * (j - i) ≤ wt f (pre j) := by
  have hj : j ≤ (c :: word j).length := by have := length_word j; simp; omega
  rw [← take_eq_pre j i (by omega), ← take_eq_pre j j hj]
  have : (c :: word j).take j = (c :: word j).take i ++ ((c :: word j).drop i).take (j - i) := by
    rw [← List.take_add, Nat.add_sub_cancel' hij]
  rw [this, wt_append]
  have h2 := wt_ge f m hf (((c :: word j).drop i).take (j - i))
  have h3 : (((c :: word j).drop i).take (j - i)).length = j - i := by
    have := length_word j
    simp; omega
  rw [h3] at h2
  omega

lemma length_pre (n : ℕ) : (pre n).length = n := by
  have := length_word n
  simp [pre]; omega

def blk (d : ℕ) : List ℕ := List.replicate (d-2) 1 ++ [2]

lemma sum_take_blk (d k : ℕ) (hd : 2 ≤ d) (hk : k ≤ d - 1) :
    ((blk d).take k).sum = if k ≤ d - 2 then k else d := by
  unfold blk
  split_ifs with h
  · rw [List.take_append_of_le_length (by simpa using h)]
    simp [List.take_replicate, Nat.min_eq_left h]
  · have : k = d - 1 := by omega
    subst this
    rw [List.take_of_length_le (by simp; omega)]
    simp; omega

lemma sum_take_le (f : List ℕ) (j : ℕ) : (f.take j).sum ≤ f.sum := by
  have := congrArg List.sum (List.take_append_drop j f)
  rw [List.sum_append] at this
  omega

lemma length_blk (d : ℕ) (hd : 2 ≤ d) : (blk d).length = d - 1 := by
  simp [blk]; omega

lemma sum_flatMap_blk (e : List ℕ) (he : ∀ d ∈ e, 2 ≤ d) : (e.flatMap blk).sum = e.sum := by
  induction e with
  | nil => simp
  | cons d e ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons]
    rw [ih (fun x hx => he x (by simp [hx]))]
    have := he d (by simp)
    simp [blk]; omega

lemma part (e : List ℕ) (he : ∀ d ∈ e, 2 ≤ d) : ∀ z, 1 ≤ z → z ≤ e.sum + 1 →
    ((∃ j, j ≤ (e.flatMap blk).length ∧ z = 1 + ((e.flatMap blk).take j).sum) ↔
      ¬ ∃ i, 1 ≤ i ∧ i ≤ e.length ∧ z = (e.take i).sum) := by
  induction e using List.reverseRecOn with
  | nil =>
    intro z hz1 hz2
    simp at hz2 ⊢
    omega
  | append_singleton e d ih =>
    have he' : ∀ x ∈ e, 2 ≤ x := fun x hx => he x (by simp [hx])
    have hd : 2 ≤ d := he d (by simp)
    have hS := sum_flatMap_blk e he'
    intro z hz1 hz2
    simp only [List.flatMap_append, List.flatMap_singleton, List.length_append,
      List.sum_append, List.sum_singleton] at hz2 ⊢
    rw [length_blk d hd]
    -- take of appended lists
    have hL : ∀ j, ((e.flatMap blk ++ blk d).take j).sum =
        if j ≤ (e.flatMap blk).length then ((e.flatMap blk).take j).sum
        else e.sum + ((blk d).take (j - (e.flatMap blk).length)).sum := by
      intro j
      split_ifs with h
      · rw [List.take_append_of_le_length h]
      · rw [List.take_append, List.take_of_length_le (by omega), List.sum_append, hS]
    have hR : ∀ i, i ≤ e.length + 1 → ((e ++ [d]).take i).sum =
        if i ≤ e.length then (e.take i).sum else e.sum + d := by
      intro i hi
      split_ifs with h
      · rw [List.take_append_of_le_length h]
      · rw [List.take_of_length_le (by simp; omega)]; simp
    by_cases hz : z ≤ e.sum + 1
    · have ihz := ih he' z hz1 hz
      constructor
      · rintro ⟨j, hj, hjz⟩ ⟨i, hi1, hi2, hiz⟩
        rw [hR i (by simpa using hi2)] at hiz
        rw [hL j] at hjz
        split_ifs at hjz with h1
        · split_ifs at hiz with h2
          · exact ihz.1 ⟨j, h1, hjz⟩ ⟨i, hi1, h2, hiz⟩
          · omega
        · have := sum_take_blk d (j - (e.flatMap blk).length) hd (by omega)
          have h0 : 1 ≤ j - (e.flatMap blk).length := by omega
          split_ifs at this <;> omega
      · intro hn
        have : ¬ ∃ i, 1 ≤ i ∧ i ≤ e.length ∧ z = (e.take i).sum := by
          rintro ⟨i, hi1, hi2, hiz⟩
          exact hn ⟨i, hi1, by simp; omega, by rw [hR i (by omega), if_pos hi2]; exact hiz⟩
        obtain ⟨j, hj, hjz⟩ := ihz.2 this
        exact ⟨j, by omega, by rw [hL j, if_pos hj]; exact hjz⟩
    · push Not at hz
      have hRold : ∀ i, i ≤ e.length → (e.take i).sum ≤ e.sum := fun i _ => sum_take_le e i
      have hLold : ∀ j, ((e.flatMap blk).take j).sum ≤ e.sum := fun j => hS ▸ sum_take_le _ j
      constructor
      · rintro ⟨j, hj, hjz⟩ ⟨i, hi1, hi2, hiz⟩
        rw [hR i (by simpa using hi2)] at hiz
        rw [hL j] at hjz
        split_ifs at hjz with h1
        · have := hLold j; omega
        · split_ifs at hiz with h2
          · have := hRold i h2; omega
          · have := sum_take_blk d (j - (e.flatMap blk).length) hd (by omega)
            split_ifs at this <;> omega
      · intro hn
        have hzd : z ≠ e.sum + d := by
          intro h
          exact hn ⟨e.length + 1, by omega, by simp, by rw [hR _ le_rfl, if_neg (by omega)]; omega⟩
        by_cases hk : z - e.sum - 1 ≤ d - 2
        · refine ⟨(e.flatMap blk).length + (z - e.sum - 1), by omega, ?_⟩
          rw [hL, if_neg (by omega), Nat.add_sub_cancel_left,
            sum_take_blk d _ hd (by omega), if_pos hk]
          omega
        · refine ⟨(e.flatMap blk).length + (d - 1), le_rfl, ?_⟩
          rw [hL, if_neg (by omega), Nat.add_sub_cancel_left,
            sum_take_blk d _ hd le_rfl, if_neg (by omega)]
          omega


def lx : Lt → ℕ | a => 2 | b => 1 | c => 1
def ry : Lt → ℕ | a => 3 | b => 3 | c => 2
def mm : Lt → ℕ | a => 1 | b => 2 | c => 1
def pp : Lt → ℕ | a => 5 | b => 4 | c => 3

lemma map_flatMap_blk (l r : Lt → ℕ) (g : Lt → List Lt) (hg : ∀ d, (g d).map l = blk (r d))
    (w : List Lt) : (w.flatMap g).map l = (w.map r).flatMap blk := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [List.flatMap_cons, List.map_append, ih, hg]

lemma compl (l r : Lt → ℕ) (g : Lt → List Lt) (hg : ∀ d, (g d).map l = blk (r d))
    (hr : ∀ d, 2 ≤ r d) (hl : ∀ d, 1 ≤ l d) (hlc : l c = 1) (k : ℕ) (hk : 1 ≤ k)
    (hw : ∀ s, ∃ tl, (c :: word s).flatMap g = word (s + k) ++ tl) (z : ℕ) (hz : 1 ≤ z) :
    (∃ j, 1 ≤ j ∧ wt l (pre j) = z) ↔ ¬ ∃ i, 1 ≤ i ∧ wt r (pre i) = z := by
  obtain ⟨tl, htl⟩ := hw z
  set e := (c :: word z).map r with he_def
  have hf : e.flatMap blk = (word (z + k) ++ tl).map l := by
    rw [← htl, map_flatMap_blk l r g hg]
  have he : ∀ d ∈ e, 2 ≤ d := by
    intro d hd
    simp only [he_def, List.mem_map] at hd
    obtain ⟨x, _, rfl⟩ := hd
    exact hr x
  have hlenw := length_word z
  have hlenw2 := length_word (z + k)
  have hSe : 2 * (z + 2) ≤ e.sum := by
    have := wt_ge r 2 hr (c :: word z)
    simp only [wt, List.length_cons] at this
    rw [he_def]; omega
  have hP := part e he z hz (by omega)
  rw [hf] at hP
  have hR : ∀ i, i ≤ e.length → (e.take i).sum = wt r (pre i) := by
    intro i hi
    rw [he_def, ← List.map_take, take_eq_pre z i (by simpa [he_def] using hi)]
    rfl
  have hL : ∀ j, j ≤ (word (z + k)).length →
      1 + (((word (z + k) ++ tl).map l).take j).sum = wt l (pre (j+1)) := by
    intro j hj
    rw [← take_eq_pre (z + k) (j+1) (by simp; omega), ← List.map_take,
      List.take_append_of_le_length hj]
    simp [wt, hlc]
  have hlen_e : e.length = (word z).length + 1 := by simp [he_def]
  constructor
  · rintro ⟨j, hj1, hjz⟩ ⟨i, hi1, hiz⟩
    have hj := wt_ge l 1 hl (pre j)
    have hi := wt_ge r 2 hr (pre i)
    rw [length_pre] at hj hi
    refine hP.1 ⟨j - 1, by simp; omega, ?_⟩ ⟨i, hi1, by omega, ?_⟩
    · rw [hL (j-1) (by omega), Nat.sub_add_cancel hj1, hjz]
    · rw [hR i (by omega), hiz]
  · intro hn
    have : ¬ ∃ i, 1 ≤ i ∧ i ≤ e.length ∧ z = (e.take i).sum := by
      rintro ⟨i, hi1, hi2, hiz⟩
      exact hn ⟨i, hi1, by rw [← hR i hi2, hiz]⟩
    obtain ⟨j, hj, hjz⟩ := hP.2 this
    by_cases hjw : j ≤ (word (z + k)).length
    · exact ⟨j + 1, by omega, (hL j hjw).symm.trans hjz.symm⟩
    · exfalso
      have h1 := wt_ge l 1 hl ((word (z + k) ++ tl).take j)
      rw [List.length_take, Nat.min_eq_left (by simpa using hj)] at h1
      rw [← List.map_take] at hjz
      simp only [wt] at h1
      omega

def X (n : ℕ) : ℕ := wt lx (pre n)
def Y (n : ℕ) : ℕ := wt ry (pre n)
def M (n : ℕ) : ℕ := wt mm (pre n)
def P (n : ℕ) : ℕ := wt pp (pre n)

lemma wt_ry (w : List Lt) : wt ry w = wt lx w + wt mm w := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [wt_cons, wt_cons, wt_cons, ih]; cases d <;> simp [ry, lx, mm] <;> omega

lemma wt_pp (w : List Lt) : wt pp w = wt lx w + wt ry w := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [wt_cons, wt_cons, wt_cons, ih]; cases d <;> simp [ry, lx, pp] <;> omega

lemma Y_eq (n : ℕ) : Y n = X n + M n := wt_ry _
lemma P_eq (n : ℕ) : P n = X n + Y n := wt_pp _

lemma mono_of (f : Lt → ℕ) (hf : ∀ d, 1 ≤ f d) {i j : ℕ} (h : i < j) :
    wt f (pre i) < wt f (pre j) := by
  have := wt_pre_le f 1 hf h.le
  omega

lemma ge_of (f : Lt → ℕ) (m : ℕ) (hf : ∀ d, m ≤ f d) (n : ℕ) : m * n ≤ wt f (pre n) := by
  have := wt_ge f m hf (pre n)
  rwa [length_pre] at this

lemma hlx : ∀ d, 1 ≤ lx d := by intro d; cases d <;> simp [lx]
lemma hry : ∀ d, 2 ≤ ry d := by intro d; cases d <;> simp [ry]
lemma hmm : ∀ d, 1 ≤ mm d := by intro d; cases d <;> simp [mm]
lemma hpp : ∀ d, 3 ≤ pp d := by intro d; cases d <;> simp [pp]

lemma X_ge (n : ℕ) : n ≤ X n := by have := ge_of lx 1 hlx n; unfold X; omega
lemma M_ge (n : ℕ) : n ≤ M n := by have := ge_of mm 1 hmm n; unfold M; omega

lemma X_mono {i j : ℕ} (h : i < j) : X i < X j := mono_of lx hlx h
lemma Y_mono {i j : ℕ} (h : i < j) : Y i < Y j := mono_of ry (fun d => (hry d).trans' (by norm_num)) h
lemma M_mono {i j : ℕ} (h : i < j) : M i < M j := mono_of mm hmm h
lemma P_mono {i j : ℕ} (h : i < j) : P i < P j := mono_of pp (fun d => (hpp d).trans' (by norm_num)) h

lemma compl_XY (z : ℕ) (hz : 1 ≤ z) : (∃ j, 1 ≤ j ∧ X j = z) ↔ ¬ ∃ i, 1 ≤ i ∧ Y i = z :=
  compl lx ry rho (by intro d; cases d <;> rfl) hry hlx rfl 1 le_rfl
    (fun s => ⟨[a], c_word_rho s⟩) z hz

lemma compl_MP (z : ℕ) (hz : 1 ≤ z) : (∃ j, 1 ≤ j ∧ M j = z) ↔ ¬ ∃ i, 1 ≤ i ∧ P i = z :=
  compl mm pp sigma (by intro d; cases d <;> rfl) (fun d => (hpp d).trans' (by norm_num)) hmm rfl
    2 (by norm_num) (fun s => ⟨[a, b], c_word_sigma s⟩) z hz

lemma lt_mono_iff {f : ℕ → ℕ} (hf : ∀ i j, i < j → f i < f j) {i j : ℕ} (h : f i < f j) : i < j := by
  by_contra hc
  push Not at hc
  rcases hc.lt_or_eq with hc | hc
  · exact absurd (hf _ _ hc) (by omega)
  · subst hc; omega

lemma greedy_XY : Greedy X Y := by
  refine ⟨rfl, rfl, fun n hn => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · refine ⟨by have := X_ge n; omega, ?_⟩
    rintro ⟨i, hi0, hin, h | h⟩
    · exact absurd h (X_mono hin).ne
    · exact (compl_XY (X n) (by have := X_ge n; omega)).1 ⟨n, hn, rfl⟩ ⟨i, hi0, h⟩
  · rintro z ⟨hz0, hzu⟩
    by_contra hlt
    push Not at hlt
    apply hzu
    by_cases hx : ∃ j, 1 ≤ j ∧ X j = z
    · obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨j, hj, lt_mono_iff (fun _ _ h => X_mono h) hlt, Or.inl rfl⟩
    · have : ¬¬ ∃ i, 1 ≤ i ∧ Y i = z := fun h => hx ((compl_XY z hz0).2 h)
      push Not at this
      obtain ⟨i, hi, rfl⟩ := this
      refine ⟨i, hi, ?_, Or.inr rfl⟩
      by_contra hc
      push Not at hc
      have : Y n ≤ Y i := by
        rcases hc.lt_or_eq with h | h
        · exact (Y_mono h).le
        · rw [h]
      have := Y_eq n
      omega
  · have hM := M_ge n
    have hYX := Y_eq n
    refine ⟨by omega, ?_, ?_⟩
    · rintro ⟨i, hi0, hin, h | h⟩
      · exact (compl_XY (Y n) (by omega)).1 ⟨i, hi0, h⟩ ⟨n, hn, rfl⟩
      · exact absurd h (Y_mono hin).ne
    · rintro ⟨i, hi0, hin, h | h⟩
      · have : Y n - X n = M n := by omega
        rw [this, show Y i - X i = M i by have := Y_eq i; omega] at h
        exact absurd h (M_mono hin).ne
      · have : Y n - X n = M n := by omega
        rw [this, show Y i + X i = P i by have := P_eq i; omega] at h
        exact (compl_MP (M n) (by omega)).1 ⟨n, hn, rfl⟩ ⟨i, hi0, h⟩
  · rintro z ⟨hxz, hzu, hzb⟩
    by_contra hlt
    push Not at hlt
    apply hzb
    have hYX := Y_eq n
    have hd1 : 1 ≤ z - X n := by omega
    have hdM : z - X n < M n := by omega
    by_cases hm : ∃ j, 1 ≤ j ∧ M j = z - X n
    · obtain ⟨j, hj, hjz⟩ := hm
      refine ⟨j, hj, lt_mono_iff (fun _ _ h => M_mono h) (hjz ▸ hdM), Or.inl ?_⟩
      rw [← hjz]; have := Y_eq j; omega
    · have : ¬¬ ∃ i, 1 ≤ i ∧ P i = z - X n := fun h => hm ((compl_MP _ hd1).2 h)
      push Not at this
      obtain ⟨i, hi, hiz⟩ := this
      refine ⟨i, hi, ?_, Or.inr ?_⟩
      · by_contra hc
        push Not at hc
        have : P n ≤ P i := by
          rcases hc.lt_or_eq with h | h
          · exact (P_mono h).le
          · rw [h]
        have := P_eq n
        omega
      · rw [← hiz]; have := P_eq i; omega

lemma greedy_unique {x y x' y' : ℕ → ℕ} (h : Greedy x y) (h' : Greedy x' y') :
    x = x' ∧ y = y' := by
  have key : ∀ n, ∀ m ≤ n, x m = x' m ∧ y m = y' m := by
    intro n
    induction n with
    | zero => intro m hm; obtain rfl : m = 0 := by omega
              exact ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm⟩
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_ge m (n+1) with hlt | hge
      · exact ih m (by omega)
      · obtain rfl : m = n + 1 := by omega
        have hU : ∀ z, Used x y (n+1) z ↔ Used x' y' (n+1) z := by
          intro z
          constructor
          · rintro ⟨i, hi0, hin, hh⟩
            obtain ⟨e1, e2⟩ := ih i (by omega)
            exact ⟨i, hi0, hin, by rw [← e1, ← e2]; exact hh⟩
          · rintro ⟨i, hi0, hin, hh⟩
            obtain ⟨e1, e2⟩ := ih i (by omega)
            exact ⟨i, hi0, hin, by rw [e1, e2]; exact hh⟩
        have hB : ∀ z, Blocked x y (n+1) z ↔ Blocked x' y' (n+1) z := by
          intro z
          constructor
          · rintro ⟨i, hi0, hin, hh⟩
            obtain ⟨e1, e2⟩ := ih i (by omega)
            exact ⟨i, hi0, hin, by rw [← e1, ← e2]; exact hh⟩
          · rintro ⟨i, hi0, hin, hh⟩
            obtain ⟨e1, e2⟩ := ih i (by omega)
            exact ⟨i, hi0, hin, by rw [e1, e2]; exact hh⟩
        obtain ⟨hx1, hy1⟩ := h.2.2 (n+1) (by omega)
        obtain ⟨hx2, hy2⟩ := h'.2.2 (n+1) (by omega)
        have ex : x (n+1) = x' (n+1) := by
          apply hx1.unique
          simpa only [hU] using hx2
        refine ⟨ex, hy1.unique ?_⟩
        simpa only [ex, hU, hB] using hy2
  exact ⟨funext fun n => (key n n le_rfl).1, funext fun n => (key n n le_rfl).2⟩

lemma exists_unique_greedy : ∃! p : (ℕ → ℕ) × (ℕ → ℕ), Greedy p.1 p.2 :=
  ⟨(X, Y), greedy_XY, fun p hp => by
    obtain ⟨h1, h2⟩ := greedy_unique hp greedy_XY
    exact Prod.ext h1 h2⟩


def ia : Lt → ℕ | a => 1 | b => 0 | c => 0
def ib : Lt → ℕ | a => 0 | b => 1 | c => 0

def sub2 (d : Lt) : List Lt := (sub d).flatMap sub

lemma word_add_two (s : ℕ) : word (s+2) = (word s).flatMap sub2 := by
  show ((word s).flatMap sub).flatMap sub = _
  rw [List.flatMap_assoc]; rfl

lemma decomp (w : List Lt) : ∀ L, L ≤ (w.flatMap sub2).length → ∃ k ≤ w.length, ∃ tl : List Lt,
    tl.length ≤ 3 ∧ (w.flatMap sub2).take L = (w.take k).flatMap sub2 ++ tl := by
  induction w with
  | nil => intro L _; exact ⟨0, le_rfl, [], by simp, by simp⟩
  | cons d w ih =>
    intro L hL
    rw [List.flatMap_cons] at hL ⊢
    have hd : (sub2 d).length ≤ 4 := by cases d <;> simp [sub2, sub]
    by_cases hLd : L < (sub2 d).length
    · refine ⟨0, by simp, (sub2 d).take L, by simp; omega, ?_⟩
      rw [List.take_append_of_le_length hLd.le]
      simp
    · push Not at hLd
      obtain ⟨k, hk, tl, htl, he⟩ := ih (L - (sub2 d).length) (by
        rw [List.length_append] at hL; omega)
      refine ⟨k + 1, by simp; omega, tl, htl, ?_⟩
      rw [List.take_append, List.take_of_length_le hLd, he]
      simp

lemma sub2_counts (w : List Lt) :
    wt ia (w.flatMap sub2) = w.length + wt ia w + wt ib w ∧
    wt ib (w.flatMap sub2) = w.length ∧
    (w.flatMap sub2).length = 2 * w.length + 2 * wt ia w + wt ib w := by
  induction w with
  | nil => simp [wt]
  | cons d w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.flatMap_cons, wt_append, wt_cons, List.length_append, List.length_cons]
    rw [h1, h2, h3]
    cases d <;> simp [sub2, sub, wt, ia, ib] <;> omega

lemma length_flatMap_sub2 (w : List Lt) : 2 * w.length ≤ (w.flatMap sub2).length := by
  have := (sub2_counts w).2.2
  omega

lemma wt_ind_le (f : Lt → ℕ) (hf : ∀ d, f d ≤ 1) (w : List Lt) : wt f w ≤ w.length := by
  induction w with
  | nil => simp [wt]
  | cons d w ih => rw [wt_cons]; have := hf d; simp; omega

lemma hia : ∀ d, ia d ≤ 1 := by intro d; cases d <;> simp [ia]
lemma hib : ∀ d, ib d ≤ 1 := by intro d; cases d <;> simp [ib]

lemma triv_bound (f : Lt → ℕ) (hf : ∀ d, f d ≤ 1) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (w : List Lt) : |(wt f w : ℝ) - u * w.length| ≤ w.length := by
  have h1 : (wt f w : ℝ) ≤ w.length := by exact_mod_cast wt_ind_le f hf w
  have h2 : (0 : ℝ) ≤ wt f w := by positivity
  rw [abs_le]
  constructor <;> nlinarith

section freq

variable (u v : ℝ) (hu1 : 1/2 < u) (hu2 : u < 5/9) (hv : v = u^2)
  (e1 : u + v + u * v = 1) (e2 : v * (2 + 2*u + v) = 1)
include hu1 hu2 hv e1 e2

lemma word_bound : ∀ L s, L ≤ (word s).length →
    |(wt ia ((word s).take L) : ℝ) - u * L| ≤ 64 ∧
    |(wt ib ((word s).take L) : ℝ) - v * L| ≤ 64 := by
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv1 : v < 25/81 := by rw [hv]; nlinarith
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro s hs
  have tb : ∀ w : List Lt, w.length ≤ 3 →
      |(wt ia w : ℝ) - u * w.length| ≤ 3 ∧ |(wt ib w : ℝ) - v * w.length| ≤ 3 := by
    intro w hw
    have hw' : (w.length : ℝ) ≤ 3 := by exact_mod_cast hw
    exact ⟨(triv_bound ia hia u (by linarith) (by linarith) w).trans hw',
      (triv_bound ib hib v hv0.le (by linarith) w).trans hw'⟩
  rcases s with _ | _ | s
  · have : ((word 0).take L).length ≤ 3 := by simp [word]
    have h := tb _ this
    rw [List.length_take, Nat.min_eq_left hs] at h
    exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩
  · have : ((word 1).take L).length ≤ 3 := by simp [word, sub]
    have h := tb _ this
    rw [List.length_take, Nat.min_eq_left hs] at h
    exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩
  · rw [word_add_two] at hs ⊢
    obtain ⟨k, hk, tl, htl, he⟩ := decomp (word s) L hs
    have hlen := congrArg List.length he
    rw [he]
    rw [List.length_take, Nat.min_eq_left hs, List.length_append] at hlen
    have h2k := length_flatMap_sub2 ((word s).take k)
    have hklen : ((word s).take k).length = k := by simp; omega
    rcases Nat.eq_zero_or_pos L with hL0 | hL0
    · subst hL0
      have : k = 0 := by omega
      subst this
      have : tl = [] := by rw [hklen] at h2k; apply List.eq_nil_of_length_eq_zero; simp at hlen; omega
      subst this
      simp [wt]
    obtain ⟨IE, IF⟩ := ih k (by omega) s hk
    obtain ⟨c1, c2, c3⟩ := sub2_counts ((word s).take k)
    rw [hklen] at c1 c2 c3
    obtain ⟨TE, TF⟩ := tb tl htl
    set A := wt ia ((word s).take k)
    set B := wt ib ((word s).take k)
    have hLeq : (L : ℝ) = (2 * k + 2 * A + B : ℕ) + tl.length := by
      rw [← c3]; exact_mod_cast hlen
    simp only [wt_append, Nat.cast_add, c1, c2] at *
    push_cast at hLeq ⊢
    set E := (A : ℝ) - u * k
    set F := (B : ℝ) - v * k
    have hE : (k : ℝ) + A + B - u * (2 * k + 2 * A + B) = (1 - 2*u) * E + (1 - u) * F := by
      simp only [E, F]; rw [hv] at e1 ⊢; linear_combination (-(k:ℝ)) * e1
    have hF : (k : ℝ) - v * (2 * k + 2 * A + B) = -v * (2 * E + F) := by
      simp only [E, F]; linear_combination (-(k:ℝ)) * e2
    rw [abs_le] at IE IF TE TF
    constructor
    · rw [abs_le]
      have key : (↑k + ↑A + ↑B + ↑(wt ia tl)) - u * L =
          ((1 - 2*u) * E + (1 - u) * F) + (↑(wt ia tl) - u * tl.length) := by
        rw [hLeq, ← hE]; ring
      rw [key]
      constructor <;> nlinarith
    · rw [abs_le]
      have key : (↑k + ↑(wt ib tl)) - v * L =
          (-v * (2 * E + F)) + (↑(wt ib tl) - v * tl.length) := by
        rw [hLeq, ← hF]; ring
      rw [key]
      constructor <;> nlinarith

end freq


open Filter Topology

lemma wt_lx (w : List Lt) : wt lx w = w.length + wt ia w := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [wt_cons, wt_cons, ih]; cases d <;> simp [lx, ia] <;> omega
lemma wt_ry' (w : List Lt) : wt ry w = 2 * w.length + wt ia w + wt ib w := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [wt_cons, wt_cons, wt_cons, ih]; cases d <;> simp [ry, ia, ib] <;> omega
lemma wt_mm (w : List Lt) : wt mm w = w.length + wt ib w := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [wt_cons, wt_cons, ih]; cases d <;> simp [mm, ib] <;> omega
lemma wt_pp' (w : List Lt) : wt pp w = 3 * w.length + 2 * wt ia w + wt ib w := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [wt_cons, wt_cons, wt_cons, ih]; cases d <;> simp [pp, ia, ib] <;> omega

lemma root_bounds (t : ℝ) (h1 : 1 < t) (h3 : t^3 = t^2 + t + 1) : 9/5 < t ∧ t < 2 := by
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by positivity : (0:ℝ) ≤ t^2 + 4/5*t + 11/25)]
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by positivity : (0:ℝ) ≤ t^2 + t + 1)]

lemma pre_bound (t : ℝ) (h1 : 1 < t) (h3 : t^3 = t^2 + t + 1) (n : ℕ) :
    |(wt ia (pre n) : ℝ) - t⁻¹ * n| ≤ 65 ∧ |(wt ib (pre n) : ℝ) - (t⁻¹)^2 * n| ≤ 65 := by
  obtain ⟨hb1, hb2⟩ := root_bounds t h1 h3
  have ht0 : 0 < t := by linarith
  set u := t⁻¹ with hu
  have hu1 : 1/2 < u := by rw [hu]; rw [lt_inv_comm₀ (by norm_num) ht0]; linarith
  have hu2 : u < 5/9 := by rw [hu]; rw [inv_lt_comm₀ ht0 (by norm_num)]; linarith
  have htu : t * u = 1 := by rw [hu]; field_simp
  have e1 : u + u^2 + u * u^2 = 1 := by
    have : (t * u)^3 = 1 := by rw [htu]; norm_num
    nlinarith [this, htu]
  have e2 : u^2 * (2 + 2*u + u^2) = 1 := by
    have h4 : t^4 = 2*t^2 + 2*t + 1 := by nlinarith [h3]
    have : t^4 * (u^2 * (2 + 2*u + u^2)) = t^4 * 1 := by
      have ex : t^4 * (u^2 * (2 + 2*u + u^2)) = 2*t^2*(t*u)^2 + 2*t*(t*u)^3 + (t*u)^4 := by ring
      rw [ex, htu]; linarith
    exact mul_left_cancel₀ (by positivity) this
  rcases n with _ | k
  · simp [pre, wt]
  · have hk : k ≤ (word (k+1)).length := by have := length_word (k+1); omega
    obtain ⟨E, F⟩ := word_bound u (u^2) hu1 hu2 rfl e1 e2 k (k+1) hk
    have hp : pre (k+1) = c :: (word (k+1)).take k := by simp [pre]
    rw [hp, wt_cons, wt_cons]
    simp only [ia, ib, zero_add, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at E F ⊢
    rw [abs_le]
    have hv1 : u^2 < 1 := by nlinarith
    constructor <;> constructor <;> nlinarith

lemma lim_of_bound (f : ℕ → ℝ) (α C : ℝ) (h : ∀ n, |f n - α * ((n:ℝ) + 1)| ≤ C) :
    Tendsto (fun n => f n / ((n:ℝ) + 1)) atTop (𝓝 α) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => C * (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, show f n / ((n:ℝ) + 1) - α = (f n - α * ((n:ℝ) + 1)) / ((n:ℝ)+1) by
    field_simp, abs_div, abs_of_pos hn, mul_one_div]
  exact div_le_div_of_nonneg_right (h n) hn.le

lemma ratios_XY (t : ℝ) (h1 : 1 < t) (h3 : t^3 = t^2 + t + 1) :
    Tendsto (fun n => (Y (n+1) : ℝ) / X (n+1)) atTop (𝓝 t) ∧
    Tendsto (fun n => ((Y (n+1) : ℝ) + X (n+1)) / ((Y (n+1) : ℝ) - X (n+1))) atTop (𝓝 (t^2)) := by
  have ht0 : 0 < t := by linarith
  set u := t⁻¹ with hu
  have htu : t * u = 1 := by rw [hu]; field_simp
  have hu0 : 0 < u := by positivity
  have hb := pre_bound t h1 h3
  have cast1 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = (n:ℝ) + 1 := by intro n; push_cast; ring
  have hX : Tendsto (fun n => (X (n+1) : ℝ) / ((n:ℝ) + 1)) atTop (𝓝 (1 + u)) := by
    refine lim_of_bound _ _ 65 (fun n => ?_)
    have := (hb (n+1)).1
    rw [X, wt_lx, length_pre]; push_cast at this ⊢
    convert this using 2; ring
  have hY : Tendsto (fun n => (Y (n+1) : ℝ) / ((n:ℝ) + 1)) atTop (𝓝 (2 + u + u^2)) := by
    refine lim_of_bound _ _ 130 (fun n => ?_)
    obtain ⟨h1', h2'⟩ := hb (n+1)
    rw [Y, wt_ry', length_pre]; push_cast at h1' h2' ⊢
    calc _ = |((wt ia (pre (n+1)) : ℝ) - u * ((n:ℝ) + 1)) +
          ((wt ib (pre (n+1)) : ℝ) - u^2 * ((n:ℝ) + 1))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hM : Tendsto (fun n => (M (n+1) : ℝ) / ((n:ℝ) + 1)) atTop (𝓝 (1 + u^2)) := by
    refine lim_of_bound _ _ 65 (fun n => ?_)
    have := (hb (n+1)).2
    rw [M, wt_mm, length_pre]; push_cast at this ⊢
    convert this using 2; ring
  have hP : Tendsto (fun n => (P (n+1) : ℝ) / ((n:ℝ) + 1)) atTop (𝓝 (3 + 2*u + u^2)) := by
    refine lim_of_bound _ _ 195 (fun n => ?_)
    obtain ⟨h1', h2'⟩ := hb (n+1)
    rw [P, wt_pp', length_pre]; push_cast at h1' h2' ⊢
    calc _ = |2 * ((wt ia (pre (n+1)) : ℝ) - u * ((n:ℝ) + 1)) +
          ((wt ib (pre (n+1)) : ℝ) - u^2 * ((n:ℝ) + 1))| := by congr 1; ring
      _ ≤ |2 * ((wt ia (pre (n+1)) : ℝ) - u * ((n:ℝ) + 1))| +
          |((wt ib (pre (n+1)) : ℝ) - u^2 * ((n:ℝ) + 1))| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; norm_num; linarith
  have e1 : 1 + u + u^2 = t := by
    have : t^2 * (1 + u + u^2) = t^2 * t := by
      have : t^2 * (1 + u + u^2) = t^2 + t * (t * u) + (t*u)^2 := by ring
      rw [this, htu]; nlinarith
    exact mul_left_cancel₀ (by positivity) this
  have e2 : 2 + 2*u + u^2 = t^2 := by
    have h4 : t^4 = 2*t^2 + 2*t + 1 := by nlinarith [h3]
    have : t^2 * (2 + 2*u + u^2) = t^2 * t^2 := by
      have : t^2 * (2 + 2*u + u^2) = 2*t^2 + 2 * t * (t * u) + (t*u)^2 := by ring
      rw [this, htu]; nlinarith
    exact mul_left_cancel₀ (by positivity) this
  constructor
  · have := hY.div hX (by positivity)
    have hv : (2 + u + u^2) / (1 + u) = t := by
      rw [div_eq_iff (by positivity)]; nlinarith
    rw [hv] at this
    refine this.congr (fun n => ?_)
    exact div_div_div_cancel_right₀ (by positivity) _ _
  · have := hP.div hM (by positivity)
    have hv : (3 + 2*u + u^2) / (1 + u^2) = t^2 := by
      rw [div_eq_iff (by positivity)]
      have : t^2 * u^2 = 1 := by rw [← mul_pow, htu]; norm_num
      nlinarith
    rw [hv] at this
    refine this.congr (fun n => ?_)
    show (P (n+1) : ℝ) / ((n:ℝ) + 1) / ((M (n+1) : ℝ) / ((n:ℝ) + 1)) = _
    rw [div_div_div_cancel_right₀ (by positivity)]
    congr 1
    · rw [P_eq]; push_cast; ring
    · rw [Y_eq]; push_cast; ring

lemma exists_root : ∃ t : ℝ, 1 < t ∧ t^3 = t^2 + t + 1 := by
  have hc : ContinuousOn (fun t : ℝ => t^3 - t^2 - t - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hc
    (show (0:ℝ) ∈ Set.Icc ((1:ℝ)^3 - 1^2 - 1 - 1) (2^3 - 2^2 - 2 - 1) by norm_num)
  refine ⟨t, ?_, by simp only at hft; linarith⟩
  rcases ht.1.lt_or_eq with h | h
  · exact h
  · subst h; norm_num at hft

theorem final_thm :
    (∃ t : ℝ, 1 < t ∧ t^3 = t^2 + t + 1) ∧
    (∃! p : (ℕ → ℕ) × (ℕ → ℕ), Greedy p.1 p.2) ∧
    ∀ x y, Greedy x y → ∀ t : ℝ, 1 < t → t^3 = t^2 + t + 1 → Ratios x y t := by
  refine ⟨exists_root, exists_unique_greedy, fun x y h t h1 h3 => ?_⟩
  obtain ⟨rfl, rfl⟩ := greedy_unique h greedy_XY
  exact ratios_XY t h1 h3

end OMA.P_oeis_a140103_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a140103_c2.main :=
  OMA.P_oeis_a140103_c2.final_thm
