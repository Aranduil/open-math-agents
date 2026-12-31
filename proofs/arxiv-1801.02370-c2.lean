import OMAStatements.S_arxiv_1801_02370_c2
import Mathlib

namespace OMA.P_arxiv_1801_02370_c2
open OMA.S_arxiv_1801_02370_c2

open SimpleGraph

lemma dist_eq_of_pot {W : Type} [Nonempty W] (G : SimpleGraph W) (δ : W → W → ℕ)
    (h0 : ∀ v, δ v v = 0) (h0' : ∀ u v, δ u v = 0 → u = v)
    (h1 : ∀ a b v, G.Adj a b → δ a v ≤ δ b v + 1)
    (h2 : ∀ u v, 0 < δ u v → ∃ w, G.Adj u w ∧ δ w v < δ u v) :
    G.Connected ∧ ∀ u v, G.dist u v = δ u v := by
  have hw : ∀ N u v, δ u v ≤ N → ∃ p : G.Walk u v, p.length ≤ δ u v := by
    intro N
    induction N with
    | zero =>
      intro u v h
      obtain rfl := h0' u v (by omega)
      exact ⟨Walk.nil, by simp⟩
    | succ N ih =>
      intro u v h
      rcases Nat.eq_zero_or_pos (δ u v) with h' | h'
      · obtain rfl := h0' u v h'
        exact ⟨Walk.nil, by simp⟩
      · obtain ⟨w, hw, hlt⟩ := h2 u v h'
        obtain ⟨p, hp⟩ := ih w v (by omega)
        exact ⟨Walk.cons hw p, by simp; omega⟩
  have hl : ∀ u v (p : G.Walk u v), δ u v ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp [h0]
    | @cons a b c h p ih => simp; have := h1 a b c h; omega
  have hr : ∀ u v, G.Reachable u v := fun u v => by
    obtain ⟨p, -⟩ := hw _ u v le_rfl
    exact ⟨p⟩
  have hc : G.Connected := ⟨hr⟩
  refine ⟨hc, fun u v => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hw _ u v le_rfl
    exact (dist_le p).trans hp
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    rw [← hp]; exact hl u v p

section spider
variable {k : ℕ} (len : Fin k → ℕ)

abbrev SV := Option (Σ b : Fin k, Fin (len b))

def spAdj : SV len → SV len → Prop
  | none, none => False
  | none, some p => p.2.val = 0
  | some p, none => p.2.val = 0
  | some p, some q => p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)

def spider : SimpleGraph (SV len) where
  Adj := spAdj len
  symm := ⟨fun a b h => by
    rcases a with _ | p <;> rcases b with _ | q <;> simp_all [spAdj]
    omega⟩
  loopless := ⟨fun a h => by
    rcases a with _ | p <;> simp_all [spAdj]⟩

variable {len}

def hgt : SV len → ℕ
  | none => 0
  | some p => p.2.val + 1

def br : SV len → Option (Fin k)
  | none => none
  | some p => some p.1

def sδ : SV len → SV len → ℕ
  | none, v => hgt v
  | some p, none => p.2.val + 1
  | some p, some q =>
      if p.1 = q.1 then (p.2.val - q.2.val) + (q.2.val - p.2.val) else p.2.val + q.2.val + 2

lemma spider_dist_aux :
    (spider len).Connected ∧ ∀ u v, (spider len).dist u v = sδ u v := by
  apply dist_eq_of_pot
  · intro v; rcases v with _ | p <;> simp [sδ, hgt]
  · intro u v h
    rcases u with _ | ⟨b, x⟩ <;> rcases v with _ | ⟨b', y⟩ <;> simp [sδ, hgt] at h ⊢
    by_cases hb : b = b'
    · subst hb; simp at h ⊢; exact Fin.ext (by omega)
    · simp [hb] at h
  · intro a c v h
    rcases a with _ | ⟨b, x⟩ <;> rcases c with _ | ⟨b', y⟩ <;>
      rcases v with _ | ⟨b'', z⟩ <;> simp [spider, spAdj, sδ, hgt] at h ⊢ <;>
      first | omega | (obtain ⟨rfl, h⟩ := h; split_ifs <;> omega) | (split_ifs <;> omega)
  · intro u v h
    rcases u with _ | ⟨b, x⟩ <;> rcases v with _ | ⟨b', y⟩
    · simp [sδ, hgt] at h
    all_goals try have hx := x.isLt
    all_goals try have hy := y.isLt
    · exact ⟨some ⟨b', ⟨0, by omega⟩⟩, by simp [spider, spAdj], by simp [sδ, hgt]⟩
    · rcases Nat.eq_zero_or_pos x.val with hx | hx
      · exact ⟨none, by simp [spider, spAdj, hx], by simp [sδ, hgt]⟩
      · exact ⟨some ⟨b, ⟨x.val - 1, by omega⟩⟩, by simp [spider, spAdj]; omega,
          by simp [sδ, hgt]; omega⟩
    · by_cases hb : b = b'
      · subst hb
        simp [sδ] at h
        rcases lt_or_gt_of_ne (show x.val ≠ y.val by omega) with hxy | hxy
        · exact ⟨some ⟨b, ⟨x.val + 1, by omega⟩⟩, by simp [spider, spAdj],
            by simp [sδ]; omega⟩
        · exact ⟨some ⟨b, ⟨x.val - 1, by omega⟩⟩, by simp [spider, spAdj]; omega,
            by simp [sδ]; omega⟩
      · rcases Nat.eq_zero_or_pos x.val with hx | hx
        · exact ⟨none, by simp [spider, spAdj, hx], by simp [sδ, hgt, hb, hx]⟩
        · exact ⟨some ⟨b, ⟨x.val - 1, by omega⟩⟩, by simp [spider, spAdj]; omega,
            by simp [sδ, hb]; omega⟩

end spider

section spider2
variable {k : ℕ} {len : Fin k → ℕ}

def pos (len : Fin k → ℕ) (b : Fin k) (x : ℕ) : SV len :=
  if h : x = 0 then none else if h' : x - 1 < len b then some ⟨b, ⟨x - 1, h'⟩⟩ else none

lemma spider_connected : (spider len).Connected := spider_dist_aux.1

lemma sdist (u v : SV len) : (spider len).dist u v = sδ u v := spider_dist_aux.2 u v

lemma dist_pos_off (c : SV len) (b : Fin k) (x : ℕ) (hx : x ≤ len b)
    (hc : x = 0 ∨ br c ≠ some b) :
    (spider len).dist c (pos len b x) = hgt c + x := by
  rw [sdist]; unfold pos
  rcases c with _ | ⟨b', y⟩
  · split_ifs <;> simp [sδ, hgt] <;> omega
  · have hy := y.isLt
    split_ifs with h1 h2
    · subst h1; simp [sδ, hgt]
    · simp [br] at hc
      rcases hc with hc | hc
      · omega
      · simp [sδ, hgt, hc]; omega
    · omega

lemma dist_pos_pos (b b' : Fin k) (x y : ℕ) (hx : x ≤ len b) (hy : y ≤ len b') (hb : b ≠ b') :
    (spider len).dist (pos len b x) (pos len b' y) = x + y := by
  rw [sdist]; unfold pos
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp [sδ, hgt, hb] <;> omega

lemma pos_zero (b b' : Fin k) : pos len b 0 = pos len b' 0 := by simp [pos]

lemma hgt_pos (b : Fin k) (x : ℕ) (hx : x ≤ len b) : hgt (pos len b x) = x := by
  unfold pos; split_ifs <;> simp [hgt] <;> omega

lemma pos_step (b : Fin k) (x y : ℕ) (hx : x ≤ len b) (hy : y ≤ len b) (h1 : x ≤ y + 1)
    (h2 : y ≤ x + 1) :
    pos len b y = pos len b x ∨ (spider len).Adj (pos len b x) (pos len b y) := by
  by_cases hxy : x = y
  · left; rw [hxy]
  right
  unfold pos
  split_ifs <;> simp [spider, spAdj] <;> omega

lemma avoid (P : ℕ → SV len) (a b : ℕ) (E : Finset (Fin k)) (h : (b - a) + E.card < k) :
    ∃ c : Fin k, c ∉ E ∧ ∀ n, a ≤ n → n < b → br (P n) ≠ some c := by
  classical
  set I := (Finset.Ico a b).image (fun n => br (P n))
  set T := (Finset.univ.filter (fun c : Fin k => some c ∈ I)) ∪ E
  have h1 : (Finset.univ.filter (fun c : Fin k => some c ∈ I)).card ≤ I.card := by
    apply Finset.card_le_card_of_injOn some
    · intro c hc; simpa using hc
    · intro x _ y _ hxy; simpa using hxy
  have h2 : I.card ≤ b - a := by
    calc I.card ≤ (Finset.Ico a b).card := Finset.card_image_le
      _ = b - a := Nat.card_Ico a b
  have h3 : T.card < (Finset.univ : Finset (Fin k)).card := by
    calc T.card ≤ _ := Finset.card_union_le _ _
      _ < k := by omega
      _ = _ := by simp
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  refine ⟨c, fun h => hc (Finset.mem_union_right _ h), fun n h1 h2 h => hc ?_⟩
  apply Finset.mem_union_left
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_image, Finset.mem_Ico]
  exact ⟨n, ⟨h1, h2⟩, h⟩

end spider2

section process
variable {k : ℕ} (len : Fin k → ℕ) (s : ℕ) (c₁ c₂ : SV len) (f : List Bool → SV len)

def xstep (s p hn ho x : ℕ) : ℕ :=
  if p < 2 * s then (if hn ≤ ho then x - 1 else x) else if p < 5 * s then x - 1 else x + 1

def st : ℕ → List Bool × ℕ × SV len
  | 0 => ([], 3 * s, c₁)
  | n + 1 =>
    let S := st n
    let p' := if n = 0 then c₂ else f S.1
    let x' := xstep s (n % (8 * s)) (hgt p') (hgt S.2.2) S.2.1
    (S.1 ++ [decide (hgt p' + x' ≤ hgt S.2.2 + S.2.1)], x', p')

abbrev XX (n : ℕ) : ℕ := (st len s c₁ c₂ f n).2.1
abbrev PP (n : ℕ) : SV len := (st len s c₁ c₂ f n).2.2
abbrev LL (n : ℕ) : List Bool := (st len s c₁ c₂ f n).1

lemma PP_zero : PP len s c₁ c₂ f 0 = c₁ := rfl
lemma XX_zero : XX len s c₁ c₂ f 0 = 3 * s := rfl
lemma LL_zero : LL len s c₁ c₂ f 0 = [] := rfl

lemma PP_succ (n : ℕ) :
    PP len s c₁ c₂ f (n + 1) = if n = 0 then c₂ else f (LL len s c₁ c₂ f n) := rfl

lemma XX_succ (n : ℕ) : XX len s c₁ c₂ f (n + 1) =
    xstep s (n % (8 * s)) (hgt (PP len s c₁ c₂ f (n + 1))) (hgt (PP len s c₁ c₂ f n))
      (XX len s c₁ c₂ f n) := rfl

lemma LL_succ (n : ℕ) : LL len s c₁ c₂ f (n + 1) = LL len s c₁ c₂ f n ++
    [decide (hgt (PP len s c₁ c₂ f (n + 1)) + XX len s c₁ c₂ f (n + 1) ≤
      hgt (PP len s c₁ c₂ f n) + XX len s c₁ c₂ f n)] := rfl

lemma mod_succ' (M n : ℕ) (hM : 1 < M) :
    (n + 1) % M = if n % M + 1 = M then 0 else n % M + 1 := by
  have h1 : 1 % M = 1 := Nat.mod_eq_of_lt hM
  rw [Nat.add_mod, h1]
  have := Nat.mod_lt n (by omega : 0 < M)
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma XX_diff (n : ℕ) : XX len s c₁ c₂ f (n + 1) ≤ XX len s c₁ c₂ f n + 1 ∧
    XX len s c₁ c₂ f n ≤ XX len s c₁ c₂ f (n + 1) + 1 := by
  rw [XX_succ]; unfold xstep; split_ifs <;> omega

lemma XX_inv (hs : 1 ≤ s) (n : ℕ) :
    (n % (8 * s) ≤ 2 * s → 3 * s ≤ XX len s c₁ c₂ f n + n % (8 * s) ∧
        XX len s c₁ c₂ f n ≤ 3 * s) ∧
    (2 * s ≤ n % (8 * s) → n % (8 * s) ≤ 5 * s → XX len s c₁ c₂ f n + n % (8 * s) ≤ 5 * s) ∧
    (5 * s ≤ n % (8 * s) → XX len s c₁ c₂ f n + 5 * s = n % (8 * s)) := by
  induction n with
  | zero => simp [XX_zero]; omega
  | succ n ih =>
    have hm := mod_succ' (8 * s) n (by omega)
    have hlt := Nat.mod_lt n (by omega : 0 < 8 * s)
    rw [hm, XX_succ]
    unfold xstep
    split_ifs <;> omega

lemma XX_le (hs : 1 ≤ s) (n : ℕ) : XX len s c₁ c₂ f n ≤ 3 * s := by
  have := XX_inv len s c₁ c₂ f hs n
  have hlt := Nat.mod_lt n (by omega : 0 < 8 * s)
  by_cases h1 : n % (8 * s) ≤ 2 * s
  · exact (this.1 h1).2
  by_cases h2 : n % (8 * s) ≤ 5 * s
  · have := this.2.1 (by omega) h2; omega
  · have := this.2.2 (by omega); omega

end process


lemma div_succ' (M n : ℕ) (hM : 1 < M) :
    (n + 1) / M = if n % M + 1 = M then n / M + 1 else n / M := by
  have h1 := Nat.div_add_mod n M
  have h2 := Nat.div_add_mod (n + 1) M
  rw [mod_succ' M n hM] at h2
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
  split_ifs at h2 ⊢ with h
  · rw [mul_add]; omega
  · omega

lemma divmod (M q p : ℕ) (hp : p < M) : (M * q + p) / M = q ∧ (M * q + p) % M = p := by
  have hM : 0 < M := by omega
  constructor
  · rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hp, add_zero]
  · rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

theorem lower (s : ℕ) (hs : 1 ≤ s) (len : Fin (11 * s + 3) → ℕ) (hlen : ∀ b, 5 * s ≤ len b)
    (d : ℕ) (hd : d < s) : ¬ CanLocalize (spider len) d := by
  classical
  rintro ⟨c₁, c₂, f, hcat⟩
  have hM : 1 < 8 * s := by omega
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℕ, X = XX len s c₁ c₂ f := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → SV len, P = PP len s c₁ c₂ f := ⟨_, rfl⟩
  have hX3 : ∀ n, X n ≤ 3 * s := fun n => hX ▸ XX_le len s c₁ c₂ f hs n
  have hinv := XX_inv len s c₁ c₂ f hs
  have hXs : ∀ n, X (n + 1) = xstep s (n % (8 * s)) (hgt (P (n + 1))) (hgt (P n)) (X n) := by
    intro n; subst hX hP; exact XX_succ len s c₁ c₂ f n
  rw [← hX] at hinv
  have hlenX : ∀ n b, X n ≤ len b := fun n b => (hX3 n).trans (by have := hlen b; omega)
  -- the branches
  have hav1 : ∀ e : ℕ, ∃ b : Fin (11 * s + 3), b ∉ (∅ : Finset (Fin (11 * s + 3))) ∧
      ∀ n, 8 * s * e - 3 * s ≤ n → n < 8 * s * e + 5 * s → br (P n) ≠ some b :=
    fun e => avoid P _ _ ∅ (by simp; omega)
  choose Bex _ hBex using hav1
  have hav2 : ∀ q : ℕ, ∃ b : Fin (11 * s + 3), b ∉ ({Bex q, Bex (q + 1)} : Finset _) ∧
      ∀ n, 8 * s * q - 3 * s ≤ n → n < 8 * s * q + 8 * s → br (P n) ≠ some b :=
    fun q => avoid P _ _ _ (by
      have := Finset.card_le_two (a := Bex q) (b := Bex (q + 1)); omega)
  choose Bc hBc1 hBc using hav2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hBc1
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℕ → Fin (11 * s + 3), ∀ n, Bm n =
      if n % (8 * s) < 5 * s then Bex (n / (8 * s)) else Bex (n / (8 * s) + 1) :=
    ⟨_, fun n => rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : ℕ → SV len, ∀ n, mm n = pos len (Bm n) (X n) := ⟨_, fun n => rfl⟩
  -- distances seen by the cat
  have C1 : ∀ n, (spider len).dist (P n) (mm n) = hgt (P n) + X n := by
    intro n
    rw [hmm]
    apply dist_pos_off _ _ _ (hlenX n _)
    right
    have hdm := Nat.div_add_mod n (8 * s)
    have hlt := Nat.mod_lt n (by omega : 0 < 8 * s)
    rw [hBm]
    split_ifs with h
    · exact hBex _ n (by omega) (by omega)
    · have : 8 * s * (n / (8 * s) + 1) = 8 * s * (n / (8 * s)) + 8 * s := by ring
      exact hBex _ n (by omega) (by omega)
  -- the mouse walks
  have hBm1 : ∀ n, Bm (n + 1) = Bm n ∨ X (n + 1) = 0 := by
    intro n
    have hms := mod_succ' (8 * s) n hM
    have hds := div_succ' (8 * s) n hM
    have hlt := Nat.mod_lt n (by omega : 0 < 8 * s)
    have hi := hinv (n + 1)
    rw [hBm, hBm, hms, hds]
    rw [hms] at hi
    split_ifs at hi ⊢ <;> first | (left; rfl) | (right; omega)
  have hdiff : ∀ n, X (n + 1) ≤ X n + 1 ∧ X n ≤ X (n + 1) + 1 := by
    intro n; rw [hXs n]; unfold xstep; split_ifs <;> omega
  have C4 : ∀ n, mm (n + 1) = mm n ∨ (spider len).Adj (mm n) (mm (n + 1)) := by
    intro n
    have hd2 := hdiff n
    rw [hmm, hmm]
    rcases hBm1 n with h | h
    · rw [h]; exact pos_step _ _ _ (hlenX _ _) (hlenX _ _) hd2.2 hd2.1
    · rw [h, pos_zero (Bm (n + 1)) (Bm n)]
      exact pos_step _ _ _ (hlenX _ _) (by omega) (by omega) (by omega)
  -- the game
  obtain ⟨m, hm⟩ : ∃ m : ℕ → SV len, ∀ j, m j = mm (j - 1) := ⟨_, fun j => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → SV len, ∀ j, c j = P (j - 1) := ⟨_, fun j => rfl⟩
  have hbit : ∀ n, bit (spider len) m c (n + 2) =
      decide (hgt (P (n + 1)) + X (n + 1) ≤ hgt (P n) + X n) := by
    intro n
    simp only [bit, hm, hc, show n + 2 - 1 = n + 1 by omega, show n + 2 - 1 - 1 = n by omega,
      show n + 1 - 1 = n by omega, C1]
  have Lbits : ∀ n, (List.Ico 2 (n + 2)).map (bit (spider len) m c) = LL len s c₁ c₂ f n := by
    intro n
    induction n with
    | zero => simp [LL_zero]
    | succ n ih =>
      rw [List.Ico.succ_top (by omega : 2 ≤ n + 2), List.map_append, ih, LL_succ, List.map_singleton,
        hbit]
      subst hX hP; rfl
  have hwalk : MouseWalk (spider len) m := by
    intro i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    simp only [hm, show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
    exact C4 n
  have hfol : Follows (spider len) c₁ c₂ f m c := by
    refine ⟨by rw [hc, hP]; rfl, by rw [hc, hP]; rfl, fun i hi => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 + 1 := ⟨i - 2, by omega⟩
    rw [hc, show n + 1 + 1 + 1 - 1 = n + 1 + 1 by omega, show n + 1 + 1 + 1 = n + 1 + 2 by omega,
      Lbits (n + 1), hP, PP_succ, if_neg (by omega)]
  obtain ⟨i, hi, u, hu⟩ := hcat m c hwalk hfol
  obtain ⟨n₀, rfl⟩ : ∃ n₀, i = n₀ + 1 := ⟨i - 1, by omega⟩
  -- the mouse itself is possible
  have hmem1 : mm n₀ ∈ Possible (spider len) m c (n₀ + 1) := by
    refine ⟨m, by rw [hm]; rfl, fun j hj _ => ?_, fun j hj _ => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      simp only [hm, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
      exact C4 n
    · simp [bit]
  -- the companion
  have hdm0 := Nat.div_add_mod n₀ (8 * s)
  have hlt0 := Nat.mod_lt n₀ (by omega : 0 < 8 * s)
  obtain ⟨q, hq⟩ : ∃ q, q = n₀ / (8 * s) := ⟨_, rfl⟩
  rw [← hq] at hdm0
  obtain ⟨dW, hdW⟩ : ∃ dW : ℕ → ℕ, ∀ n, dW n = X n + min (n - 8 * s * q) (2 * s) :=
    ⟨_, fun n => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → SV len, ∀ n,
      W n = if n + 3 * s ≤ 8 * s * q then mm n else pos len (Bc q) (dW n) := ⟨_, fun n => rfl⟩
  have hdWle : ∀ n, dW n ≤ len (Bc q) := fun n => by
    rw [hdW]; have := hX3 n; have := hlen (Bc q); omega
  have hph : ∀ n, 8 * s * q ≤ n → n < 8 * s * q + 8 * s → n % (8 * s) = n - 8 * s * q := by
    intro n h1 h2
    have := (divmod (8 * s) q (n - 8 * s * q) (by omega)).2
    rwa [show 8 * s * q + (n - 8 * s * q) = n by omega] at this
  have hD : ∀ n, 8 * s * q - 3 * s ≤ n → n ≤ n₀ →
      (spider len).dist (P n) (W n) = hgt (P n) + dW n := by
    intro n h1 h2
    rw [hW]
    split_ifs with h
    · rw [C1, hdW, show n - 8 * s * q = 0 by omega]; simp
    · exact dist_pos_off _ _ _ (hdWle n) (Or.inr (hBc q n h1 (by omega)))
  have W2 : ∀ n, n + 1 ≤ n₀ → ((spider len).dist (P (n + 1)) (W (n + 1)) ≤
      (spider len).dist (P n) (W n) ↔ hgt (P (n + 1)) + X (n + 1) ≤ hgt (P n) + X n) := by
    intro n hn
    by_cases h : n + 1 + 3 * s ≤ 8 * s * q
    · rw [hW, hW, if_pos h, if_pos (by omega), C1, C1]
    · rw [hD n (by omega) (by omega), hD (n + 1) (by omega) hn, hdW, hdW]
      by_cases h8 : 8 * s * q ≤ n
      · have hp := hph n h8 (by omega)
        have hx := hXs n
        rw [hp] at hx
        have hi := hinv n
        rw [hp] at hi
        by_cases hA : n - 8 * s * q < 2 * s
        · have h3 := (hi.1 (by omega)).1
          unfold xstep at hx
          rw [if_pos hA] at hx
          split_ifs at hx <;> constructor <;> intro <;> omega
        · constructor <;> intro <;> omega
      · constructor <;> intro <;> omega
  have W1 : ∀ n, n + 1 ≤ n₀ → W (n + 1) = W n ∨ (spider len).Adj (W n) (W (n + 1)) := by
    intro n hn
    by_cases h : n + 1 + 3 * s ≤ 8 * s * q
    · rw [hW, hW, if_pos h, if_pos (by omega)]; exact C4 n
    by_cases h' : n + 3 * s ≤ 8 * s * q
    · have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0; omega
        · exact h0
      have hqq : 8 * s * (q - 1) + 8 * s = 8 * s * q := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
      have hn5 : n % (8 * s) = 5 * s := by
        have := (divmod (8 * s) (q - 1) (5 * s) (by omega)).2
        rwa [show 8 * s * (q - 1) + 5 * s = n by omega] at this
      have hx0 : X n = 0 := by
        have := (hinv n).2.2 (by rw [hn5]); omega
      rw [hW, hW, if_pos h', if_neg h, hmm, hx0, pos_zero (Bm n) (Bc q)]
      have := hdiff n
      exact pos_step _ _ _ (by omega) (hdWle _) (by omega) (by rw [hdW]; omega)
    · rw [hW, hW, if_neg h, if_neg h']
      apply pos_step _ _ _ (hdWle _) (hdWle _)
      all_goals rw [hdW, hdW]
      all_goals have := hdiff n
      all_goals by_cases h8 : 8 * s * q ≤ n
      all_goals try omega
      all_goals have hp := hph n h8 (by omega)
      all_goals have hx := hXs n
      all_goals rw [hp] at hx
      all_goals by_cases hA : n - 8 * s * q < 2 * s
      all_goals try omega
      all_goals unfold xstep at hx
      all_goals rw [if_pos hA] at hx
      all_goals split_ifs at hx <;> omega
  have hmem2 : W n₀ ∈ Possible (spider len) m c (n₀ + 1) := by
    refine ⟨fun j => W (j - 1), by simp, fun j hj hj' => ?_, fun j hj hj' => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
      exact W1 n (by omega)
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      rw [hbit]
      simp only [hc, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
        decide_eq_true_iff]
      exact W2 n (by omega)
  have hfar : 2 * s ≤ (spider len).dist (mm n₀) (W n₀) := by
    have hW0 : W n₀ = pos len (Bc q) (dW n₀) := by rw [hW, if_neg (by omega)]
    have hBne : Bm n₀ ≠ Bc q := by
      rw [hBm, ← hq]
      split_ifs
      · exact fun h => (hBc1 q).1 h.symm
      · exact fun h => (hBc1 q).2 h.symm
    rw [hW0, hmm, dist_pos_pos _ _ _ _ (hlenX _ _) (hdWle _) hBne, hdW]
    have hi := hinv n₀
    have hp : n₀ % (8 * s) = n₀ - 8 * s * q := by omega
    rw [hp] at hi
    by_cases h2 : n₀ - 8 * s * q ≤ 2 * s
    · have := (hi.1 h2).1; omega
    · omega
  have h1 := hu _ hmem1
  have h2 := hu _ hmem2
  have := (spider_connected (len := len)).dist_triangle (u := mm n₀) (v := u) (w := W n₀)
  rw [SimpleGraph.dist_comm] at h1
  omega

section upper
variable {V : Type} (G : SimpleGraph V)

def Wf (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | a + 1 => if 1 ≤ a ∧ b (2 * a) = true then a + 1 else Wf b a

lemma Wf_congr (b b' : ℕ → Bool) (a : ℕ) (h : ∀ a', 1 ≤ a' → a' < a → b (2 * a') = b' (2 * a')) :
    Wf b a = Wf b' a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [Wf]
    rw [ih (fun a' h1 h2 => h a' h1 (by omega))]
    by_cases ha : 1 ≤ a
    · rw [h a ha (by omega)]
    · simp [ha]

def stratF (u : ℕ → V) (l : List Bool) : V :=
  if (l.length + 1) % 2 = 0 then u (Wf (fun j => l.getD (j - 2) false) ((l.length + 1) / 2 + 1))
  else u ((l.length + 2) / 2 + 1)

lemma getD_Ico_map (g : ℕ → Bool) (N j : ℕ) (h1 : 2 ≤ j) (h2 : j < N) :
    ((List.Ico 2 N).map g).getD (j - 2) false = g j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  have hl : j - 2 < (List.Ico 2 N).length := by simp; omega
  rw [List.getElem?_eq_getElem hl]
  simp [List.Ico]
  congr 1; omega

lemma probes (u : ℕ → V) (m c : ℕ → V) (hf : Follows G (u 1) (u 2) (stratF u) m c) :
    ∀ a, 1 ≤ a → c (2 * a - 1) = u (Wf (bit G m c) a) ∧ c (2 * a) = u (a + 1) := by
  obtain ⟨h1, h2, h3⟩ := hf
  intro a ha
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · obtain rfl : a = 1 := by omega
    exact ⟨by rw [h1]; simp [Wf], by rw [h2]⟩
  constructor
  · have := h3 (2 * a - 2) (by omega)
    rw [show 2 * a - 2 + 1 = 2 * a - 1 by omega] at this
    rw [this, stratF]
    simp only [List.length_map, List.Ico.length]
    rw [if_pos (by omega)]
    congr 1
    rw [show (2 * a - 1 - 2 + 1) / 2 + 1 = a by omega]
    apply Wf_congr
    intro a' h1 h2
    exact getD_Ico_map _ _ _ (by omega) (by omega)
  · have := h3 (2 * a - 1) (by omega)
    rw [show 2 * a - 1 + 1 = 2 * a by omega] at this
    rw [this, stratF]
    simp only [List.length_map, List.Ico.length]
    rw [if_neg (by omega)]
    congr 1
    omega

lemma cover_strategy (hc : G.Connected) (L k : ℕ) (hL : 1 ≤ L) (u : ℕ → V)
    (hu : ∀ v, ∃ j, 1 ≤ j ∧ j ≤ L ∧ G.dist (u j) v ≤ k) :
    CanLocalizeWithin G (4 * (L - 1) + k) (2 * L - 1) := by
  refine ⟨u 1, u 2, stratF u, fun m c _ hf =>
    ⟨2 * L - 1, by omega, le_rfl, u (Wf (bit G m c) L), ?_⟩⟩
  rintro v ⟨mt, hmt, hwalk, hbits⟩
  have hpr := probes G u m c hf
  set β := bit G m c with hβ
  have hstep : ∀ x j, 2 ≤ j → j ≤ 2 * L - 1 → G.dist x (mt j) ≤ G.dist x (mt (j - 1)) + 1 ∧
      G.dist x (mt (j - 1)) ≤ G.dist x (mt j) + 1 := by
    intro x j h1 h2
    rcases hwalk j h1 h2 with h | h
    · rw [h]; omega
    · have hadj : G.dist (mt (j - 1)) (mt j) = 1 := dist_eq_one_iff_adj.2 h
      have t1 := hc.dist_triangle (u := x) (v := mt (j - 1)) (w := mt j)
      have t2 := hc.dist_triangle (u := x) (v := mt j) (w := mt (j - 1))
      rw [SimpleGraph.dist_comm (u := mt j)] at t2
      omega
  have hfar : ∀ x p q, 1 ≤ p → p ≤ q → q ≤ 2 * L - 1 →
      G.dist x (mt p) ≤ G.dist x (mt q) + (q - p) ∧ G.dist x (mt q) ≤ G.dist x (mt p) + (q - p) := by
    intro x p q hp hpq hq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ q hpq ih =>
      have h1 := hstep x (q + 1) (by omega) hq
      have h2 := ih (by omega)
      simp only [Nat.add_sub_cancel] at h1
      omega
  have hb : ∀ a, 1 ≤ a → a < L → (G.dist (u (a + 1)) (mt (2 * a)) ≤
      G.dist (u (Wf β a)) (mt (2 * a - 1)) ↔ β (2 * a) = true) := by
    intro a h1 h2
    have := hbits (2 * a) (by omega) (by omega)
    rwa [(hpr a h1).2, (hpr a h1).1] at this
  have hW : ∀ a, 1 ≤ a → Wf β (a + 1) = if β (2 * a) = true then a + 1 else Wf β a := by
    intro a ha; simp [Wf, ha]
  have P1 : ∀ a, 1 ≤ a → a < L →
      G.dist (u (Wf β (a + 1))) (mt (2 * (a + 1) - 1)) ≤ G.dist (u (Wf β a)) (mt (2 * a - 1)) + 2 ∧
      G.dist (u (Wf β (a + 1))) (mt (2 * (a + 1) - 1)) ≤ G.dist (u (a + 1)) (mt (2 * a)) + 1 := by
    intro a h1 h2
    rw [hW a h1, show 2 * (a + 1) - 1 = 2 * a + 1 by omega]
    have e1 := hstep (u (a + 1)) (2 * a + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at e1
    by_cases hβ' : β (2 * a) = true
    · rw [if_pos hβ']
      have := (hb a h1 h2).2 hβ'
      omega
    · rw [if_neg hβ']
      have hn : ¬ G.dist (u (a + 1)) (mt (2 * a)) ≤ G.dist (u (Wf β a)) (mt (2 * a - 1)) :=
        fun h => hβ' ((hb a h1 h2).1 h)
      have e2 := (hfar (u (Wf β a)) (2 * a - 1) (2 * a + 1) (by omega) (by omega) (by omega)).2
      rw [show 2 * a + 1 - (2 * a - 1) = 2 by omega] at e2
      omega
  set D : ℕ → ℕ := fun a => G.dist (u (Wf β a)) (mt (2 * a - 1)) with hD
  have P3 : ∀ j a, 1 ≤ j → j ≤ a → a ≤ L → D a ≤ D j + 2 * (a - j) := by
    intro j a hj hja haL
    induction a, hja using Nat.le_induction with
    | base => simp
    | succ a hja ih =>
      have := (P1 a (by omega) (by omega)).1
      have := ih (by omega)
      simp only [hD] at *
      omega
  obtain ⟨j, hj1, hjL, hjk⟩ := hu v
  rw [← hmt]
  rw [← hmt] at hjk
  show D L ≤ 4 * (L - 1) + k
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain rfl : j = 1 := by omega
    have e1 := P3 1 L le_rfl hL le_rfl
    have e2 := (hfar (u 1) 1 (2 * L - 1) le_rfl (by omega) le_rfl).1
    have e3 : D 1 = G.dist (u 1) (mt 1) := by simp [hD, Wf]
    omega
  · have e1 := P3 j L (by omega) hjL le_rfl
    have e2 := (P1 (j - 1) (by omega) (by omega)).2
    rw [show j - 1 + 1 = j by omega] at e2
    have e3 := (hfar (u j) (2 * (j - 1)) (2 * L - 1) (by omega) (by omega) le_rfl).1
    have e4 : D j = G.dist (u (Wf β j)) (mt (2 * j - 1)) := rfl
    omega

end upper

section cover
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma exists_at_dist (hc : G.Connected) (u : V) {a b : V} (p : G.Walk a b) (i : ℕ)
    (h1 : G.dist u a ≤ i) (h2 : i ≤ G.dist u b) : ∃ w, G.dist u w = i := by
  revert h1 h2
  induction p with
  | nil => intro h1 h2; exact ⟨_, le_antisymm h1 h2⟩
  | @cons x y z h p ih =>
    intro h1 h2
    by_cases hx : G.dist u x = i
    · exact ⟨x, hx⟩
    · apply ih _ h2
      have := hc.dist_triangle (u := u) (v := x) (w := y)
      have := dist_eq_one_iff_adj.2 h
      omega

lemma exists_cover (hc : G.Connected) (s : ℕ) (hs : 1 ≤ s) :
    ∃ R : Finset V, R.Nonempty ∧ (∀ v, ∃ r ∈ R, G.dist r v + 1 ≤ s) ∧
      (2 ≤ R.card → R.card * ((s + 1) / 2) ≤ Fintype.card V) := by
  classical
  set S := (Finset.univ : Finset (Finset V)).filter
    (fun R => ∀ a ∈ R, ∀ b ∈ R, a ≠ b → s ≤ G.dist a b) with hSdef
  obtain ⟨R, hRS, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, by simp [S]⟩
  have hR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → s ≤ G.dist a b := (Finset.mem_filter.1 hRS).2
  have hcov : ∀ v, ∃ r ∈ R, G.dist r v + 1 ≤ s := by
    intro v
    by_contra hcon
    push Not at hcon
    have hv : v ∉ R := fun hv => by have := hcon v hv; simp at this; omega
    have hins : insert v R ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · have := hcon b hb; rw [SimpleGraph.dist_comm]; omega
      · have := hcon a ha; omega
      · exact hR a ha b hb hab
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hv] at this
    omega
  refine ⟨R, ?_, hcov, ?_⟩
  · obtain ⟨v⟩ := hc.nonempty
    obtain ⟨r, hr, -⟩ := hcov v
    exact ⟨r, hr⟩
  · intro h2
    have hex : ∀ a ∈ R, ∀ i : Fin ((s + 1) / 2), ∃ w, G.dist a w = i := by
      intro a ha i
      obtain ⟨b, hb, hab⟩ : ∃ b ∈ R, b ≠ a := by
        by_contra hh
        push Not at hh
        have : R.card ≤ 1 :=
          Finset.card_le_one.2 (fun x hx y hy => (hh x hx).trans (hh y hy).symm)
        omega
      obtain ⟨p⟩ := hc.preconnected a b
      have := i.isLt
      exact exists_at_dist G hc a p i (by simp)
        (by have := hR a ha b hb (Ne.symm hab); omega)
    choose! g hg using hex
    have key := Finset.card_le_card_of_injOn (fun x : V × Fin ((s + 1) / 2) => g x.1 x.2)
      (s := R ×ˢ Finset.univ) (t := Finset.univ) (by intro x _; simp) ?_
    · simpa [Finset.card_product] using key
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_univ,
        Set.mem_univ, and_true] at hx hy
      have e1 := hg x.1 hx x.2
      have e2 := hg y.1 hy y.2
      simp only at hxy
      rw [hxy] at e1
      have hx2 := x.2.isLt
      have hy2 := y.2.isLt
      by_cases h : x.1 = y.1
      · rw [h] at e1
        exact Prod.ext h (Fin.ext (by omega))
      · have := hR x.1 hx y.1 hy h
        have t := hc.dist_triangle (u := x.1) (v := g y.1 y.2) (w := y.1)
        rw [SimpleGraph.dist_comm (u := g y.1 y.2)] at t
        omega

lemma upper_sqrt (hc : G.Connected) : ∃ d T : ℕ, (d : ℝ) ≤ Real.sqrt (32 * Fintype.card V) ∧
    (T : ℝ) ≤ Real.sqrt (2 * Fintype.card V) ∧ CanLocalizeWithin G d T := by
  classical
  set n := Fintype.card V with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 hc.nonempty
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set r := Real.sqrt (8 * n) with hr
  have hr2 : r ^ 2 = 8 * n := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  set s := ⌈r⌉₊ with hs
  have hs1 : r ≤ s := Nat.le_ceil r
  have hs2 : (s : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0.le
  have hs0 : 1 ≤ s := by
    have : (0 : ℝ) < s := lt_of_lt_of_le hr0 hs1
    exact_mod_cast this
  obtain ⟨R, hRne, hcov, hpack⟩ := exists_cover G hc s hs0
  set L := R.card with hLdef
  have hL : 1 ≤ L := Finset.card_pos.2 hRne
  obtain ⟨r0, -⟩ := hRne
  set l := R.toList with hl
  have hll : l.length = L := Finset.length_toList R
  have hu : ∀ v, ∃ j, 1 ≤ j ∧ j ≤ L ∧ G.dist ((fun j => l.getD (j - 1) r0) j) v ≤ s - 1 := by
    intro v
    obtain ⟨x, hx, hxv⟩ := hcov v
    have hxl : x ∈ l := Finset.mem_toList.2 hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxl
    refine ⟨idx + 1, by omega, by omega, ?_⟩
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hidx]
    omega
  refine ⟨4 * (L - 1) + (s - 1), 2 * L - 1, ?_, ?_,
    cover_strategy G hc L (s - 1) hL _ hu⟩
  · have hdc : ((4 * (L - 1) + (s - 1) : ℕ) : ℝ) = 4 * ((L : ℝ) - 1) + ((s : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hL, Nat.cast_sub hs0]; push_cast; ring
    have hd : ((4 * (L - 1) + (s - 1) : ℕ) : ℝ) ≤ 2 * r := by
      rw [hdc]
      rcases Nat.lt_or_ge L 2 with h2 | h2
      · have : (L : ℝ) = 1 := by exact_mod_cast (show L = 1 by omega)
        rw [this]; linarith
      · have hp := hpack h2
        have hLs : L * s ≤ 2 * n := by
          calc L * s ≤ L * (2 * ((s + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * (L * ((s + 1) / 2)) := by ring
            _ ≤ 2 * n := by omega
        have hLs' : (L : ℝ) * s ≤ 2 * n := by exact_mod_cast hLs
        have hL0 : (0 : ℝ) ≤ L := by positivity
        have h4 : 4 * (L : ℝ) ≤ r := by
          by_contra hh
          push Not at hh
          nlinarith [mul_le_mul_of_nonneg_left hs1 hL0]
        linarith
    apply Real.le_sqrt_of_sq_le
    have h0 : (0 : ℝ) ≤ ((4 * (L - 1) + (s - 1) : ℕ) : ℝ) := by positivity
    nlinarith
  · have hT : ((2 * L - 1 : ℕ) : ℝ) ≤ r / 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast
      rcases Nat.lt_or_ge L 2 with h2 | h2
      · have : (L : ℝ) = 1 := by exact_mod_cast (show L = 1 by omega)
        rw [this]; nlinarith
      · have hp := hpack h2
        have hLs : L * s ≤ 2 * n := by
          calc L * s ≤ L * (2 * ((s + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * (L * ((s + 1) / 2)) := by ring
            _ ≤ 2 * n := by omega
        have hLs' : (L : ℝ) * s ≤ 2 * n := by exact_mod_cast hLs
        have hL0 : (0 : ℝ) ≤ L := by positivity
        have h4 : 4 * (L : ℝ) ≤ r := by
          by_contra hh
          push Not at hh
          nlinarith [mul_le_mul_of_nonneg_left hs1 hL0]
        linarith
    apply Real.le_sqrt_of_sq_le
    have h0 : (0 : ℝ) ≤ ((2 * L - 1 : ℕ) : ℝ) := by positivity
    nlinarith

end cover

section tree
variable {k : ℕ} {len : Fin k → ℕ}

lemma adj_hgt (a b : SV len) (h : (spider len).Adj a b) : hgt a = hgt b + 1 ∨ hgt b = hgt a + 1 := by
  rcases a with _ | ⟨b1, x⟩ <;> rcases b with _ | ⟨b2, y⟩ <;> simp [spider, spAdj, hgt] at h ⊢ <;>
    omega

lemma parent_unique (a a' w : SV len) (h : (spider len).Adj a w) (h' : (spider len).Adj a' w)
    (h1 : hgt a < hgt w) (h2 : hgt a' < hgt w) : a = a' := by
  rcases w with _ | ⟨b, x⟩
  · simp [hgt] at h1
  rcases a with _ | ⟨b1, x1⟩ <;> rcases a' with _ | ⟨b2, x2⟩ <;>
    simp [spider, spAdj, hgt] at h h' h1 h2 ⊢
  · omega
  · omega
  · obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    have : x1 = x2 := Fin.ext (by omega)
    subst this; exact ⟨rfl, HEq.rfl⟩

lemma reach_closed {W : Type} (H : SimpleGraph W) (S : W → Prop)
    (hS : ∀ x y, H.Adj x y → S x → S y) {a c : W} (hr : H.Reachable a c) (ha : S a) : S c := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | @cons x y z h p ih => exact ih (hS x y h ha)

lemma spider_isTree : (spider len).IsTree := by
  refine ⟨spider_connected, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro v w h
  wlog hvw : hgt v < hgt w generalizing v w
  · rw [Sym2.eq_swap]
    exact this h.symm (by rcases adj_hgt v w h with h1 | h1 <;> omega)
  rw [isBridge_iff]
  intro hr
  rcases w with _ | ⟨b, x⟩
  · simp [hgt] at hvw
  let S : SV len → Prop := fun y => ∃ q : (Σ b : Fin k, Fin (len b)), y = some q ∧ q.1 = b ∧ x.val ≤ q.2.val
  have hS : ∀ y z, ((spider len).deleteEdges {s(v, some ⟨b, x⟩)}).Adj y z → S y → S z := by
    intro y z hyz hy
    rw [deleteEdges_adj] at hyz
    obtain ⟨hyz, hne⟩ := hyz
    obtain ⟨⟨b', y'⟩, rfl, hb', hxy⟩ := hy
    simp only at hb' hxy
    subst hb'
    by_contra hz
    have hyw : (some ⟨b', y'⟩ : SV len) = some ⟨b', x⟩ := by
      rcases z with _ | ⟨b'', z'⟩
      · simp [spider, spAdj] at hyz
        simp; exact Fin.ext (by omega)
      · simp [spider, spAdj] at hyz
        obtain ⟨rfl, hyz⟩ := hyz
        have : ¬ x.val ≤ z'.val := fun hh => hz ⟨⟨b', z'⟩, rfl, rfl, hh⟩
        simp; exact Fin.ext (by omega)
    have hzlt : hgt z < hgt (some ⟨b', x⟩ : SV len) := by
      rcases z with _ | ⟨b'', z'⟩
      · simp [hgt]
      · simp [spider, spAdj] at hyz
        obtain ⟨rfl, hyz⟩ := hyz
        have : ¬ x.val ≤ z'.val := fun hh => hz ⟨⟨b', z'⟩, rfl, rfl, hh⟩
        simp [hgt]; omega
    rw [hyw] at hyz
    have := parent_unique z v _ hyz.symm h hzlt hvw
    subst this
    apply hne
    rw [hyw, Set.mem_singleton_iff, Sym2.eq_swap]
  have := reach_closed _ S hS hr.symm ⟨⟨b, x⟩, rfl, rfl, le_rfl⟩
  obtain ⟨⟨b1, x1⟩, rfl, hb1, hx1⟩ := this
  simp [hgt] at hvw hx1
  omega

end tree

theorem lower_all (n : ℕ) (hn : 1 ≤ n) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ G.IsTree ∧ ∀ d : ℕ, 5 * (d + 1) * (11 * d + 14) < n → ¬ CanLocalize G d := by
  classical
  set s₀ := Nat.findGreatest (fun s => 5 * s * (11 * s + 3) < n) n with hs₀
  set q := (n - 1) / (11 * s₀ + 3) with hq
  set r := (n - 1) % (11 * s₀ + 3) with hr
  have hdm : (11 * s₀ + 3) * q + r = n - 1 := Nat.div_add_mod _ _
  let b0 : Fin (11 * s₀ + 3) := ⟨0, by omega⟩
  let len : Fin (11 * s₀ + 3) → ℕ := fun b => q + if b = b0 then r else 0
  refine ⟨SV len, inferInstance, spider len, ?_, spider_isTree, ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin, len]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq' Finset.univ b0, if_pos (Finset.mem_univ _), smul_eq_mul]
    omega
  · intro d hd
    have hP : 5 * (d + 1) * (11 * (d + 1) + 3) < n := by ring_nf; ring_nf at hd; omega
    have hdn : d + 1 ≤ n := by nlinarith
    have hle : d + 1 ≤ s₀ := Nat.le_findGreatest hdn hP
    have hspec : 5 * s₀ * (11 * s₀ + 3) < n := Nat.findGreatest_spec (P := fun s => 5 * s * (11 * s + 3) < n) hdn hP
    apply lower s₀ (by omega) len _ d (by omega)
    intro b
    have : 5 * s₀ ≤ q := by
      rw [hq, Nat.le_div_iff_mul_le (by omega)]
      have : 5 * s₀ * (11 * s₀ + 3) ≤ n - 1 := by omega
      linarith
    simp only [len]; omega

theorem not_conj : ¬ ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∃ d : ℕ, (d : ℝ) ≤ C * Real.log (Fintype.card V : ℝ) ∧ CanLocalize G d := by
  rintro ⟨C, hC⟩
  set A := |C| with hA
  have hA0 : 0 ≤ A := abs_nonneg C
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈103 * (A + 1)⌉₊ := ⟨_, rfl⟩
  have hN1 : 103 * (A + 1) ≤ N := hN ▸ Nat.le_ceil _
  have hNpos : (1 : ℝ) ≤ N := by linarith
  have hN1' : 1 ≤ N := by exact_mod_cast hNpos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = N ^ 2 - 1 := ⟨_, rfl⟩
  have hm1 : m + 1 = N ^ 2 := by have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1'; omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 5 * (m + 1) * (11 * m + 14) + 1 := ⟨_, rfl⟩
  obtain ⟨V, inst, G, hcard, htree, hlow⟩ := lower_all n (by rw [hn]; omega)
  obtain ⟨d, hd, hloc⟩ := @hC V inst G htree.connected
  rw [hcard] at hd
  have hlogn : Real.log n ≤ 99 + 4 * N := by
    have h1 : (n : ℝ) ≤ 100 * (N : ℝ) ^ 4 := by
      have : n ≤ 100 * N ^ 4 := by
        have h5 : n ≤ 100 * (m + 1) ^ 2 := by rw [hn]; nlinarith [Nat.zero_le m]
        have h6 : (m + 1) ^ 2 = N ^ 4 := by rw [hm1]; ring
        omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by rw [hn]; omega)
    calc Real.log n ≤ Real.log (100 * (N : ℝ) ^ 4) := Real.log_le_log hnpos h1
      _ = Real.log 100 + 4 * Real.log N := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 99 + 4 * N := by
          have e1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
          have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by linarith)
          linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by rw [hn]; omega))
  have hdm : (d : ℝ) ≤ m := by
    have e1 : C * Real.log n ≤ A * Real.log n := mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
    have e2 : A * Real.log n ≤ A * (99 + 4 * N) := mul_le_mul_of_nonneg_left hlogn hA0
    have e3 : (m : ℝ) = (N : ℝ) ^ 2 - 1 := by
      have : ((m + 1 : ℕ) : ℝ) = ((N ^ 2 : ℕ) : ℝ) := by rw [hm1]
      push_cast at this; linarith
    have e4 : (A + 1) * (99 + 4 * N) ≤ (A + 1) * (103 * N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hdm' : d ≤ m := by exact_mod_cast hdm
  apply hlow d _ hloc
  rw [hn]
  have : (d + 1) * (11 * d + 14) ≤ (m + 1) * (11 * m + 14) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

lemma sol : type_of% @OMA.S_arxiv_1801_02370_c2.main :=
  ⟨not_conj, lower_all, fun V _ G hc => upper_sqrt G hc⟩

end OMA.P_arxiv_1801_02370_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_02370_c2.main := OMA.P_arxiv_1801_02370_c2.sol
