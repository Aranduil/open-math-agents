import OMAReductions.R_oeis_a257918_c2_R1

-- Reduction oeis-a257918-c2.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A257918
-- We use the program and initial terms for the move to 1, as in
-- the corrected statement and the parent reduction by @Aranduil.

namespace OMA.R_oeis_a257918_c2_R1_H2_R1

open OMA.S_oeis_a257918_c2 OMA.R_oeis_a257918_c2_R1 Finset


/-!
The large_start theorem below handles s > 64h⁴ for every nonnegative
seed difference. At a remaining s, run the zero-seed walk only until
it has witnessed h unblocked rises. H2 needs just the positive jumps
encountered through that stopping time. No uniform time limit or
assumption on the rate of growth of the walk is imposed.
-/

/-- For each h, only a bounded set of starting labels in the reference walk. -/
def H1 : Prop :=
  ∀ h s : ℕ, 0 < h → s ≤ (8*h^2)^2 →
    ∃ S : Finset ℕ, h ≤ S.card ∧ ∀ n ∈ S, a s 0 (n+1) < a s 0 (n+2) ∧
      ∀ i ≤ n, a s 0 (i+1) ≠ a s 0 (n+1) + h

/-- Exceptional initial differences. The reference walk uses b before
it has accumulated h witnesses, possibly on the last required rise. -/
def H2 : Prop :=
  ∀ h s : ℕ, 0 < h → s ≤ (8*h^2)^2 → ∀ j : ℕ, 0 < d s 0 (j+2) →
    (∀ T : Finset ℕ, T ⊆ range j →
      (∀ n ∈ T, a s 0 (n+1) < a s 0 (n+2) ∧
        ∀ i ≤ n, a s 0 (i+1) ≠ a s 0 (n+1) + h) → T.card < h) →
    let b := d s 0 (j+2)
    ∃ S : Finset ℕ, h ≤ S.card ∧ ∀ n ∈ S, a s b (n+1) < a s b (n+2) ∧
      ∀ i ≤ n, a s b (i+1) ≠ a s b (n+1) + h

variable (s : ℕ) (b : ℤ)

/-- Before the first rise the jumps are exactly −1, −2, ... .
In particular all preceding labels are at least n above the current one. -/
lemma descent (hb : 0 ≤ b) (n : ℕ)
    (hn : ∀ i < n, d s b (i+2) < 0) :
    (∀ i < n, d s b (i+2) = -((i:ℤ)+1)) ∧
    (∀ i < n, a s b (n+1)+n ≤ a s b (i+1)) ∧
    (s:ℤ) ≤ a s b (n+1) + (n:ℤ)^2 := by
  induction n with
  | zero => simp [(initial s b).1]
  | succ n ih =>
    obtain ⟨hd,ha,hs⟩ := ih (fun i hi => hn i (by omega))
    have hneg := hn n (by omega)
    have hstep := (stepEq s b n).1
    have hpos := (rule s b n).2.2.1
    have hle : d s b (n+2) ≤ -((n:ℤ)+1) := by
      by_contra! h
      let i := (-(d s b (n+2))-1).toNat
      have hi : i < n := by dsimp [i]; omega
      have he : d s b (i+2) = d s b (n+2) := by rw [hd i hi]; dsimp [i]; omega
      exact (rule s b n).1 ⟨i+1, hi, he⟩
    have hD : ¬∃ i ≤ n, d s b (i+1) = -((n+1 : ℕ):ℤ) := by
      rintro ⟨_|i,hi,he⟩
      · rw [(initial s b).2] at he; omega
      · rw [hd i (by omega)] at he; omega
    have hA : ¬∃ i ≤ n, a s b (i+1) = a s b (n+1) - ((n+1 : ℕ):ℤ) := by
      rintro ⟨i,hi,he⟩
      rcases hi.eq_or_lt with rfl|hl
      · omega
      · have := ha i hl; omega
    have hl := ((rule s b n).2.2.2.2.1 (n+1) (by omega) (by omega) hD hA).1
    have hd' : d s b (n+2) = -((n:ℤ)+1) := by omega
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|h
      · exact hd'
      · exact hd i h
    · intro i hi
      change a s b (n+2) + ((n+1:ℕ):ℤ) ≤ a s b (i+1)
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|h
      · omega
      · have := ha i h; omega
    · push_cast
      nlinarith

lemma bottom (hb : 0 ≤ b) (m : ℕ)
    (hd : ∀ i < m, d s b (i+2) = -((i:ℤ)+1))
    (ha : ∀ i < m, a s b (m+1)+m ≤ a s b (i+1))
    (hr : 0 < d s b (m+2)) : a s b (m+1) ≤ (m:ℤ)+1 := by
  by_contra! hh
  have hD : ¬∃ i ≤ m, d s b (i+1) = -((m+1 : ℕ):ℤ) := by
    rintro ⟨_|i,hi,he⟩
    · rw [(initial s b).2] at he; omega
    · rw [hd i (by omega)] at he; omega
  have hA : ¬∃ i ≤ m, a s b (i+1) = a s b (m+1) - ((m+1 : ℕ):ℤ) := by
    rintro ⟨i,hi,he⟩
    rcases hi.eq_or_lt with rfl|hl
    · omega
    · have := ha i hl; omega
  exact hr.not_ge (((rule s b m).2.2.2.2.1 (m+1) (by omega) (by omega) hD hA).2.le)

lemma long_fall {m n : ℕ} (hd : ∀ i < m, d s b (i+2) = -((i:ℤ)+1))
    (hm : m ≤ n) (hf : d s b (n+2) < 0) :
    a s b (n+2) + (m:ℤ) < a s b (n+1) := by
  rw [(stepEq s b n).1]
  by_contra! he
  let i := (-(d s b (n+2))-1).toNat
  have hi : i < m := by dsimp [i]; omega
  have heq : d s b (i+2) = d s b (n+2) := by rw [hd i hi]; dsimp [i]; omega
  exact (rule s b n).1 ⟨i+1, by omega, heq⟩

/-- In the 2h moves following the initial descent there are at most
2h+1 used positive differences, including the seed. -/
lemma short_rise {m n h : ℕ} (hh : 0 < h) (hn : n ≤ m+2*h)
    (hd : ∀ i < m, d s b (i+2) = -((i:ℤ)+1))
    (hf : 0 < d s b (n+2))
    (ha : ∀ i ≤ n, a s b (i+1) ≤ a s b (n+1) ∨
      a s b (n+1) + 4*(h:ℤ) < a s b (i+1)) :
    d s b (n+2) ≤ 4*(h:ℤ) := by
  by_contra! hbig
  let T := (Ico m n).image (fun i => d s b (i+2))
  have ht : (Icc 1 (4*(h:ℤ))) ⊆ insert b T := by
    intro z hz
    obtain ⟨hz1,hz4⟩ := mem_Icc.mp hz
    have hz' : (z.toNat:ℤ) = z := by omega
    have hD : ∃ i ≤ n, d s b (i+1) = z := by
      by_contra hnone
      have hu := (rule s b n).2.2.2.2.2 z.toNat (by omega)
        (by rwa [hz']) (by
          rintro ⟨i,hi,he⟩
          have := ha i hi
          omega) hf
      omega
    obtain ⟨_|i,hi,he⟩ := hD
    · rw [(initial s b).2] at he
      exact mem_insert.mpr (Or.inl he.symm)
    have him : m ≤ i := by
      by_contra! h
      rw [hd i h] at he
      omega
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,mem_Ico.mpr ⟨him,hi⟩,he⟩))
  have hcard : T.card ≤ n-m := card_image_le.trans (Nat.card_Ico m n).le
  have hc := (card_le_card ht).trans (card_insert_le b T)
  rw [Int.card_Icc] at hc
  omega

/-- In an empty interval of width 4h² a block of at most h rises
cannot jump out of that interval. -/
lemma climb {m r j h : ℕ} (hh : 0 < h) (hr : r ≤ m+h) (hj : j ≤ h)
    (hd : ∀ i < m, d s b (i+2) = -((i:ℤ)+1))
    (hspace : ∀ i < r, a s b (r+1) + 4*(h:ℤ)^2 < a s b (i+1))
    (hup : ∀ i, r ≤ i → i < r+j → 0 < d s b (i+2)) :
    a s b (r+j+1) ≤ a s b (r+1) + 4*(h:ℤ)*j ∧
    ∀ i, r ≤ i → i ≤ r+j → a s b (i+1) ≤ a s b (r+j+1) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, le_refl, true_and]
    intro i hi hi'
    rw [show i = r by omega]
  | succ j ih =>
    obtain ⟨ha,hm⟩ := ih (by omega) (fun i hi hu => hup i hi (by omega))
    have hpos := hup (r+j) (by omega) (by omega)
    have hw : a s b (r+j+1) + 4*(h:ℤ) ≤ a s b (r+1)+4*(h:ℤ)^2 := by
      nlinarith [show (j:ℤ)+1 ≤ h by omega]
    have hle := short_rise s b hh (show r+j ≤ m+2*h by omega) hd hpos (by
      intro i hi
      rcases lt_or_ge i r with hl|hl
      · exact Or.inr (hw.trans_lt (hspace i hl))
      · exact Or.inl (hm i hl hi))
    rw [← Nat.add_assoc r j 1]
    have he := (stepEq s b (r+j)).1
    constructor
    · push_cast
      change a s b (r+j+2) ≤ _
      nlinarith
    · intro i hi hi'
      rcases hi'.eq_or_lt with rfl|hlt
      · exact le_rfl
      · have := hm i hi (by omega)
        change _ ≤ a s b (r+j+2)
        omega

/-- Either the next h moves work, or the first fall sends the
walk to a point at least m+1 below its departure point. -/
lemma block {m r h : ℕ} (hh : 0 < h) (hm : m ≤ r) (hr : r ≤ m+h)
    (hd : ∀ i < m, d s b (i+2) = -((i:ℤ)+1))
    (hspace : ∀ i < r, a s b (r+1) + 4*(h:ℤ)^2 < a s b (i+1)) :
    (∃ S : Finset ℕ, h ≤ S.card ∧ ∀ n ∈ S, a s b (n+1) < a s b (n+2) ∧
       ∀ i ≤ n, a s b (i+1) ≠ a s b (n+1) + h) ∨
    (∃ t, r < t ∧ t ≤ r+h ∧ a s b (t+1) + m < a s b (r+1) + 4*(h:ℤ)^2 ∧
      ∀ i < t, a s b (r+1) ≤ a s b (i+1)) := by
  by_cases hf : ∃ i : ℕ, r ≤ i ∧ i < r+h ∧ d s b (i+2) < 0
  · right
    let n := Nat.find hf
    obtain ⟨hn,hn',hnf⟩ := Nat.find_spec hf
    change r ≤ n at hn
    change n < r+h at hn'
    change d s b (n+2) < 0 at hnf
    have hup : ∀ i, r ≤ i → i < n → 0 < d s b (i+2) := by
      intro i hi hi'
      have hh' := (rule s b i).2.2.2.1
      by_contra! h
      exact Nat.find_min hf hi' ⟨hi,by omega,by omega⟩
    have hc := climb s b hh hr (show n-r ≤ h by omega) hd hspace
      (by rw [Nat.add_sub_of_le hn];exact hup)
    rw [Nat.add_sub_of_le hn] at hc
    have hfall := long_fall s b hd (by omega : m ≤ n) hnf
    refine ⟨n+1, by omega, by omega, ?_, ?_⟩
    · change a s b (n+2) + m < _
      have hle : 4*(h:ℤ)*((n-r:ℕ):ℤ) ≤ 4*(h:ℤ)^2 := by
        nlinarith [show ((n-r:ℕ):ℤ) ≤ h by omega]
      have := hc.1
      omega
    · intro i hi
      rcases lt_or_ge i r with hl|hl
      · have := hspace i hl
        have := sq_nonneg (h:ℤ)
        omega
      have hh' := climb s b hh hr (show i-r ≤ h by omega) hd hspace (by
        intro j hj hj'
        exact hup j hj (by omega))
      rw [Nat.add_sub_of_le hl] at hh'
      exact hh'.2 r le_rfl hl
  · left
    have hup : ∀ i, r ≤ i → i < r+h → 0 < d s b (i+2) := by
      intro i hi hi'
      have := (rule s b i).2.2.2.1
      by_contra! h
      exact hf ⟨i,hi,hi',by omega⟩
    refine ⟨Ico r (r+h),by rw [Nat.card_Ico];omega,?_⟩
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_Ico.mp hn
    refine ⟨by rw [(stepEq s b n).1]; exact lt_add_of_pos_right _ (hup n hn hn'),?_⟩
    have hc := climb s b hh hr (show n-r ≤ h by omega) hd hspace (by
      intro i hi hi'
      exact hup i hi (by omega))
    rw [Nat.add_sub_of_le hn] at hc
    intro i hi
    rcases lt_or_ge i r with hl|hl
    · have hle : 4*(h:ℤ)*((n-r:ℕ):ℤ)+h ≤ 4*(h:ℤ)^2 := by
        nlinarith [show ((n-r:ℕ):ℤ)+1 ≤ h by omega]
      have := hspace i hl
      have := hc.1
      omega
    · have := hc.2 i hl hi
      omega

theorem large_start {h : ℕ} (hh : 0 < h) (hb : 0 ≤ b) (hs : (8*h^2)^2 < s) :
    ∃ S : Finset ℕ, h ≤ S.card ∧ ∀ n ∈ S, a s b (n+1) < a s b (n+2) ∧
       ∀ i ≤ n, a s b (i+1) ≠ a s b (n+1) + h := by
  have he : ∃ i : ℕ, 0 < d s b (i+2) := by
    obtain ⟨i,_,hi⟩ := big_rise s b 0 0
    exact ⟨i,hi⟩
  let m := Nat.find he
  have hn : ∀ i < m, d s b (i+2) < 0 := by
    intro i hi
    have := Nat.find_min he hi
    have := (rule s b i).2.2.2.1
    omega
  obtain ⟨hd,ha,hle⟩ := descent s b hb m hn
  have hx := bottom s b hb m hd ha (Nat.find_spec he)
  have hbnd : (8*(h:ℤ)^2)^2 < (s:ℤ) := by exact_mod_cast hs
  have hm : 8*(h:ℤ)^2 ≤ (m:ℤ) := by
    by_contra! hlt
    have hle' : (m:ℤ)+1 ≤ 8*(h:ℤ)^2 := by omega
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℤ)+1) hle' 2
    nlinarith
  have hspace : ∀ i < m, a s b (m+1) + 4*(h:ℤ)^2 < a s b (i+1) := by
    intro i hi
    nlinarith [ha i hi,show (1:ℤ) ≤ h by omega]
  rcases block s b hh le_rfl (by omega) hd hspace with hgood|⟨t,ht,ht',hdrop,hmin⟩
  · exact hgood
  have hspace' : ∀ i < t, a s b (t+1) + 4*(h:ℤ)^2 < a s b (i+1) := by
    intro i hi
    have := hmin i hi
    omega
  rcases block s b hh ht.le ht' hd hspace' with hgood|⟨u,_,_,hbad,_⟩
  · exact hgood
  have := a_nonneg s b u
  omega

/-- With identical label history and identical noninitial jumps, the
other walk's next jump is eligible unless it equals the seed. -/
lemma compare_move (c : ℤ) (j : ℕ)
    (ha : ∀ i ≤ j, a s b (i+1) = a s c (i+1))
    (hd : ∀ i < j, d s b (i+2) = d s c (i+2))
    (hne : d s c (j+2) ≠ b) :
    (d s c (j+2) < 0 → d s c (j+2) ≤ d s b (j+2) ∧ d s b (j+2) < 0) ∧
    (0 < d s c (j+2) → 0 < d s b (j+2) → d s b (j+2) ≤ d s c (j+2)) := by
  have hD : ¬∃ i ≤ j, d s b (i+1) = d s c (j+2) := by
    rintro ⟨_|i,hi,he⟩
    · rw [(initial s b).2] at he
      exact hne he.symm
    · rw [hd i hi] at he
      exact (rule s c j).1 ⟨i+1,hi,he⟩
  have hA : ¬∃ i ≤ j, a s b (i+1) = a s b (j+1) + d s c (j+2) := by
    rintro ⟨i,hi,he⟩
    rw [ha i hi, ha j le_rfl, ← (stepEq s c j).1] at he
    exact (rule s c j).2.1 ⟨i,hi,he⟩
  constructor
  · intro hn
    let u := (-(d s c (j+2))).toNat
    have hu : (u:ℤ) = -(d s c (j+2)) := by dsimp [u];omega
    have he := (stepEq s c j).1
    have hp := (rule s c j).2.2.1
    have hq := ha j le_rfl
    have hh := (rule s b j).2.2.2.2.1 u (by omega) (by omega)
      (by rwa [hu, neg_neg]) (by rwa [hu, sub_neg_eq_add])
    rwa [hu, neg_neg] at hh
  · intro hp hb
    have he : ((d s c (j+2)).toNat:ℤ) = d s c (j+2) := by omega
    have hh := (rule s b j).2.2.2.2.2 (d s c (j+2)).toNat (by omega)
      (by rwa [he]) (by rwa [he]) hb
    rwa [he] at hh

theorem main : H1 → H2 → OMA.R_oeis_a257918_c2_R1.H2 := by
  intro href hexc s b hb h hh
  by_cases hs : s ≤ (8*h^2)^2
  · by_contra hfail
    have hsame : ∀ j : ℕ, (∀ i ≤ j, a s b (i+1) = a s 0 (i+1)) ∧
        (∀ i < j, d s b (i+2) = d s 0 (i+2)) := by
      intro j
      induction j with
      | zero =>
        refine ⟨?_, by simp⟩
        intro i hi
        rw [show i=0 by omega, (initial s b).1, (initial s 0).1]
      | succ j ih =>
        obtain ⟨ha,hd⟩ := ih
        have hn : d s 0 (j+2) ≠ b := by
          intro he
          have hpos : 0 < d s 0 (j+2) := by
            have := (rule s 0 j).2.2.2.1
            omega
          have hbefore : ∀ T : Finset ℕ, T ⊆ range j →
              (∀ n ∈ T, a s 0 (n+1) < a s 0 (n+2) ∧
                ∀ i ≤ n, a s 0 (i+1) ≠ a s 0 (n+1) + h) → T.card < h := by
            intro T ht hgood
            by_contra! hc
            apply hfail
            refine ⟨T,hc,?_⟩
            intro n hn
            have hnj := mem_range.mp (ht hn)
            obtain ⟨hr,hf⟩ := hgood n hn
            rw [ha n hnj.le, ha (n+1) hnj]
            exact ⟨hr,fun i hi => by rw [ha i (by omega)];exact hf i hi⟩
          have hx := hexc h s hh hs j hpos hbefore
          rw [he] at hx
          exact hfail hx
        have hc := compare_move s b 0 j ha hd hn
        have hc' := compare_move s 0 b j (fun i hi => (ha i hi).symm)
          (fun i hi => (hd i hi).symm) (rule s b j).2.2.2.1
        have he : d s b (j+2) = d s 0 (j+2) := by
          have := (rule s 0 j).2.2.2.1
          have := (rule s b j).2.2.2.1
          omega
        constructor
        · intro i hi
          rcases hi.eq_or_lt with rfl|hl
          · rw [(stepEq s b j).1, (stepEq s 0 j).1, he, ha j le_rfl]
          · exact ha i (by omega)
        · intro i hi
          rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hl
          · exact he
          · exact hd i hl
    obtain ⟨S,hc,hg⟩ := href h s hh hs
    apply hfail
    refine ⟨S,hc,?_⟩
    intro n hn
    have ha := (hsame (n+1)).1
    obtain ⟨hr,hf⟩ := hg n hn
    rw [ha n (by omega),ha (n+1) le_rfl]
    exact ⟨hr,fun i hi => by rw [ha i (by omega)]; exact hf i hi⟩
  · exact large_start s b hh hb (by omega)

end OMA.R_oeis_a257918_c2_R1_H2_R1
