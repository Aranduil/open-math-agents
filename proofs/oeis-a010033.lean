import OMAStatements.S_oeis_a010033

/-! The one-sided one-lie game (OEIS A010033) and the conjectures of M. F. Hasler.
The leading capacity equivalent is known from Cicalese–Mundici and Dumitriu–Spencer;
Spencer–Yan give a quantitative estimate. The proof below derives the capacity
estimate it needs from the game itself by a prefix strategy and a sixth moment.
The second difference is controlled by interpolating feasible first-round splits
and averaging the normalized differences in forward and backward windows. -/

/-! Cardinal states for the one-sided one-lie game. The statement and its set-valued
game definition are from the formalization by @Robertboy18. -/
namespace A010033Game

open Nat renaming mul_le_mul_right → mulNR, mul_le_mul_left → mulNL, cast_nonneg → castN, cast_ofNat → ofN, cast_add → castAdd, sub_le → subN
open Real renaming sqrt → sqrtR
open Finset renaming mem_range → memR
alias mulR := mul_le_mul_of_nonneg_right
alias mulL := mul_le_mul_of_nonneg_left
alias powR := pow_le_pow_right₀
alias powL := pow_le_pow_left₀
alias prodPos := mul_nonneg
alias succPow := pow_succ
alias reflLe := le_rfl

open OMA.S_oeis_a010033

/-- The question contains `x` candidates with no lie so far and `y` with a spent lie. -/
def Wins : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u + v ≤ 1
  | q+1, u, v => ∃ x ≤ u, ∃ y ≤ v, Wins q x y ∧ Wins q (u-x) (v-y+x)

lemma wins_of_small (q : ℕ) {u v : ℕ} (h : u+v ≤ 1) : Wins q u v := by
  induction q generalizing u v with
  | zero => exact h
  | succ q ih =>
    exact ⟨0, Nat.zero_le _, 0, Nat.zero_le _, ih (by decide), by simpa using ih h⟩

lemma wins_branches {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B)
    (q : ℕ) (T : Finset (Fin m))
    (ih : ∀ A B : Finset (Fin m), Disjoint A B → (Determines q A B ↔ Wins q A.card B.card)) :
    (Determines q (A ∩ T) (B ∩ T) ∧
      Determines q (A \ T) ((B \ T) ∪ (A ∩ T))) ↔
     (Wins q (A ∩ T).card (B ∩ T).card ∧
      Wins q (A.card - (A ∩ T).card) (B.card - (B ∩ T).card + (A ∩ T).card)) := by
  have dy : Disjoint (A ∩ T) (B ∩ T) :=
    h.mono Finset.inter_subset_left Finset.inter_subset_left
  have dn : Disjoint (A \ T) ((B \ T) ∪ (A ∩ T)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hmem
    have ⟨ha, hn⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hmem with hb | hat
    · exact Finset.disjoint_left.mp h ha (Finset.mem_sdiff.mp hb).1
    · exact hn (Finset.mem_inter.mp hat).2
  have dd : Disjoint (B \ T) (A ∩ T) :=
    Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
  rw [ih _ _ dy, ih _ _ dn, Finset.card_union_of_disjoint dd, Finset.card_sdiff,
    Finset.card_sdiff, Finset.inter_comm T A, Finset.inter_comm T B]

lemma intersect_parts {m : ℕ} {A B X Y : Finset (Fin m)}
    (h : Disjoint A B) (hx : X ⊆ A) (hy : Y ⊆ B) : A ∩ (X ∪ Y) = X := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · intro ⟨ha, hxy⟩
    rcases hxy with H | H
    · exact H
    · exact (Finset.disjoint_left.mp h ha (hy H)).elim
  · intro H
    exact ⟨hx H, Or.inl H⟩

lemma determines_iff_wins {m : ℕ} (q : ℕ) {A B : Finset (Fin m)}
    (h : Disjoint A B) : Determines q A B ↔ Wins q A.card B.card := by
  induction q generalizing A B with
  | zero => simp only [Determines, Wins, Finset.card_union_of_disjoint h]
  | succ q ih =>
    rw [Determines, Wins, Finset.card_union_of_disjoint h]
    constructor
    · rintro (hs | ⟨T, ht⟩)
      · exact wins_of_small (q+1) hs
      · exact ⟨_, Finset.card_le_card Finset.inter_subset_left, _,
          Finset.card_le_card Finset.inter_subset_left, (wins_branches h q T (λ _ _ H ↦ ih H)).mp ht⟩
    · rintro ⟨x,hx,y,hy,hyes,hno⟩
      have ⟨X,hX,cX⟩ := Finset.exists_subset_card_eq hx
      have ⟨Y,hY,cY⟩ := Finset.exists_subset_card_eq hy
      have ha := intersect_parts h hX hY
      have hb : B ∩ (X ∪ Y) = Y := by rw [Finset.union_comm, intersect_parts h.symm hY hX]
      refine Or.inr ⟨X ∪ Y,(wins_branches h q _ (λ _ _ H ↦ ih H)).mpr ?_⟩
      simpa only [ha,hb,cX,cY] using And.intro hyes hno

lemma initial_iff (q m : ℕ) :
    Determines q (Finset.univ : Finset (Fin m)) ∅ ↔ Wins q m 0 := by
  simpa using determines_iff_wins q (A := Finset.univ) (B := (∅ : Finset (Fin m))) (by simp)

lemma a_eq (q : ℕ) : a q = sSup {m : ℕ | Wins q m 0} := by
  unfold a
  congr 1
  ext m
  exact initial_iff q m

lemma wins_size_le {q u v : ℕ} (h : Wins q u v) : u + v ≤ 2^q := by
  induction q generalizing u v with
  | zero => exact h
  | succ q ih =>
    have ⟨x,hx,y,hy,hp,hn⟩ := h
    have hp' := ih hp
    have hn' := ih hn
    rw [succPow]
    omega

/-- Removing candidates, or changing an unused lie into a spent lie, only helps. -/
lemma wins_weaken {q u v u' v' : ℕ} (h : Wins q u v)
    (hu : u' ≤ u) (ht : u'+v' ≤ u+v) : Wins q u' v' := by
  induction q generalizing u v u' v' with
  | zero => exact ht.trans h
  | succ q ih =>
    have ⟨x,hx,y,hy,hp,hn⟩ := h
    refine ⟨min u' x, min_le_left _ _, min v' y, min_le_left _ _, ?_, ?_⟩
    · exact ih hp (min_le_right _ _) (add_le_add (min_le_right _ _) (min_le_right _ _))
    · apply ih hn <;> omega

lemma initial_wins_of_max (q : ℕ) : Wins q (a q) 0 := by
  rw [a_eq]
  apply Nat.sSup_mem (s := {m : ℕ | Wins q m 0})
  · exact ⟨0,wins_of_small q (by decide)⟩
  · refine ⟨2^q, ?_⟩
    intro m hm
    simpa using wins_size_le hm

lemma le_a_of_initial {q m : ℕ} (h : Wins q m 0) : m ≤ a q := by
  rw [a_eq]
  refine le_csSup ?_ h
  refine ⟨2^q, ?_⟩
  intro k hk
  simpa using wins_size_le hk



/-- Largest fresh population which can be handled together with a full
    initial population of already-spent candidates. -/
noncomputable def cutoff (q : ℕ) := sSup {j : ℕ | Wins q j (a q)}

lemma diagonal_bdd (q : ℕ) : BddAbove {j : ℕ | Wins q j (a q)} := by
  refine ⟨2^q, ?_⟩
  intro j hj
  have h := wins_size_le hj
  omega

lemma cutoff_wins (q : ℕ) : Wins q (cutoff q) (a q) := by
  apply Nat.sSup_mem (s := {j : ℕ | Wins q j (a q)})
  · exact ⟨0,wins_weaken (initial_wins_of_max q) (by omega) (by omega)⟩
  · exact diagonal_bdd q

lemma capacity_succ (q : ℕ) : a (q+1) = a q + cutoff q := by
  apply Nat.le_antisymm
  · have ⟨x,hx,y,hy,hyes,hno⟩ := initial_wins_of_max (q+1)
    have hy0 : y = 0 := by omega
    subst y
    have hxcap := le_a_of_initial hyes
    by_cases small : a (q+1) ≤ a q
    · omega
    · have hm : Wins q (a (q+1) - a q) (a q) := by
        apply wins_weaken hno <;> omega
      have hh : a (q+1) - a q ≤ cutoff q := le_csSup (diagonal_bdd q) hm
      omega
  · apply le_a_of_initial
    change ∃ x ≤ a q + cutoff q, ∃ y ≤ 0, Wins q x y ∧
      Wins q (a q + cutoff q - x) (0-y+x)
    exact ⟨a q, by omega, 0, reflLe, initial_wins_of_max q, by simpa using cutoff_wins q⟩

lemma b_zero_iff_diagonal (q : ℕ) : b q = 0 ↔ Wins q (a q) (a q) := by
  have hcap : cutoff q ≤ a q :=
    le_a_of_initial (wins_weaken (cutoff_wins q) reflLe (by omega))
  rw [b, capacity_succ, castAdd]
  constructor
  · intro h
    have he : cutoff q = a q := by omega
    simpa only [he] using cutoff_wins q
  · intro h
    have hh : a q ≤ cutoff q := le_csSup (diagonal_bdd q) h
    omega


lemma two_slots {q u v : ℕ} (hw : Wins q u v) (hu : 2 ≤ u) :
    Wins q (u-1) (v+2) := by
  induction q generalizing u v with
  | zero => change u + v ≤ 1 at hw; omega
  | succ q ih =>
    have ⟨x,hx,y,hy,hyes,hno⟩ := hw
    by_cases h : x = 0
    · subst x
      refine ⟨0, by omega, y, by omega, hyes, ?_⟩
      simp only [Nat.sub_zero, Nat.add_zero] at hno ⊢
      have hh := ih hno hu
      convert hh using 1; omega
    · refine ⟨x-1, by omega, y+1, by omega, ?_, ?_⟩
      · apply wins_weaken hyes <;> omega
      · apply wins_weaken hno <;> omega

noncomputable def spare (q u : ℕ) := sSup {v : ℕ | Wins q u v}

lemma spare_spec {q u : ℕ} (hu : u ≤ a q) : Wins q u (spare q u) := by
  apply Nat.sSup_mem (s := {v : ℕ | Wins q u v})
  · exact ⟨0, wins_weaken (initial_wins_of_max q) hu (by omega)⟩
  · refine ⟨2^q, ?_⟩
    intro v hv
    have hh := wins_size_le hv
    omega

lemma le_spare {q u v : ℕ} (hw : Wins q u v) : v ≤ spare q u := by
  apply le_csSup _ hw
  refine ⟨2^q, ?_⟩
  intro v hv
  have hh := wins_size_le hv
  omega

lemma spare_drop {q u : ℕ} (hu : u ≤ a q) (h2 : 2 ≤ u) :
    spare q u + 2 ≤ spare q (u-1) :=
  le_spare (two_slots (spare_spec hu) h2)

/-- Every feasible split gives a lower bound; a maximizing split exists. -/
lemma spare_split_lower {q i j : ℕ} (hi : i ≤ a q) (hj : j ≤ a q)
    (h : i ≤ spare q j) :
    spare q i + spare q j - i ≤ spare (q+1) (i+j) := by
  apply le_spare
  refine ⟨i, by omega, spare q i, by omega, spare_spec hi, ?_⟩
  convert spare_spec hj using 1 <;> omega

lemma spare_split_attained {q u : ℕ} (hu : u ≤ a (q+1)) :
    ∃ i j, i+j=u ∧ i ≤ a q ∧ j ≤ a q ∧ i ≤ spare q j ∧
      spare (q+1) u = spare q i + spare q j - i := by
  have ⟨i,hi,y,hy,hY,hN⟩ := spare_spec hu
  have hA := le_a_of_initial (wins_weaken hY reflLe (show i+0 ≤ i+y by omega))
  have hB := le_a_of_initial (wins_weaken hN reflLe (show u-i+0 ≤ _ by omega))
  have H := le_spare hN
  have Y := le_spare hY
  have hOK : i ≤ spare q (u-i) := by omega
  have hLower := spare_split_lower hA hB hOK
  have heq : i + (u-i) = u := by omega
  rw [heq] at hLower
  exact ⟨i,u-i,heq,hA,hB,hOK,by omega⟩

lemma spare_drop_interval {q u l : ℕ} (hu : u ≤ a q) (hl : 1 ≤ l) (hlu : l ≤ u) :
    spare q u + 2*(u-l) ≤ spare q l := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h : l = u+1
    · subst l; simp
    · have hd := spare_drop hu (show 2 ≤ u+1 by omega)
      have hp := ih (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hd
      omega

lemma terminal_splits {q i j : ℕ} (he : i+j = a (q+1))
    (hi : i ≤ a q) (hj : j ≤ a q) (hf : i ≤ spare q j) :
    j = cutoff q ∨ j = cutoff q + 1 := by
  rw [capacity_succ] at he
  by_contra! h
  have hlt : cutoff q+1 ≤ j := by omega
  have hlow := spare_drop_interval hj (show 1 ≤ cutoff q+1 by omega) hlt
  have hnext : spare q (cutoff q+1) < a q := by
    by_contra! H
    have hw : Wins q (cutoff q+1) (a q) :=
      wins_weaken (spare_spec (le_trans hlt hj)) reflLe (by omega)
    have hbad : cutoff q + 1 ≤ cutoff q := le_csSup (diagonal_bdd q) hw
    omega
  omega



lemma spare_total_mono {q l u : ℕ} (hu : u ≤ a q) (hl : l ≤ u) :
    u + spare q u ≤ l + spare q l := by
  have H := le_spare (wins_weaken (spare_spec hu) hl
    (show l + (u-l+spare q u) ≤ u+spare q u by omega))
  omega

/-- Transport a feasible split across s additional candidates. -/
lemma transport {q i j s : ℕ} (hi : i ≤ a q) (hj : j ≤ a q)
    (hf : i ≤ spare q j) (hX : i+j+s ≤ a (q+1)) :
    ∃ I J, I+J=i+j+s ∧ I ≤ a q ∧ J ≤ a q ∧ I ≤ spare q J ∧
      i ≤ I ∧ I ≤ i+2*s ∧ J ≤ j+s ∧ j ≤ J+s := by
  have ⟨v,w,hs,hv,hw,hok,_⟩ := spare_split_attained hX
  let X := i+j+s
  have hlow : X-a q ≤ w := by dsimp [X]; omega
  have hlbound := spare_total_mono hw hlow
  have hwl : X ≤ (X-a q) + spare q (X-a q) := by dsimp [X] at *; omega
  let J := max (X-a q) (j-s)
  have hJ : X ≤ J + spare q J := by
    by_cases h : j-s ≤ X-a q
    · simpa only [J, max_eq_left h] using hwl
    · have hpos : 1 ≤ j-s := by omega
      have hd := spare_drop_interval hj hpos (subN j s)
      have hh : X ≤ (j-s) + spare q (j-s) := by dsimp [X]; omega
      simpa only [J, max_eq_right (by omega : X-a q ≤ j-s)] using hh
  have jbounds : J ≤ a q ∧ J ≤ X ∧ J ≤ j+s ∧ j ≤ J+s ∧ X-a q ≤ J := by
    dsimp [J,X] at *
    omega
  exact ⟨X-J,J,by dsimp [X] at *; omega,by omega,jbounds.1,by omega,
    by dsimp [X] at *; omega,by dsimp [X] at *; omega,jbounds.2.2.1,jbounds.2.2.2.1⟩



lemma spare_holder (q x y : ℕ) (hxy : x ≤ y) (hy : y ≤ a q) :
    (spare q x : ℝ) - spare q y ≤ ((q : ℝ)+1) * sqrtR ((2:ℝ)^q * ((y:ℝ)-x)) := by
  induction q generalizing x y with
  | zero =>
    by_cases h : x=y
    · subst y; simp
    have hx := wins_size_le (spare_spec (le_trans hxy hy))
    have h1 : spare 0 x ≤ 1 := by simpa using (show spare 0 x ≤ 2^0 by omega)
    have hd : (x:ℝ)+1 ≤ y := mod_cast (show x+1 ≤ y by omega)
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
    apply Real.le_sqrt_of_sq_le
    have hmono := spare_total_mono hy hxy
    have hs : spare 0 y ≤ spare 0 x := by omega
    have hle : (spare 0 x:ℝ) ≤ 1 := mod_cast h1
    have hge : (spare 0 y:ℝ) ≤ spare 0 x := mod_cast hs
    nlinarith [prodPos (sub_nonneg.mpr hge) (show 0 ≤ 1-((spare 0 x:ℝ)-spare 0 y) by linarith [castN (α:=ℝ) (spare 0 y)])]
  | succ q ih =>
    have ⟨i,j,hs,hi,hj,hf,he⟩ := spare_split_attained (le_trans hxy hy)
    have ⟨I,J,hS,hI,hJ,hF,hiI,hI2,hJ2,hj2⟩ := transport hi hj hf (s:=y-x) (by omega)
    have hl := spare_split_lower hI hJ hF
    have heY : I+J=y := by omega
    rw [heY] at hl
    have balance : spare (q+1) x + spare q I + spare q J + i ≤
      spare (q+1) y + spare q i + spare q j + I := by omega
    have bal := (show ((spare (q+1) x:ℝ) + spare q I + spare q J + i) ≤
      spare (q+1) y + (spare q i:ℝ) + spare q j + I by exact_mod_cast balance)
    let P : ℝ := 2^q
    let R := sqrtR (2*P*((y:ℝ)-x))
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have d0 : (i:ℝ) ≤ I := mod_cast hiI
    have d2 : (I:ℝ) - i ≤ 2*((y:ℝ)-x) := by
      have H : I+2*x ≤ i+2*y := by omega
      exact_mod_cast (by linarith [show (I:ℝ)+2*x ≤ i+2*(y:ℝ) by exact_mod_cast H] : (I:ℝ)-i ≤ 2*((y:ℝ)-x))
    have boundI := wins_size_le (spare_spec hI)
    have dP : (I:ℝ)-i ≤ P := by
      have H : I ≤ 2^q := by omega
      have C : (I:ℝ) ≤ P := by dsimp [P]; exact_mod_cast H
      linarith [castN (α:=ℝ) i]
    have extra : (I:ℝ)-i ≤ R := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_le_mul dP d2 (sub_nonneg.mpr d0) hP]
    have hleft := ih i I hiI hI
    change (spare q i:ℝ)-spare q I ≤ _ * sqrtR (P*((I:ℝ)-i)) at hleft
    have hcoeff : 0 ≤ (q:ℝ)+1 := by positivity
    have both : (spare q i:ℝ)-spare q I + ((spare q j:ℝ)-spare q J) ≤ ((q:ℝ)+1)*R := by
      by_cases hg : j ≤ J
      · have hright := ih j J hg hJ
        change (spare q j:ℝ)-spare q J ≤ _ * sqrtR (P*((J:ℝ)-j)) at hright
        have d1 : (j:ℝ) ≤ J := mod_cast hg
        have total : (I:ℝ)+J+x = i+j+(y:ℝ) := mod_cast (show I+J+x=i+j+y by omega)
        have ab : sqrtR (P*((I:ℝ)-i)) + sqrtR (P*((J:ℝ)-j)) ≤ R := by
          apply Real.le_sqrt_of_sq_le
          nlinarith [Real.sq_sqrt (prodPos hP (sub_nonneg.mpr d0)), Real.sq_sqrt (prodPos hP (sub_nonneg.mpr d1)), sq_nonneg (sqrtR (P*((I:ℝ)-i)) - sqrtR (P*((J:ℝ)-j))), congrArg (P * ·) total]
        linarith [mulL ab hcoeff]
      · have mono := spare_total_mono hj (show J≤j by omega)
        have hh : (spare q j:ℝ) ≤ spare q J := mod_cast (show spare q j ≤ spare q J by omega)
        have ab : sqrtR (P*((I:ℝ)-i)) ≤ R := Real.sqrt_le_sqrt (by nlinarith [mulL d2 hP])
        linarith [mulL ab hcoeff]
    have rewriteP : (2:ℝ)^(q+1)=2*P := by simp [P,succPow,mul_comm]
    rw [rewriteP, Nat.cast_succ]
    change _ ≤ ((q:ℝ)+1+1)*R
    linarith



lemma endpoint_step (q : ℕ) (hpos : cutoff q < a q) :
    (spare (q+1) (a (q+1)) : ℝ) ≤ spare q (a q) +
      ((q:ℝ)+1)*sqrtR ((2:ℝ)^q) := by
  have ⟨i,j,he,hi,hj,hf,hh⟩ := spare_split_attained (q:=q) (le_refl (a (q+1)))
  have hsmall : spare q (cutoff q+1) < a q := by
    by_contra! H
    have hwin := wins_weaken (spare_spec (q:=q) (u:=cutoff q+1) (by omega)) reflLe
      (show (cutoff q+1) + a q ≤ (cutoff q+1) + spare q (cutoff q+1) by omega)
    have hd : cutoff q+1 ≤ cutoff q := le_csSup (diagonal_bdd q) hwin
    omega
  have adj (k : ℕ) (h : k+1 ≤ a q) :
      (spare q k : ℝ) - spare q (k+1) ≤ ((q:ℝ)+1)*sqrtR ((2:ℝ)^q) := by
    simpa using spare_holder q k (k+1) (by omega) h
  have cases := terminal_splits he hi hj hf
  rw [capacity_succ] at he
  rcases cases with hjm | hjm
  · subst j
    have : i = a q := by omega
    subst i
    have hn : spare (q+1) (a (q+1)) + spare q (cutoff q+1) ≤ spare q (a q) + spare q (cutoff q) := by omega
    have hr : (spare (q+1) (a (q+1)) : ℝ) + spare q (cutoff q+1) ≤ spare q (a q) + (spare q (cutoff q):ℝ) := mod_cast hn
    linarith [adj (cutoff q) (by omega)]
  · subst j
    have hoe : i+1 = a q := by omega
    have hn : spare (q+1) (a (q+1)) ≤ spare q i := by omega
    have hr : (spare (q+1) (a (q+1)):ℝ) ≤ spare q i := mod_cast hn
    have h := adj i (by omega)
    rw [hoe] at h
    linarith



/-- Resolve a block first, then identify the candidate inside it. -/
lemma wins_blocks {q r u v m : ℕ} (h : Wins q u v) (hm : Wins r m 0) :
    Wins (r + q) (u*m) (v*m) := by
  induction q generalizing u v with
  | zero =>
    change u+v ≤ 1 at h
    have hh := mulNR m h
    have ht : u*m + v*m ≤ m := by simpa [Nat.add_mul] using hh
    simpa using wins_weaken hm (show u*m ≤ m by omega)
      (show u*m + v*m ≤ m+0 by omega)
  | succ q ih =>
    have ⟨x,hx,y,hy,hyb,hnb⟩ := h
    refine ⟨x*m, mulNR m hx, y*m, mulNR m hy, ih hyb, ?_⟩
    simpa [Nat.sub_mul, Nat.add_mul] using ih hnb

lemma capacity_blocks (q r : ℕ) : a q * a r ≤ a (r+q) := by
  apply le_a_of_initial
  simpa using wins_blocks (initial_wins_of_max q) (initial_wins_of_max r)

lemma witness_split {q i j l r : ℕ} (hl : Wins q i l) (hr : Wins q j r)
    (hf : i ≤ r := by decide) : Wins (q+1) (i+j) (l+r-i) := by
  refine ⟨i, by omega, l, by omega, hl, ?_⟩
  convert hr using 1 <;> omega

-- Each entry gives one level of a strategy. Its base-900 digits
-- store two base-30 indices into the preceding level, least significant
-- digit first. The first strategy at each level is the desired witness.
def schedule : List ℕ :=
  [27930,
   25137000,
   45247437930,
   33004297659216627000,
   32464354063718271287081318274931,
   33595910340081726546820693020616668442731682764901,
   7514916272088236906689361526343310912859887237666909460996187466731,
   8283861094684919082663250716809581760964480491638420552612589572925806381106902832,
   11204520192369612211895676195181244261230035418648202863680349292584004690749293459896731,
   18837715583828321718824330527117196959787807191083119924453067613658879864191960824632,
   44448641208605378607361506841330834249377854637958710226644048582149440091401106876731,
   25096839798827293577950338555592857769932316416289624707608733729019194948444632,
   62921947216280735789855945603903336234029289407676444224156654099660824632,
   50428851510470460866842506166760066148003277643948528379444632,
   64976690888755109868496649539268513882798190444632,
   97866063317864867966644399813548444632,
   142329353219329936101824334632,
   52758060078908334632,
   118865664621932,
   27621932,
   32]

def result : ℕ → ℕ → ℕ × ℕ
  | 0 => λ i ↦ if i = 0 then (1,0) else (0,1)
  | q+1 =>
    let r := (List.range 30).map (result q)
    λ i ↦
      let t := schedule.getD q 0 / 900^i % 900
      let x := r.getD (t/30) (0,0)
      let y := r.getD (t%30) (0,0)
      if x.1 ≤ y.2 then (x.1+y.1,x.2+y.2-x.1) else (0,0)

lemma correct (q i : ℕ) : Wins q (result q i).1 (result q i).2 := by
  induction q generalizing i with
  | zero => simp only [result]; split <;> exact Nat.le_refl 1
  | succ q ih =>
    have get (j : ℕ) (h : j < 30) :
        ((List.range 30).map (result q)).getD j (0,0) = result q j := by
      simp [List.getD_eq_getElem?_getD, h]
    simp only [result]
    rw [get _ (by omega), get _ (by omega)]
    split
    · exact witness_split (ih _) (ih _) (by assumption)
    exact wins_of_small _ (by decide)

lemma capacity_result (q : ℕ) : (result q 0).1 ≤ a q :=
  le_a_of_initial (wins_weaken (correct q 0) reflLe (by omega))

lemma four_round_capacity : 6 ≤ a 4 := capacity_result 4

lemma four_round_propagation (n : ℕ) : 6 * a n ≤ a (n+4) :=
  (mulNR (a n) four_round_capacity).trans (capacity_blocks 4 n)


def budget : ℕ → ℕ → ℕ
  | 0,k => k+1
  | q+1,0 => 2^(q+1)
  | q+1,k+1 => budget q k + budget q (k+1)

lemma budget_valid {q u v : ℕ} (h : Wins q u v) (k : ℕ) :
    (k+1)*u+v ≤ budget q k := by
  induction q generalizing u v k with
  | zero =>
    change u+v ≤ 1 at h
    change _ ≤ k+1
    rcases Nat.eq_zero_or_pos u with hu|hu
    · subst u; simp; omega
    · have hu' : u=1 := by omega
      have hv : v=0 := by omega
      simp [hu',hv]
  | succ q ih =>
    cases k with
    | zero => simpa [budget] using wins_size_le h
    | succ k =>
      have ⟨x,hx,y,hy,hyb,hnb⟩ := h
      have H := Nat.add_le_add (ih hyb k) (ih hnb (k+1))
      have ex : (k+1+1)*u = (k+1+1)*(u-x) + ((k+1)*x+x) := by
        conv_lhs => rw [← Nat.sub_add_cancel hx]
        rw [Nat.mul_add, Nat.add_mul (k+1) 1 x, one_mul]
      change _ ≤ budget q k + budget q (k+1)
      omega

lemma strict_from_budget {q u v : ℕ} (h : Wins q u v) (k : ℕ)
    (ht : budget q k < (k+1)*u+u := by decide) : 0 < b q := by
  have hl := le_a_of_initial (wins_weaken h reflLe (show u+0 ≤ u+v by omega))
  have hc := le_a_of_initial (wins_weaken (cutoff_wins q) reflLe
    (show cutoff q+0 ≤ cutoff q + a q by omega))
  have ne : b q ≠ 0 := by
    intro he
    have hw := (b_zero_iff_diagonal q).mp he
    have hd : Wins q u u := wins_weaken hw hl (by omega)
    exact (Nat.not_lt_of_ge (budget_valid hd k)) (by omega)
  unfold b at *
  rw [capacity_succ, castAdd] at *
  omega
lemma bound (q : ℕ) (k : ℕ := [0, 0, 1, 0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6].getD q 0)
    (h : budget q k < (k+1)*(result q 0).1+(result q 0).1 := by decide +kernel) :
    0 < b q := strict_from_budget (correct q 0) k h

lemma finite_positive_2 : 0 < b 2 := bound 2
lemma finite_positive_4 : 0 < b 4 := bound 4
noncomputable def G (n : ℕ) : ℝ := 3*(n:ℝ)*sqrtR ((2:ℝ)^n)
lemma lowerG {m y : ℕ} (hv : y ≤ a m)
    (hy : 2^m * (3*m)^2 < y^2 := by decide) : G m < a m := by
  have hs : (G m)^2 < (y:ℝ)^2 := by
    rw [G, mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    exact_mod_cast hy
  have hp : 0 ≤ G m := by unfold G; positivity
  exact lt_of_lt_of_le ((sq_lt_sq₀ hp (by positivity)).mp hs) (mod_cast hv)
lemma growth (n : ℕ) (hn : 18 ≤ n) : G n < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 22
    · interval_cases n <;> exact lowerG (capacity_result _) (by decide +kernel)
    · let m := n-4
      have he : n=m+4 := by dsimp [m]; omega
      have hm : 18 ≤ m := by omega
      have h0 := ih m (by omega) hm
      have h1 : 6*(a m:ℝ) ≤ a (m+4) := mod_cast four_round_propagation m
      have h2 : sqrtR ((2:ℝ)^(m+4)) = sqrtR ((2:ℝ)^m)*4 := by
        rw [pow_add, Real.sqrt_mul (by positivity)]; norm_num
      rw [he]; dsimp [G] at h0 ⊢
      rw [h2, castAdd]; norm_num only [ofN]
      have hm' : (8:ℝ) ≤ m := mod_cast (show 8 ≤ m by omega)
      nlinarith [prodPos (sub_nonneg.mpr hm') (Real.sqrt_nonneg ((2:ℝ)^m))]

lemma finite_pos {n : ℕ} (hn : n < 18) (h1 : n ≠ 1) (h3 : n ≠ 3) : 0 < b n := by
  interval_cases n <;> first | contradiction | exact bound _

lemma cutoff_lt_of_positive {n : ℕ} (h : 0 < b n) : cutoff n < a n := by
  unfold b at h
  rw [capacity_succ, castAdd] at h
  omega

lemma endpoint_growth (n : ℕ) (hn : 4 ≤ n) :
    (spare n (a n):ℝ) ≤ G n ∧ 0 < b n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hh : n < 4
    · have he : n+1=4 := by omega
      rw [he]
      have hb := wins_size_le (spare_spec (le_refl (a 4)))
      have hb' : (spare 4 (a 4):ℝ) ≤ 16 := mod_cast (show spare 4 (a 4) ≤ 16 by omega)
      exact ⟨by norm_num [G]; linarith, finite_positive_4⟩
    · have ⟨hR,hB⟩ := ih (by omega)
      have hstep := endpoint_step n (cutoff_lt_of_positive hB)
      have hs : sqrtR ((2:ℝ)^(n+1)) = sqrtR ((2:ℝ)^n)*sqrtR 2 := by
        rw [succPow, Real.sqrt_mul (by positivity)]
      have root : (4:ℝ)/3 ≤ sqrtR 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have Hend : (spare (n+1) (a (n+1)):ℝ) ≤ G (n+1) := by
        dsimp [G] at hR ⊢
        rw [hs,Nat.cast_succ]
        have H := mulL root (show 0 ≤ 3*((n:ℝ)+1)*sqrtR ((2:ℝ)^n) by positivity)
        nlinarith [Real.sqrt_nonneg ((2:ℝ)^n)]
      refine ⟨Hend, ?_⟩
      by_cases hn' : n+1 < 18
      · exact finite_pos hn' (by omega) (by omega)
      have H : spare (n+1) (a (n+1)) < a (n+1) := by exact_mod_cast (lt_of_le_of_lt Hend (growth (n+1) (by omega)))
      have hc := le_a_of_initial (wins_weaken (cutoff_wins (n+1)) reflLe (show cutoff (n+1)+0 ≤ cutoff (n+1)+a (n+1) by omega))
      have hne : b (n+1) ≠ 0 := λ e ↦ (Nat.not_le_of_lt H) (le_spare ((b_zero_iff_diagonal _).mp e))
      unfold b at *
      rw [capacity_succ (n+1), castAdd] at hne ⊢
      omega

lemma strict_except (n : ℕ) (h1 : n ≠ 1) (h3 : n ≠ 3) : 0 < b n := by
  by_cases hn : 4 ≤ n
  · exact (endpoint_growth n hn).2
  · exact finite_pos (by omega) h1 h3
lemma zero_at_1 : b 1 = 0 := by
  apply (b_zero_iff_diagonal _).2
  have hw : Wins 1 1 1 := correct 1 0
  have H := budget_valid (initial_wins_of_max 1) 1
  change 2*a 1+0 ≤ 3 at H
  apply wins_weaken hw <;> omega
lemma zero_at_3 : b 3 = 0 := by
  apply (b_zero_iff_diagonal _).2
  have hw : Wins 3 3 3 := correct 3 0
  have H := budget_valid (initial_wins_of_max 2) 1
  change 2*a 2+0 ≤ 5 at H
  have K := finite_positive_2
  change 0 < 2*(a 2:ℤ) - (a 3:ℤ) at K
  apply wins_weaken hw <;> omega
lemma strictness_complete : (∀ n : ℕ, n ≠ 1 → n ≠ 3 → 0 < b n) ∧ b 1 = 0 ∧ b 3 = 0 :=
  ⟨strict_except,zero_at_1,zero_at_3⟩

open Filter Asymptotics

/-- Number of transcripts with fewer than k vulnerable answers. -/
def bad : ℕ → ℕ → ℕ
  | _,0 => 0
  | 0,_+1 => 1
  | n+1,k+1 => bad n k + bad n (k+1)

/-- Each removed fresh candidate can supply k+1 spent candidates, apart
from a bounded population of low-weight truthful transcripts. -/
lemma exchange {q u v : ℕ} (hw : Wins q u v) (k d : ℕ) (hd : d ≤ u - bad q k) :
    Wins q (u-d) (v+(k+1)*d) := by
  induction q generalizing k d u v with
  | zero =>
    change u+v ≤ 1 at hw
    cases k with
    | zero => change u-d + (v+1*d) ≤ 1; simp; omega
    | succ k =>
      change d ≤ u-1 at hd
      have : d=0 := by omega
      subst d; simpa [Wins] using hw
  | succ q ih =>
    cases k with
    | zero =>
      simp only [zero_add,one_mul]
      apply wins_weaken hw <;> simp [bad] at hd <;> omega
    | succ k =>
      have ⟨x,hx,y,hy,hyb,hnb⟩ := hw
      let e := min d (x - bad q k)
      let f := d-e
      have he : e ≤ x - bad q k := min_le_right _ _
      have hf : f ≤ (u-x)-bad q (k+1) := by
        change d ≤ u - (bad q k + bad q (k+1)) at hd
        dsimp [e,f]; omega
      have hef : d=e+f := by dsimp [e,f]; omega
      have sum : (k+1+1)*d = (k+1)*e+e+(k+1+1)*f := by
        conv_lhs => rw [hef,Nat.mul_add]
        rw [Nat.add_mul (k+1) 1 e,one_mul]
      have Y := ih hyb k e he
      have N := ih hnb (k+1) f hf
      refine ⟨x-e,by omega,y+(k+1)*e,by omega,Y,?_⟩
      convert N using 1 <;> omega

lemma bad_bound (q k : ℕ) : (bad q k:ℝ) ≤ (3:ℝ)^k*(4/3:ℝ)^q := by
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [bad]
    | succ k =>
      simp only [bad,Nat.cast_one,pow_zero,mul_one]
      exact one_le_pow₀ (by norm_num)
  | succ q ih =>
    cases k with
    | zero => simp [bad]; positivity
    | succ k =>
      simp only [bad,castAdd]
      have H := add_le_add (ih k) (ih (k+1))
      rw [succPow (3:ℝ) k] at H ⊢
      rw [succPow (4/3:ℝ) q]
      linarith

lemma exp_lower (q : ℕ) : (3/2:ℝ)^q ≤ 4*(a q:ℝ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q<4
    · have H : 1 ≤ a q := le_a_of_initial (wins_of_small q (by decide))
      have H' : (1:ℝ) ≤ a q := mod_cast H
      have Q : (3/2:ℝ)^q ≤ 4 := by interval_cases q <;> norm_num
      linarith
    · let m := q-4
      have he : q=m+4 := by dsimp [m]; omega
      have H := ih m (by omega)
      have K : 6*(a m:ℝ) ≤ a (m+4) := mod_cast four_round_propagation m
      rw [he,pow_add]
      norm_num
      linarith [castN (α:=ℝ) (a m)]


lemma eventually_capacity (t : ℕ) : ∀ᶠ q in atTop, t ≤ a q := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3/2:ℝ) by norm_num)
  filter_upwards [tendsto_atTop.1 hp (4*(t:ℝ))] with q hq
  change 4*(t:ℝ) ≤ (3/2:ℝ)^q at hq
  exact_mod_cast (show (t:ℝ) ≤ (a q:ℝ) by linarith [exp_lower q])

lemma eventually_bad (k : ℕ) : ∀ᶠ q in atTop, 2 * bad q k ≤ a q := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (9/8:ℝ) by norm_num)
  filter_upwards [tendsto_atTop.1 hp (8*(3:ℝ)^k)] with q hq
  change 8*(3:ℝ)^k ≤ (9/8:ℝ)^q at hq
  have h := mulR hq (show 0 ≤ (4/3:ℝ)^q by positivity)
  rw [←mul_pow, show (9/8:ℝ)*(4/3) = 3/2 by norm_num] at h
  exact_mod_cast (show (2:ℝ)*(bad q k:ℝ) ≤ (a q:ℝ) by linarith [bad_bound q k,exp_lower q])

lemma defect_estimate {q k : ℕ} (hk : 2 ≤ k) (h6 : 6 ≤ a q)
    (ha : k+1 ≤ a q) (hbad : 2*bad q k ≤ a q) :
    (↑(k+1:ℕ):ℝ)*(b q:ℝ) ≤ 2*(a q:ℝ) := by
  let t := a q/(k+1)
  have hsum : a q%(k+1)+(k+1)*t=a q := Nat.mod_add_div _ _
  have hr := Nat.mod_lt (a q) (show 0 < k+1 by omega)
  have ht : 3*t ≤ (k+1)*t := mulNR _ (by omega)
  have hfit : t+1 ≤ a q - bad q k := by omega
  have hw := exchange (initial_wins_of_max q) k (t+1) hfit
  have md : (k+1)*(t+1) = (k+1)*t+(k+1) := by rw [Nat.mul_succ]
  have hc : a q-(t+1) ≤ cutoff q := by
    apply le_csSup (show BddAbove {u : ℕ | Wins q u (a q)} from ⟨2^q, λ u hu ↦ by have H := wins_size_le (show Wins q u (a q) from hu); omega⟩)
    apply wins_weaken hw reflLe
    omega
  have hca : cutoff q ≤ a q := le_a_of_initial
    (wins_weaken (cutoff_wins q) reflLe (by omega))
  have hb : a q-cutoff q ≤ t+1 := by omega
  have hmul := mulNL (k+1) hb
  have hfinal : (k+1)*(a q-cutoff q) ≤ 2*a q := by omega
  have hid : b q = ((a q-cutoff q:ℕ):ℤ) := by
    unfold b; rw [capacity_succ, castAdd]; omega
  rw [hid]
  exact_mod_cast hfinal

/-- The first little-o clause follows using only strategies for the stated game. -/
lemma first_limit :
    (λ q ↦ (b q:ℝ)) =o[atTop] (λ q ↦ (a q:ℝ)) := by
  apply Asymptotics.isLittleO_iff.2
  intro c hc
  have ⟨m,hm⟩ := exists_nat_gt (2/c)
  let k := m+2
  have hK : 2 ≤ c*(↑(k+1:ℕ):ℝ) := by
    have H := (div_lt_iff₀ hc).mp hm
    have HH : (m:ℝ) ≤ (↑(k+1:ℕ):ℝ) := mod_cast (show m ≤ k+1 by dsimp [k]; omega)
    linarith [mulL HH (le_of_lt hc)]
  filter_upwards [eventually_bad k,eventually_capacity 6,eventually_capacity (k+1)] with q hbad h6 ha
  have bound := defect_estimate (show 2 ≤ k by dsimp [k]; omega) h6 ha hbad
  have hca : cutoff q ≤ a q := le_a_of_initial
    (wins_weaken (cutoff_wins q) reflLe (by omega))
  have hb : 0 ≤ b q := by unfold b; rw [capacity_succ,castAdd]; omega
  change ‖(b q:ℝ)‖ ≤ c*‖(a q:ℝ)‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ b q by exact_mod_cast hb),
    abs_of_nonneg (castN _)]
  by_contra! H
  have hh := mul_lt_mul_of_pos_left H (show (0:ℝ)<(↑(k+1:ℕ):ℝ) by positivity)
  nlinarith only [bound,hh,mulR hK (castN (α:=ℝ) (a q))]

lemma all_except_second_limit :
    (λ n ↦ (b n : ℝ)) =o[atTop] (λ n ↦ (a n : ℝ)) ∧
    (∀ n : ℕ, n ≠ 1 → n ≠ 3 → 0 < b n) ∧ b 1 = 0 ∧ b 3 = 0 :=
  ⟨first_limit,strictness_complete⟩


/-- A supporting line on the last three deficit lengths of the frontier. -/
def LocalLine (q : ℕ) (s E : ℝ) : Prop :=
  ∀ d : ℕ, d ≤ a q ∧ (d:ℤ) ≤ 3*b q →
    (spare q (a q-d):ℝ) ≤ (a q:ℝ)+E+s*((d:ℝ)-(b q:ℝ))

lemma cut_le (q : ℕ) : cutoff q ≤ a q :=
  le_a_of_initial (wins_weaken (cutoff_wins q) reflLe (by omega))

lemma defect_id (q : ℕ) : b q = (a q:ℤ)-cutoff q := by
  rw [b,capacity_succ,castAdd]; ring

/-- An upper supporting line at a single budget bounds the positive part of the
second difference. No bound on the optimum split is assumed. -/
lemma second_upper_of_line (q : ℕ) {s E : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E)
    (line : LocalLine q s E) (small : 4*(b q:ℝ)+2*E < a q) :
    (a q:ℝ)*(c q:ℝ) ≤ 4*(b q:ℝ)^2+3*E*(b q:ℝ) := by
  have hB : 0 ≤ b q := by rw [defect_id]; have := cut_le q; omega
  have B0 : (0:ℝ) ≤ b q := mod_cast hB
  have cId : (c q:ℝ) = 2*(b q:ℝ)-(b (q+1):ℝ) := by simp [c]
  by_cases pos : 0 < c q
  · have ⟨i,hi,v,hv,hw,hn⟩ := cutoff_wins (q+1)
    let j := cutoff (q+1)-i
    let x := a q-i
    let y := a q-j
    have hiA := le_a_of_initial (wins_weaken hw reflLe (show i+0 ≤ i+v by omega))
    have hjA : j ≤ a q := le_a_of_initial (wins_weaken hn reflLe (by dsimp [j]; omega))
    have XY : (x:ℤ)+(y:ℤ) = b q+b (q+1) := by
      rw [defect_id q,defect_id (q+1),capacity_succ q,castAdd]
      dsimp [x,y,j] at *; omega
    have X : (x:ℤ) ≤ 3*b q := by unfold c at pos; omega
    have Y : (y:ℤ) ≤ 3*b q := by unfold c at pos; omega
    have Hx := line x ⟨subN _ _,X⟩
    have Hy := line y ⟨subN _ _,Y⟩
    rw [show a q-x=i by dsimp [x]; omega] at Hx
    rw [show a q-y=j by dsimp [y]; omega] at Hy
    have hno : a (q+1)-v+i ≤ spare q j := le_spare hn
    have hyes := le_spare hw
    have R : (a (q+1):ℝ)+i ≤ spare q i + (spare q j:ℝ) := by exact_mod_cast
      (show a (q+1)+i ≤ spare q i+spare q j by omega)
    have A1 : (a (q+1):ℝ) = 2*(a q:ℝ)-(b q:ℝ) := by
      simp only [b,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]; ring
    have IX : (i:ℝ)+x=a q := mod_cast (show i+x=a q by dsimp [x]; omega)
    have XR : (x:ℝ) ≤ 3*(b q:ℝ) := mod_cast X
    have XYr : (x:ℝ)+y=(b q:ℝ)+(b (q+1):ℝ) := mod_cast XY
    have H : (a q:ℝ)-4*(b q:ℝ)-2*E ≤ s*((b (q+1):ℝ)-(b q:ℝ)) := by linarith [congrArg (s*·) XYr]
    have delta : (b q:ℝ) ≤ b (q+1) := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h.le)]
    have H0 := line 0 ⟨Nat.zero_le _,by omega⟩
    simp only [Nat.cast_zero,zero_sub,Nat.sub_zero,mul_neg] at H0
    have slope : s*(b q:ℝ) ≤ (a q:ℝ)+E := by linarith [castN (α:=ℝ) (spare q (a q))]
    have PC : (0:ℝ) < c q := mod_cast pos
    have hh := mulR slope (sub_nonneg.mpr delta)
    have h1 := mulR H B0
    nlinarith only [hh,h1,prodPos hE PC.le,cId,congrArg (E*·) cId,congrArg ((a q:ℝ)*·) cId]
  · have nn : (c q:ℝ) ≤ 0 := mod_cast (le_of_not_gt pos)
    exact (mul_nonpos_of_nonneg_of_nonpos (castN _) nn).trans (by positivity)
lemma linear_capacity (q : ℕ) : q/4+1 ≤ a q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q<4
    · have one : 1 ≤ a q := le_a_of_initial (wins_of_small q (by decide))
      omega
    · let m:=q-4
      have he : q=m+4 := by dsimp [m]; omega
      have H := ih m (by omega)
      have G := four_round_propagation m
      rw [he]; omega

lemma scaled_defect (q : ℕ) (hq : 64 ≤ q) :
    (q:ℝ)*(b q:ℝ) ≤ 64*(a q:ℝ) := by
  let k := q/32
  have K : 2 ≤ k := by dsimp [k]; omega
  have X : 16*k+18 ≤ q := by dsimp [k]; omega
  have C := linear_capacity q
  have kA : k+1 ≤ a q := by dsimp [k]; omega
  have step : (3:ℝ)^k ≤ ((9/8:ℝ)^16)^k := powL (by norm_num) (by norm_num) _
  have hh := mul_le_mul (show (8:ℝ) ≤ (9/8:ℝ)^18 by norm_num) step (by positivity) (by positivity)
  rw [←pow_mul,←pow_add] at hh
  have H : 8*(3:ℝ)^k ≤ (9/8:ℝ)^q := hh.trans (powR (by norm_num) (by omega))
  have h := mulR H (show 0 ≤ (4/3:ℝ)^q by positivity)
  rw [←mul_pow,show (9/8:ℝ)*(4/3) = 3/2 by norm_num] at h
  have HB : 2*bad q k ≤ a q := by
    exact_mod_cast (show (2:ℝ)*(bad q k:ℝ) ≤ (a q:ℝ) by linarith [bad_bound q k, exp_lower q])
  have est := defect_estimate K (by omega) kA HB
  have B : 0 ≤ b q := by rw [defect_id]; have := cut_le q; omega
  have scale : (q:ℝ) ≤ 32*(↑(k+1:ℕ):ℝ) := mod_cast (show q ≤ 32*(k+1) by dsimp [k]; omega)
  linarith [mulR scale (show (0:ℝ) ≤ b q by exact_mod_cast B)]




def Bet (x a b : ℕ) : Prop := min a b ≤ x ∧ x ≤ max a b

lemma anti_spare {q i j : ℕ} (h : i ≤ j) (hd : j ≤ a q) :
    spare q j ≤ spare q i := by
  have := spare_total_mono hd h
  omega

noncomputable def score (q : ℕ) (s : ℝ) (u : ℕ) := (spare q u:ℝ)+s*(u:ℝ)

def MixBound (q D T : ℕ) : Prop :=
  ∀ (s : ℝ) (lo hi u : ℕ), lo ≤ a q → hi ≤ a q → a q ≤ lo+D → a q ≤ hi+D →
    min lo hi ≤ u → u ≤ max lo hi →
    min (score q s lo) (score q s hi) ≤ score q s u + max s 0 * T

lemma basic_score {q lo hi u : ℕ} {s : ℝ}
    (hl : lo ≤ a q) (hh : hi ≤ a q) (hb : Bet u lo hi) :
    min (score q s lo) (score q s hi) ≤ (spare q u:ℝ) + s*(max lo hi:ℕ) := by
  have hm : max lo hi ≤ a q := max_le hl hh
  have ha : (spare q (max lo hi):ℝ) ≤ spare q u := mod_cast anti_spare hb.2 hm
  have hMin : min (score q s lo) (score q s hi) ≤ score q s (max lo hi) := by
    rcases le_total lo hi with H|H
    · rw [max_eq_right H]; exact min_le_right _ _
    · rw [max_eq_left H]; exact min_le_left _ _
  unfold score at hMin ⊢
  linarith

lemma mix_trivial (q D : ℕ) : MixBound q D (a q) := by
  intro s lo hi u hl hh _ _ h1 h2
  have h := basic_score (s:=s) hl hh ⟨h1,h2⟩
  have hm : ((max lo hi:ℕ):ℝ) ≤ a q := mod_cast max_le hl hh
  have hu : (u:ℝ) ≤ (max lo hi:ℕ) := mod_cast h2
  unfold score at h ⊢
  by_cases hS : 0 ≤ s
  · rw [max_eq_left hS]
    linarith [mulL hm hS,prodPos hS (castN (α:=ℝ) u)]
  · rw [max_eq_right (le_of_not_ge hS),zero_mul,add_zero]
    linarith [mul_le_mul_of_nonpos_left hu (le_of_not_ge hS)]

lemma splice_rectangle (L R : ℕ → ℝ) (E : ℝ)
    {i0 i1 j0 j1 z : ℕ} {C : ℝ}
    (start : C ≤ L i0+R j0) (finish : C ≤ L i1+R j1)
    (hz : Bet z (i0+j0) (i1+j1))
    (LI : ∀ i, Bet i i0 i1 → min (L i0) (L i1) ≤ L i+E)
    (RJ : ∀ j, Bet j j0 j1 → min (R j0) (R j1) ≤ R j+E) :
    ∃ i j, Bet i i0 i1 ∧ Bet j j0 j1 ∧ i+j=z ∧ C ≤ L i+R j+E := by
  have left (j : ℕ) (hj : Bet j j0 j1) (a0 : C ≤ L i0+R j) (a1 : C ≤ L i1+R j)
      (hz' : Bet z (i0+j) (i1+j)) : ∃ i j, Bet i i0 i1 ∧ Bet j j0 j1 ∧ i+j=z ∧ C ≤ L i+R j+E := by
    have hi : Bet (z-j) i0 i1 := by unfold Bet at *; omega
    have he : z-j+j=z := by unfold Bet at *; omega
    have H : C-R j ≤ min (L i0) (L i1) := le_min (by linarith) (by linarith)
    exact ⟨_,j,hi,hj,he,by linarith [LI (z-j) hi]⟩
  have right (i : ℕ) (hi : Bet i i0 i1) (a0 : C ≤ L i+R j0) (a1 : C ≤ L i+R j1)
      (hz' : Bet z (i+j0) (i+j1)) : ∃ i j, Bet i i0 i1 ∧ Bet j j0 j1 ∧ i+j=z ∧ C ≤ L i+R j+E := by
    have hj : Bet (z-i) j0 j1 := by unfold Bet at *; omega
    have he : i+(z-i)=z := by unfold Bet at *; omega
    have H : C-L i ≤ min (R j0) (R j1) := le_min (by linarith) (by linarith)
    exact ⟨i,_,hi,hj,he,by linarith [RJ (z-i) hj]⟩
  by_cases m : C ≤ L i1+R j0
  · by_cases h : Bet z (i0+j0) (i1+j0)
    · exact left j0 (by unfold Bet; omega) start m h
    · exact right i1 (by unfold Bet; omega) m finish (by unfold Bet at *; omega)
  · have M : C ≤ L i0+R j1 := by linarith
    by_cases h : Bet z (i0+j0) (i0+j1)
    · exact right i0 (by unfold Bet; omega) start M h
    · exact left j1 (by unfold Bet; omega) M finish (by unfold Bet at *; omega)

lemma repair {q i j D : ℕ} (hi : i ≤ a q) (hj : j ≤ a q)
    (shortage : i ≤ spare q j+D) (k : ℕ) :
    ∃ j' ≤ j, i ≤ spare q j' ∧ j ≤ j'+(bad q k + D/(k+1)+1) := by
  let t := D/(k+1)+1
  by_cases h : bad q k+t ≤ j
  · have hw := exchange (spare_spec hj) k t (by omega)
    have hr := Nat.mod_lt D (show 0<k+1 by omega)
    have hd := Nat.mod_add_div D (k+1)
    have hmul : (k+1)*t=(k+1)*(D/(k+1))+(k+1) := Nat.mul_succ _ _
    have hh := le_spare hw
    exact ⟨j-t,subN _ _,by omega,by dsimp [t]; omega⟩
  · have h0 : Wins q 0 i := wins_weaken (initial_wins_of_max q) (Nat.zero_le _) (by omega)
    exact ⟨0,Nat.zero_le _,le_spare h0,by dsimp [t] at h; omega⟩


lemma mix_step {q D D' T : ℕ} (hD : 2*a q+D ≤ a (q+1)+D')
    (ih : MixBound q D' T) (k : ℕ) :
    MixBound (q+1) D (T+(bad q k+D'/(k+1)+1)) := by
  intro s lo hi u hl hh nd0 nd1 hu0 hu1
  let H := bad q k+D'/(k+1)+1
  let C := min (score (q+1) s lo) (score (q+1) s hi)
  change C ≤ score (q+1) s u+max s 0*(↑(T+H:ℕ):ℝ)
  have hs0 : C ≤ (spare (q+1) u:ℝ)+s*(max lo hi:ℕ) :=
    basic_score hl hh ⟨hu0,hu1⟩
  by_cases hs : 0 ≤ s
  · rw [max_eq_left hs,castAdd]
    by_cases near : max lo hi ≤ u+H
    · have HM : ((max lo hi:ℕ):ℝ) ≤ (u:ℝ)+H := mod_cast near
      change C ≤ (spare (q+1) u:ℝ)+s*u+s*((T:ℝ)+H)
      linarith [mulL HM hs,prodPos hs (castN (α:=ℝ) T)]
    have ⟨i0,j0,h0,hi0,hj0,hf0,hw0⟩ := spare_split_attained hl
    have ⟨i1,j1,h1,hi1,hj1,hf1,hw1⟩ := spare_split_attained hh
    have sc {i j w : ℕ} (he : i+j=w) (hf : i ≤ spare q j)
        (hw : spare (q+1) w=spare q i+spare q j-i) :
        score (q+1) s w = score q (s-1) i + score q s j := by
      have hW : (spare (q+1) w:ℝ)+i=spare q i+(spare q j:ℝ) := by exact_mod_cast
        (show spare (q+1) w+i=spare q i+spare q j by omega)
      have ew : (w:ℝ)=i+(j:ℝ) := mod_cast he.symm
      unfold score
      linarith [congrArg (s*·) ew]
    have SL : C ≤ score q (s-1) i0+score q s j0 := (min_le_left _ _).trans_eq (sc h0 hf0 hw0)
    have SR : C ≤ score q (s-1) i1+score q s j1 := (min_le_right _ _).trans_eq (sc h1 hf1 hw1)
    have M : max (s-1) 0 ≤ s := max_le (by linarith) hs
    have ⟨i,j,hbi,hbj,hz,profit⟩ := splice_rectangle (score q (s-1)) (score q s) (s*T) SL SR
      (show Bet (u+H) (i0+j0) (i1+j1) by unfold Bet; rw [h0,h1]; exact ⟨hu0.trans (Nat.le_add_right u H), le_of_lt (lt_of_not_ge near)⟩)
      (λ z hz ↦ (ih (s-1) i0 i1 z hi0 hi1 (by omega) (by omega) hz.1 hz.2).trans
        (add_le_add reflLe (mulR M (castN _))))
      (λ z hz ↦ by simpa only [max_eq_left hs] using ih s j0 j1 z hj0 hj1 (by omega) (by omega) hz.1 hz.2)
    have hiA : i ≤ a q := hbi.2.trans (max_le hi0 hi1)
    have hjA : j ≤ a q := hbj.2.trans (max_le hj0 hj1)
    have shortage : i ≤ spare q j+D' := by
      have ha := anti_spare hbj.2 (max_le hj0 hj1)
      rcases le_total j0 j1 with h|h
      · rw [max_eq_right h] at ha; omega
      · rw [max_eq_left h] at ha; omega
    have ⟨j',hj',fit,loss⟩ := repair hiA hjA shortage k
    change j ≤ j'+H at loss
    have hj'A := hj'.trans hjA
    have win := witness_split (spare_spec hiA) (spare_spec hj'A) fit
    have total := le_a_of_initial (wins_weaken win reflLe (by omega))
    have mono := anti_spare (show u ≤ i+j' by omega) total
    have S := spare_split_lower hiA hj'A fit
    have V := anti_spare hj' hjA
    have hW : (spare q i:ℝ)+spare q j ≤ spare (q+1) u+(i:ℝ) := by exact_mod_cast
      (show spare q i+spare q j ≤ spare (q+1) u+i by omega)
    have ez : (i:ℝ)+j=(u:ℝ)+H := mod_cast hz
    unfold score at profit
    change C ≤ (spare (q+1) u:ℝ)+s*u+s*((T:ℝ)+H)
    linarith [congrArg (s*·) ez]
  · rw [max_eq_right (le_of_not_ge hs),zero_mul,add_zero]
    change C ≤ (spare (q+1) u:ℝ)+s*u
    linarith [mul_le_mul_of_nonpos_left (show (u:ℝ) ≤ (max lo hi:ℕ) by exact_mod_cast hu1) (le_of_not_ge hs)]




noncomputable def defect (q : ℕ) : ℕ := a q-cutoff q
lemma cutoff_le_capacity (q : ℕ) : cutoff q  ≤  a q :=
  le_a_of_initial (wins_weaken (cutoff_wins q) reflLe (by omega))
lemma defect_cast (q : ℕ) : (defect q:ℤ)=b q := by
  rw [defect,Nat.cast_sub (cutoff_le_capacity q),b,capacity_succ,castAdd]; ring
lemma defect_sum (q : ℕ) : a (q+1)+defect q=2*a q := by
  unfold defect; rw [capacity_succ]; have := cutoff_le_capacity q; omega
lemma before_cutoff {q d : ℕ} (h : d  <  defect q) : spare q (a q-d)  <  a q := by
  by_contra! hn
  have hw := wins_weaken (spare_spec (q:=q) (u:=a q-d) (subN _ _)) reflLe
    (show a q-d+a q  ≤  a q-d+spare q (a q-d) by omega)
  have hle : a q-d  ≤  cutoff q := by
    apply le_csSup (show BddAbove {u : ℕ | Wins q u (a q)} from ⟨2^q,λ u hu ↦ by
      have H := wins_size_le (show Wins q u (a q) from hu); omega⟩)
    exact hw
  unfold defect at h; omega

/-- A line through (M,A), chosen by the tightest point to its left. -/
lemma supporting {F : ℕ  →  ℝ} {A : ℝ} {M Z U : ℕ}
    (hM : 0 < M) (hZ : M ≤ Z) (hFin : ∀ d ≤ Z, F d  <  A)
    (hpair : ∀ x < M, ∀ y, Z ≤ y  →  y ≤ U  →  ∀ s : ℝ, 0 ≤ s  → 
      min (F x-s*x) (F y-s*y)  ≤  F Z - s*M) (hzero : 0 ≤ F 0) :
    ∃ s : ℝ, 0 ≤ s  ∧  s*M ≤ A  ∧  ∀ d ≤ U, F d  ≤  A+s*((d:ℝ)-M) := by
  let price := λ x : ℕ => (A-F x)/((M:ℝ)-x)
  have ⟨x,hx,hm⟩ := Finset.exists_min_image (Finset.range M) price
    ⟨0,memR.mpr hM⟩
  have hxM := memR.mp hx
  have pos (y : ℕ) (hy : y < M) : (0:ℝ) < (M:ℝ)-y :=
    sub_pos.mpr (mod_cast hy)
  have sN : 0  ≤  price x := div_nonneg (sub_nonneg.mpr (le_of_lt (hFin x (by omega)))) (le_of_lt (pos x hxM))
  have eq : price x*((M:ℝ)-x)=A-F x := by
    exact div_mul_cancel₀ _ (ne_of_gt (pos x hxM))
  have below (d : ℕ) (hd : d < M) : F d  ≤  A+price x*((d:ℝ)-M) := by
    have HH := hm d (memR.mpr hd)
    have LL := (le_div_iff₀ (pos d hd)).mp HH
    linarith
  refine ⟨price x,sN,by have H := below 0 hM; simp only [Nat.cast_zero,zero_sub,mul_neg] at H; linarith,?_⟩
  intro d hd
  by_cases l : d < M
  · exact below d l
  by_cases l2 : d ≤ Z
  · have pos' : (0:ℝ) ≤ (d:ℝ)-M := mod_cast (sub_nonneg.mpr (show (M:ℝ)  ≤  (d:ℝ) by exact_mod_cast le_of_not_gt l))
    linarith [hFin d l2,prodPos sN pos']
  have hh := hpair x hxM d (by omega) hd (price x) sN
  rcases min_le_iff.mp hh with h|h <;> linarith [hFin Z reflLe]

lemma line_from_mix {q T : ℕ} (mix : MixBound q (3*defect q) T)
    (hbig : T+1 < defect q) :
    ∃ s : ℝ, 0 ≤ s  ∧  s*(↑(defect q-(T+1):ℕ):ℝ)  ≤  a q  ∧ 
      LocalLine q s (s*(↑(T+1:ℕ):ℝ)) := by
  let B := defect q
  let Z := B-1
  let M := B-(T+1)
  let U := min (3*B) (a q)
  let F := λ d : ℕ => (spare q (a q-d):ℝ)
  have Bcap : B  ≤  a q := subN _ _
  have hz : Z+1=B := by dsimp [Z,B]; omega
  have hm : M+T=Z := by dsimp [M,Z,B]; omega
  have up : U ≤ a q := min_le_right _ _
  have fu (d : ℕ) (hd : d ≤ Z) : F d  <  a q := by
    dsimp [F]
    exact_mod_cast before_cutoff (show d < defect q by dsimp [B] at hz; omega)
  have pair : ∀ x < M, ∀ y, Z ≤ y  →  y ≤ U  →  ∀ s : ℝ, 0 ≤ s  → 
      min (F x-s*x) (F y-s*y)  ≤  F Z-s*M := by
    intro x hx y hy yu s hs
    have HH := mix s (a q-x) (a q-y) (a q-Z) (subN _ _) (subN _ _)
      (by dsimp [B] at hz; omega) (by have := min_le_left (3*B) (a q); change y ≤ min (3*B) (a q) at yu; dsimp [B] at *; omega)
      (by omega) (by omega)
    have ex (v : ℕ) (hv : v ≤ a q) : score q s (a q-v) = F v-s*v+s*(a q) := by
      unfold score; dsimp [F]; rw [Nat.cast_sub hv]; ring
    rw [ex x (by omega),ex y (by omega),ex Z (by omega),max_eq_left hs,
      min_add_add_right] at HH
    have hzm : (Z:ℝ)=M+(T:ℝ) := mod_cast hm.symm
    linarith [congrArg (s*·) hzm]
  have ⟨s,hs,sm,hmj⟩ := supporting (M:=M) (Z:=Z) (U:=U)
    (by dsimp [M,B]; omega) (by omega) fu pair (castN _)
  refine ⟨s,hs,sm,?_⟩
  intro d ⟨hd,hdb⟩
  have castB : (B:ℤ)=b q := defect_cast q
  have val := hmj d (le_min (by omega) hd)
  have eqM : (M:ℝ)+(↑(T+1:ℕ):ℝ)=(b q:ℝ) := mod_cast (show (M:ℤ)+(↑(T+1:ℕ):ℤ)=b q by omega)
  change F d  ≤  _
  linarith [congrArg (s*·) eqM]


lemma second_bound {q T : ℕ} (mix : MixBound q (3 * defect q) T)
    (small : 16 * defect q < a q) :
    (a q : ℝ) * (c q : ℝ) ≤ 4 * (b q : ℝ)^2 + 12 * (a q : ℝ) * (↑(T+1:ℕ):ℝ) := by
  have castB (n : ℕ) : (defect n : ℝ) = (b n : ℝ) := mod_cast defect_cast n
  have nonneg (n : ℕ) : (0:ℝ) ≤ b n := (castN (defect n)).trans_eq (castB n)
  have cap : (0:ℝ) ≤ a q := castN _
  have tpos : (0:ℝ) ≤ (↑(T+1:ℕ):ℝ) := castN _
  have C : (c q : ℝ) = 2 * (b q : ℝ) - (b (q+1):ℝ) := by simp [c]
  have smallR : 16 * (b q:ℝ) < a q := by rw [←castB]; exact_mod_cast small
  by_cases short : defect q ≤ 6 * (T+1)
  · have sh : (b q:ℝ) ≤ 6 * (↑(T+1:ℕ):ℝ) := by rw [←castB]; exact_mod_cast short
    have csmall : (c q:ℝ) ≤ 12 * (↑(T+1:ℕ):ℝ) := by linarith [nonneg (q+1)]
    nlinarith only [mulL csmall cap, sq_nonneg (b q:ℝ)]
  · have ht : T+1 < defect q := by omega
    have ⟨s,hs,sm,line⟩ := line_from_mix mix ht
    rw [Nat.cast_sub ht.le,castB] at sm
    have ratio : 6 * (↑(T+1:ℕ):ℝ) ≤ b q := by rw [←castB]; exact_mod_cast le_of_lt (lt_of_not_ge short)
    have weighted := mulL ratio hs
    have w : s * (↑(T+1:ℕ):ℝ) ≤ (a q:ℝ)/5 := by linarith
    have coeff : s * (b q:ℝ) ≤ 2 * (a q:ℝ) := by linarith
    have active : 4 * (b q:ℝ) + 2 * (s * (↑(T+1:ℕ):ℝ)) < a q := by linarith
    have base := second_upper_of_line q hs (prodPos hs tpos) line active
    nlinarith only [base,mulR coeff tpos,prodPos cap tpos]



lemma scaled_defect_nat (q : ℕ) (h : 64 ≤ q) : q * defect q ≤ 64 * a q := by
  have H := scaled_defect q h
  have E : (defect q : ℝ) = (b q : ℝ) := mod_cast defect_cast q
  rw [← E] at H
  exact_mod_cast H

lemma growth_late {m : ℕ} (hm : 128 ≤ m) : 3 * a m ≤ 2 * a (m+1) := by
  have sc := scaled_defect_nat m (by omega)
  have hi := (mulNR (defect m) hm).trans sc
  have eq := defect_sum m
  omega

lemma bad_mono_left (k : ℕ) : Monotone (λ m ↦ bad m k) := by
  apply monotone_nat_of_le_succ
  intro m
  cases k with
  | zero => simp [bad]
  | succ k => simp only [bad]; omega

lemma mix_le {m D t t' : ℕ} (ih : MixBound m D t) (ht : t ≤ t') : MixBound m D t' := by
  intro s lo hi u hl hh dl dh h0 h1
  apply (ih s lo hi u hl hh dl dh h0 h1).trans
  exact add_le_add reflLe (mulL (show (t:ℝ) ≤ t' by exact_mod_cast ht) (le_max_right _ _))

/-- The slack of interpolating from a terminal horizon p to n. -/
noncomputable def horizonSlack (p n : ℕ) : ℕ :=
  a p + (n-p) * (bad n (p/32) + (320 * a n/p)/(p/32+1) + 1)

lemma mix_horizon {p n : ℕ} (hp : 128 ≤ p) (hpn : p ≤ n) :
    MixBound n (3 * defect n) (horizonSlack p n) := by
  let k := p/32
  let H := bad n k + (320 * a n/p)/(k+1)+1
  have interpolate (m : ℕ) (hm : p ≤ m) (hn : m ≤ n) (D : ℕ)
      (budget : p*D + 128*a m ≤ 320*a n) : MixBound m D (a p + (m-p)*H) := by
    induction m,hm using Nat.le_induction generalizing D with
    | base => simpa using mix_trivial p D
    | succ m hm ih =>
      have sc := scaled_defect_nat m (by omega)
      have incline := growth_late (m:=m) (by omega)
      have db := (mulNR (defect m) hm).trans sc
      have next : p*(D+defect m)+128*a m ≤ 320*a n := by
        rw [Nat.mul_add]; omega
      have cost : D+defect m ≤ 320*a n/p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
        (by rw [Nat.mul_comm]; omega)
      have step := mix_step (q:=m) (D:=D) (D':=D+defect m) (by have := defect_sum m; omega)
        (ih (by omega) _ next) k
      apply mix_le step
      have bc := bad_mono_left k (show m ≤ n by omega)
      have dc : (D+defect m)/(k+1) ≤ (320*a n/p)/(k+1) := Nat.div_le_div_right cost
      have len : m+1-p=m-p+1 := by omega
      rw [len,Nat.add_mul,one_mul]
      dsimp [H] at *
      omega
  apply interpolate n hpn reflLe
  have scale := (mulNR (defect n) hpn).trans (scaled_defect_nat n (by omega))
  rw [show p*(3*defect n)=3*(p*defect n) by ring]
  omega

lemma second_horizon {p n : ℕ} (hp : 128 ≤ p) (hpn : p ≤ n) (hn : 1024 < n) :
    (a n : ℝ) * (c n : ℝ) ≤ 4 * (b n : ℝ)^2 + 12 * (a n : ℝ) * (↑(horizonSlack p n+1:ℕ):ℝ) := by
  apply second_bound (mix_horizon hp hpn)
  have h := scaled_defect_nat n (by omega)
  have one : 1 ≤ a n := le_a_of_initial (wins_of_small n (by decide))
  by_cases z : defect n=0
  · omega
  have strict := Nat.mul_lt_mul_of_pos_right hn (Nat.pos_of_ne_zero z)
  omega


/-- The largest spent population at any feasible fresh count satisfies this budget. -/
lemma spare_reserve {n u : ℕ} (hu : u ≤ a n) :
    2^n ≤ spare n u + (n+1)*u := by
  induction n generalizing u with
  | zero =>
    have w : Wins 0 u (1-u) := by
      have sz := wins_size_le (spare_spec hu)
      change u+(1-u) ≤ 1
      norm_num at sz; omega
    have z := le_spare w
    simpa using (show 1 ≤ spare 0 u + u by omega)
  | succ n ih =>
    have ⟨i,j,eq,hi,hj,ok,ws⟩ := spare_split_attained hu
    have h1 := ih hi
    have h2 := ih hj
    have mult : (n+1+1)*u=(n+1)*i+(n+1)*j+u := by rw [←eq]; ring
    rw [mult,succPow]
    omega

def countLeaves (r : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  match r with
  | 0 => f j
  | r+1 => countLeaves r f j + countLeaves r f (j+1)

/-- A first stage asks for the fixed truthful countLeaves, followed by any adaptive
suffix strategy. The integer j counts received no answers. -/
lemma prefix_strategy {t : ℕ} {f : ℕ → ℕ}
    (ends : ∀ j, Wins t (f j) (j*f (j-1))) (r j : ℕ) :
    Wins (t+r) (countLeaves r f j) (j*countLeaves r f (j-1)) := by
  induction r generalizing j with
  | zero => exact ends j
  | succ r ih =>
    change Wins (t+r+1) (countLeaves r f j + countLeaves r f (j+1))
      (j*(countLeaves r f (j-1) + countLeaves r f (j-1+1)))
    have hj : j*countLeaves r f (j-1+1) = j*countLeaves r f j := by cases j <;> simp
    rw [Nat.mul_add,hj]
    refine ⟨countLeaves r f j,by omega,j*countLeaves r f (j-1),by omega,ih j,?_⟩
    simpa [Nat.add_mul] using (ih (j+1))

lemma prefix_cut (r j h m : ℕ) :
    countLeaves r (λ z ↦ if z ≤ h then m else 0) j = bad r (h+1-j)*m := by
  induction r generalizing j with
  | zero =>
    change (if j ≤ h then m else 0) = bad 0 (h+1-j)*m
    by_cases le : j ≤ h
    · rw [if_pos le,show h+1-j=(h-j)+1 by omega]; simp [bad]
    · rw [if_neg le,show h+1-j=0 by omega]; simp [bad]
  | succ r ih =>
    simp only [countLeaves,ih]
    by_cases le : j ≤ h
    · rw [show h+1-j=(h-j)+1 by omega,show h+1-(j+1)=h-j by omega]
      simp [bad,Nat.add_mul,Nat.add_comm]
    · rw [show h+1-j=0 by omega,show h+1-(j+1)=0 by omega]; simp [bad]

lemma prefix_capacity {q t h m : ℕ} (fresh : m ≤ a t) (budget : (t+h+2)*m ≤ 2^t) :
    bad q (h+1)*m ≤ a (t+q) := by
  let f := λ (j : ℕ) => if j ≤ h then m else 0
  have ends (j : ℕ) : Wins t (f j) (j*f (j-1)) := by
    have jf : f j ≤ m := by dsimp [f]; split <;> omega
    have jp : j*f (j-1) ≤ (h+1)*m := by
      dsimp [f]; split
      · rename_i e; exact mulNR m (by omega)
      · simp
    have hd := spare_reserve (n:=t) (u:=f j) (jf.trans fresh)
    have wa := spare_spec (q:=t) (jf.trans fresh)
    have cap : (t+h+2)*m=(t+1)*m+(h+1)*m := by ring
    have sm := mulNL (t+1) jf
    apply wins_weaken wa reflLe
    omega
  have w := prefix_strategy ends q 0
  simp only [zero_mul] at w
  have hc := le_a_of_initial w
  dsimp [f] at hc
  simpa only [prefix_cut,Nat.sub_zero] using hc

/-- An upper bound using all but the low-weight truthful transcripts. -/
lemma tail_capacity (q k : ℕ) : (k+1)*(a q-bad q k) ≤ 2^q := by
  have w := exchange (initial_wins_of_max q) k (a q-bad q k) reflLe
  have sz := wins_size_le w
  omega



def mass6 (r : ℕ) (x : ℤ) : ℤ :=
  2^r * (x^6 + 15*(r:ℤ)*x^4 + (45*(r:ℤ)^2-30*r)*x^2 +
    15*(r:ℤ)^3-30*(r:ℤ)^2+16*r)

lemma mass6_step (r : ℕ) (x : ℤ) :
    mass6 (r+1) x = mass6 r (x-1)+mass6 r (x+1) := by
  unfold mass6
  push_cast
  rw [succPow]
  ring

lemma bad_walk (r k j : ℕ) :
    bad (r+1) (k-j) = bad r (k-j)+bad r (k-(j+1)) := by
  by_cases h : j < k
  · rw [show k-j=(k-(j+1))+1 by omega,bad,Nat.add_comm]
  · rw [show k-j=0 by omega,show k-(j+1)=0 by omega]; simp [bad]

lemma walk_tail (q k d : ℕ)
    (leaf : ∀ j < k, (d:ℤ)^6 ≤ (2*(j:ℤ)-q)^6) (r j : ℕ) :
    (bad r (k-j):ℤ)*(d:ℤ)^6 ≤ mass6 r (2*j+(r:ℤ)-q) := by
  induction r generalizing j with
  | zero =>
    by_cases hit : j < k
    · rw [show k-j=(k-(j+1))+1 by omega]
      simpa [bad,mass6] using leaf j hit
    · rw [show k-j=0 by omega]
      simpa [bad,mass6] using (show (0:ℤ) ≤ (2*(j:ℤ)-q)^6 by positivity)
  | succ r ih =>
    rw [bad_walk r k j,mass6_step,castAdd,add_mul]
    have le := add_le_add (ih j) (ih (j+1))
    have el : 2*(j:ℤ)+(↑(r+1:ℕ):ℤ)-q-1=2*(j:ℤ)+r-q := by push_cast; ring
    have er : 2*(j:ℤ)+(↑(r+1:ℕ):ℤ)-q+1=2*(↑(j+1:ℕ):ℤ)+r-q := by push_cast; ring
    rw [el,er]; exact le

lemma low_tail_six {q k d : ℕ} (hq : 1 ≤ q) (hk : 2*k+d ≤ q+2) :
    (bad q k:ℤ)*(d:ℤ)^6 ≤ (2:ℤ)^q * (15*(q:ℤ)^3) := by
  have bound (j : ℕ) (hj : j < k) : (d:ℤ)^6 ≤ (2*(j:ℤ)-q)^6 := by
    have h : (d:ℤ) ≤ (q:ℤ)-2*j := by omega
    have P := powL (castN (α:=ℤ) d) h 6
    rw [show (2*(j:ℤ)-q)^6=((q:ℤ)-2*j)^6 by ring]
    exact P
  have H := walk_tail q k d bound q 0
  simp [mass6] at H
  have Q : (1:ℤ) ≤ q := mod_cast hq
  have excess : 15*(q:ℤ)^3-30*(q:ℤ)^2+16*q ≤ 15*(q:ℤ)^3 := by
    nlinarith only [prodPos (sub_nonneg.mpr Q) (castN (α:=ℤ) q),castN (α:=ℤ) q]
  exact H.trans (mulL excess (by positivity))

lemma bad_full (q : ℕ) : ∀ k, q < k → bad q k = 2^q := by
  induction q with
  | zero => intro k hk; cases k <;> simp_all [bad]
  | succ q ih =>
    intro k hk; cases k with
    | zero => omega
    | succ k =>
      rw [bad,ih k (by omega),ih (k+1) (by omega),succPow]; omega

lemma bad_reflect {q k l : ℕ} (h : k+l=q+1) : bad q k+bad q l=2^q := by
  induction q generalizing k l with
  | zero =>
    have hk : k ≤ 1 := by omega
    have hl : l ≤ 1 := by omega
    interval_cases k <;> interval_cases l <;> first | rfl | omega
  | succ q ih =>
    cases k with
    | zero => rw [bad,zero_add,bad_full]; omega
    | succ k =>
      cases l with
      | zero => rw [bad,add_zero,bad_full]; omega
      | succ l =>
        have I := ih (k:=k) (l:=l+1) (by omega)
        have J := ih (k:=k+1) (l:=l) (by omega)
        simp only [bad,succPow]; omega



noncomputable def density (q : ℕ) : ℝ := (a q:ℝ)/2^q
noncomputable def tailMass (q k : ℕ) : ℝ := (bad q k:ℝ)/2^q

lemma tail_nonneg (q k : ℕ) : 0 ≤ tailMass q k := by unfold tailMass; positivity
lemma density_nonneg (q : ℕ) : 0 ≤ density q := by unfold density; positivity

lemma tail_moment {q k d : ℕ} (hq : 1 ≤ q) (hk : 2*k+d ≤ q+2) :
    tailMass q k * (d:ℝ)^6 ≤ 15*(q:ℝ)^3 := by
  have H : (bad q k:ℝ)*(d:ℝ)^6 ≤ (2:ℝ)^q * (15*(q:ℝ)^3) := mod_cast low_tail_six hq hk
  unfold tailMass; rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma density_upper {n k : ℕ} :
    (↑(k+1:ℕ):ℝ)*(density n - tailMass n k) ≤ 1 := by
  have hd : a n ≤ (a n-bad n k)+bad n k := by omega
  have hN := mulNL (k+1) hd
  rw [Nat.mul_add] at hN
  have H : (k+1)*a n ≤ 2^n + (k+1)*bad n k := by linarith only [hN,tail_capacity n k]
  have R : (↑(k+1:ℕ):ℝ)*(a n:ℝ) ≤ (2:ℝ)^n+(↑(k+1:ℕ):ℝ)*(bad n k:ℝ) := mod_cast H
  unfold density tailMass
  rw [←sub_div,←mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma density_lower {q t h l m : ℕ} (split : h+l=q) (fresh : m ≤ a t)
    (budget : (t+h+2)*m ≤ 2^t) :
    (1-tailMass q l)*((m:ℝ)/2^t) ≤ density (t+q) := by
  have count := bad_reflect (q:=q) (k:=h+1) (l:=l) (by omega)
  have R : (bad q (h+1):ℝ)+(bad q l:ℝ)=(2:ℝ)^q := mod_cast count
  have cap := prefix_capacity (q:=q) fresh budget
  have C : (bad q (h+1):ℝ)*m ≤ a (t+q) := mod_cast cap
  have eq : 1-tailMass q l = (bad q (h+1):ℝ)/2^q := by
    unfold tailMass; apply (eq_div_iff (by positivity)).2
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  rw [eq,div_mul_div_comm,density,pow_add,mul_comm ((2:ℝ)^q)]
  exact div_le_div_of_nonneg_right C (by positivity)

lemma upper_trans {f p n k e : ℝ} (hp : 0 ≤ p)
    (he : e ≤ 1/4) (hn : 0 ≤ n) (ne : 0 ≤ e)
    (scale : (1-e)*n ≤ 2*k) (tail : n*p ≤ e)
    (upper : k*(f-p) ≤ 1) : n*f ≤ 2+5*e := by
  have hp1 : 0 ≤ 1-e := by linarith
  have U : (1-e)*n*f ≤ 2+((1-e)*n)*p := by
    rcases le_total p f with h|h
    · nlinarith only [mulR scale (sub_nonneg.mpr h),upper]
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (prodPos hp1 hn) (sub_nonpos.mpr h)]
  have wt : (1-e)*(n*p) ≤ n*p := by nlinarith only [prodPos ne (prodPos hn hp)]
  have hi : (1-e)*(2+5*e) ≥ 2+e := by nlinarith only [prodPos ne (show 0 ≤ 2-5*e by linarith)]
  by_contra! contra
  nlinarith only [mul_lt_mul_of_pos_left contra (show 0 < 1-e by linarith),U,wt,tail,hi]

lemma lower_trans {f v p n z R e : ℝ} (he : 0 ≤ e) (small : e ≤ 1/2) (hv : 0 ≤ v) (nN : 0 ≤ n)
    (scale : 2*z ≤ (1+e)*n) (tail : p ≤ e) (rounding : z*(v+R) ≥ 1)
    (roundErr : n*R ≤ e) (posR : 0 ≤ R) (lower : (1-p)*v ≤ f) :
    2-5*e ≤ n*f := by
  have W : 2 ≤ ((1+e)*n)*(v+R) := by
    nlinarith only [mulR scale (add_nonneg hv posR),rounding]
  have D : 2-3*e ≤ n*v := by
    by_contra! neg
    have H := mul_lt_mul_of_pos_left neg (show 0 < 1+e by linarith)
    have E := mulL roundErr (show 0 ≤ 1+e by linarith)
    nlinarith only [W,H,E,sq_nonneg e]
  have LE := mulL lower nN
  have L := mulL D (show 0 ≤ 1-e by linarith)
  have V := prodPos (sub_nonneg.mpr tail) (prodPos nN hv)
  nlinarith only [LE,L,V,sq_nonneg e]



lemma density_accuracy {n t d : ℕ} {e : ℝ} (hd : t+d+5 ≤ n) (ht : t+5 ≤ d)
    (he : 0 ≤ e) (es : e ≤ 1/4) (slack : 2*(d:ℝ) ≤ e*n)
    (alltail : ∀ q, n-t ≤ q → q ≤ n → (n:ℝ)*tailMass q ((q-d)/2) ≤ e)
    (suf : 2*2^t ≤ n*a t) (roundErr : (n:ℝ)*(1/(2:ℝ)^t) ≤ e) :
    |(n:ℝ)*density n-2| ≤ 5*e := by
  let q := n-t
  let k := (n-d)/2
  let l := (q-d)/2
  let h := q-l
  let z := t+h+2
  let m := 2^t/z
  have zn : 0 < z := by dsimp [z]; omega
  have denomlo : n ≤ 2*z := by dsimp [z,h,l,q]; omega
  have denomhi : 2*z ≤ n+2*d := by dsimp [z,h,l,q]; omega
  have kup : n ≤ 2*(k+1)+d := by dsimp [k]; omega
  have lo : 2*(↑(k+1:ℕ):ℝ)+(d:ℝ) ≥ n := mod_cast kup
  have hi : 2*(z:ℝ) ≤ (n:ℝ)+2*d := mod_cast denomhi
  have U := upper_trans (tail_nonneg n k) es (castN _) he
    (by linarith only [lo,slack,castN (α:=ℝ) d])
    (alltail n (subN _ _) reflLe) (density_upper (n:=n) (k:=k))
  have floorLo : z*m ≤ 2^t := Nat.mul_div_le _ _
  have floorHi : 2^t ≤ z*(m+1) := by
    have mm := Nat.mod_add_div (2^t) z
    have lt := Nat.mod_lt (2^t) zn
    rw [Nat.mul_succ]; dsimp [m]; omega
  have ffit : m ≤ a t := by
    have h3 := mulNR (a t) denomlo
    apply Nat.le_of_mul_le_mul_left (show z*m ≤ z*a t from ?_) zn
    rw [Nat.mul_assoc] at h3
    omega
  have tq : t+q=n := by dsimp [q]; omega
  have L := density_lower (h:=h) (l:=l) (show h+l=q by dsimp [h,l]; omega) ffit floorLo
  rw [tq] at L
  have floorR : (2:ℝ)^t ≤ (z:ℝ)*((m:ℝ)+1) := mod_cast floorHi
  have F : 1 ≤ (z:ℝ)*((m:ℝ)/2^t+1/2^t) := by
    rw [←add_div,←mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using floorR)
  have ntail := alltail q reflLe (subN _ _)
  have n1 : (1:ℝ) ≤ n := mod_cast (show 1 ≤ n by omega)
  have pbound : tailMass q l ≤ e := by nlinarith only [ntail,mulR n1 (tail_nonneg q l)]
  have G := lower_trans he (by linarith : e ≤ 1/2) (by positivity : 0 ≤ (m:ℝ)/2^t) (castN n)
    (by linarith only [hi,slack] : 2*(z:ℝ) ≤ (1+e)*n) pbound F roundErr (by positivity) L
  exact (abs_le.mpr ⟨by linarith,by linarith⟩)



lemma short_tail {n q u : ℕ} (uq : u^6 ≤ q) (q1 : 1 ≤ q) (qn : q ≤ n)
    (hi : n ≤ 262144 * u^8) (u0 : 0 < u) (big : 15 * 262144^4 ≤ u^2) :
    (n:ℝ)*tailMass q ((q-u^6)/2) ≤ 1/(u:ℝ)^2 := by
  have Q := tail_moment (k:=(q-u^6)/2) (d:=u^6) q1 (by omega)
  push_cast at Q
  rw [←pow_mul] at Q
  have scalar : 15*n*q^3 ≤ u^34 := calc
    15*n*q^3 ≤ 15*(262144*u^8)*(262144*u^8)^3 := by gcongr; omega
    _ = (15*262144^4)*u^32 := by ring
    _ ≤ u^2*u^32 := mulNR _ big
    _ = u^34 := by ring
  have Sr : 15*(n:ℝ)*(q:ℝ)^3 ≤ (u:ℝ)^34 := mod_cast scalar
  have uR : (0:ℝ) < u := mod_cast u0
  apply (le_div_iff₀ (by positivity)).mpr
  by_contra! neg
  have N := mul_lt_mul_of_pos_right neg (show (0:ℝ)<(u:ℝ)^34 by positivity)
  nlinarith only [N,mulL Q (castN (α:=ℝ) n),Sr]

lemma n_le_two_pow (j : ℕ) : j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [succPow]
    have z : 0 < 2^j := by positivity
    omega

lemma end_capacity (j u t : ℕ) (ut : u=2^j) (tt : t=16*j) (hu : 8 ≤ u) :
    2*u^8 ≤ a t := by
  have hbase : (2:ℝ)^9 ≤ (3/2:ℝ)^16 := by norm_num
  have pw := powL (show 0 ≤ (2:ℝ)^9 by positivity) hbase j
  rw [←pow_mul,←pow_mul] at pw
  have ee : ((u:ℝ)^9) ≤ 4*(a t:ℝ) := calc
    (u:ℝ)^9 = (2:ℝ)^(9*j) := by rw [ut,Nat.cast_pow,ofN,←pow_mul,Nat.mul_comm j 9]
    _ ≤ (3/2:ℝ)^t := by simpa [tt] using pw
    _ ≤ 4*(a t:ℝ) := exp_lower t
  have e : u^9 ≤ 4*a t := mod_cast ee
  have l := mulNL (u^8) hu
  rw [succPow u 8] at e
  omega

/-- A self-contained quantitative capacity asymptotic on overlapping dyadic
scales. The parameter u is a power of two and n is comparable with u^8. -/
lemma dyadic_capacity {n j u : ℕ} (uEq : u=2^j) (hu : 2^48 ≤ u)
    (lo : u^8 ≤ n) (hi : n ≤ 262144*u^8) :
    |(n:ℝ)*density n-2| ≤ 20/(u:ℝ)^2 := by
  let t := 16*j
  have jle : j ≤ u := uEq ▸ n_le_two_pow j
  have u1 : 1 ≤ u := by omega
  have uR : (0:ℝ) < u := mod_cast u1
  have d5 : u ≤ u^5 := by simpa using (powR u1 (by decide : 1 ≤ 5))
  have d6 : u ≤ u^6 := by simpa using (powR u1 (by decide : 1 ≤ 6))
  have u2 : u ≤ u^2 := by simpa using (powR u1 (by decide : 1 ≤ 2))
  have little : 16*j+5 ≤ u^6 := by
    have h := Nat.mul_le_mul (show 32 ≤ u by omega) d5
    rw [←pow_succ' u 5] at h
    change 32*u ≤ u^6 at h
    omega
  have twice : 2*u^6 ≤ u^8 := by
    have H := mulNR (u^6) (show 2 ≤ u^2 by omega)
    convert H using 1; ring
  have power : 2^t=u^16 := by rw [uEq,←pow_mul]; dsimp [t]; rw [Nat.mul_comm j 16]
  have powR : (2:ℝ)^t=(u:ℝ)^16 := mod_cast power
  have big : 15*262144^4 ≤ u^2 := by
    have W := powL (by decide : 0 ≤ 2^48) hu 2
    exact le_trans (by decide) W
  have nU : (u:ℝ)^8 ≤ n := mod_cast lo
  have sfit := end_capacity j u t uEq rfl (by omega)
  have fit : 2*2^t ≤ n*a t := by
    rw [power]
    calc 2*u^16 = u^8*(2*u^8) := by ring
         _ ≤ n*a t := Nat.mul_le_mul lo sfit
  have nr : n*u^2 ≤ u^16 := calc
    n*u^2 ≤ (262144*u^8)*u^2 := mulNR _ hi
    _ = 262144*u^10 := by ring
    _ ≤ u^6*u^10 := mulNR _ (by omega)
    _ = u^16 := by ring
  have nR : (n:ℝ)*(u:ℝ)^2 ≤ (u:ℝ)^16 := mod_cast nr
  let e : ℝ := 4/(u:ℝ)^2
  have e0 : 0 ≤ e := by dsimp [e]; positivity
  have eS : e ≤ 1/4 := by
    dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr
    have uhigh : (16:ℝ) ≤ (u:ℝ)^2 := mod_cast (show 16 ≤ u^2 by omega)
    linarith
  have sz : 2*(↑(u^6:ℕ):ℝ) ≤ e*n := by
    dsimp [e]; push_cast; rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr; nlinarith only [nU,castN (α:=ℝ) n]
  have tails (q : ℕ) (ql : n-t ≤ q) (qh : q ≤ n) : (n:ℝ)*tailMass q ((q-u^6)/2) ≤ e := by
    have z := short_tail (u:=u) (show u^6 ≤ q by dsimp [t] at ql; omega)
      (show 1 ≤ q by dsimp [t] at ql; omega) qh hi (by omega) big
    exact z.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have roundR : (n:ℝ)*(1/(2:ℝ)^t) ≤ e := by
    rw [powR,mul_one_div]; dsimp [e]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [nR,show (0:ℝ) ≤ (u:ℝ)^16 by positivity]
  have H := density_accuracy (n:=n) (t:=t) (d:=u^6) (by dsimp [t]; omega) little e0 eS sz tails fit roundR
  calc |(n:ℝ)*density n-2| ≤ 5*e := H
       _ = 20/(u:ℝ)^2 := by dsimp [e]; ring



lemma large_scale {j : ℕ} (hj : 24 ≤ j) : 1024*j+1024 ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [succPow]; omega

lemma terminal_growth (p : ℕ) (hp : 128 ≤ p) (l : ℕ) :
    (3/2:ℝ)^l*(a p:ℝ) ≤ a (p+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have g : 3*(a (p+l):ℝ) ≤ 2*(a (p+l+1):ℝ) := mod_cast growth_late (m:=p+l) (by omega)
    rw [succPow]
    calc _ = (3/2:ℝ)*((3/2:ℝ)^l*a p) := by ring
         _ ≤ (3/2:ℝ)*a (p+l) := mulL ih (by norm_num)
         _ ≤ (a (p+l+1):ℝ) := by linarith

lemma bad_saved {p n v : ℕ} (pv : 16*(p/32)+v ≤ n) :
    (9/8:ℝ)^v*(bad n (p/32):ℝ) ≤ 4*(a n:ℝ) := by
  let k := p/32
  have b1 : (3:ℝ)^k ≤ ((9/8:ℝ)^16)^k := powL (by norm_num) (by norm_num) _
  rw [←pow_mul] at b1
  have bound := bad_bound n k
  have c1 : (9/8:ℝ)^v*(3:ℝ)^k ≤ (9/8:ℝ)^n := calc
    _ ≤ (9/8:ℝ)^v*(9/8:ℝ)^(16*k) := mulL b1 (by positivity)
    _ = (9/8:ℝ)^(v+16*k) := (pow_add _ _ _).symm
    _ ≤ (9/8:ℝ)^n := powR (by norm_num) (by dsimp [k]; omega)
  have S := mulR c1 (show 0 ≤ (4/3:ℝ)^n by positivity)
  rw [←mul_pow,show (9/8:ℝ)*(4/3)=3/2 by norm_num] at S
  have H := exp_lower n
  nlinarith only [S,H,mulL bound (show 0 ≤ (9/8:ℝ)^v by positivity)]

lemma scale_saving {j v : ℕ} (hj : 24 ≤ j) (ve : v=2^j) :
    4*(v:ℝ)^32 ≤ (9/8:ℝ)^v := by
  have H : 8*(32*j+2) ≤ v := by have := large_scale hj; omega
  have two : (2:ℝ) ≤ (9/8:ℝ)^8 := by norm_num
  have pw := powL (show (0:ℝ)≤2 by norm_num) two (32*j+2)
  rw [←pow_mul] at pw
  calc 4*(v:ℝ)^32 = (2:ℝ)^(32*j+2) := by
         rw [ve,Nat.cast_pow,ofN,←pow_mul,Nat.mul_comm j 32,pow_add]; ring
       _ ≤ (9/8:ℝ)^(8*(32*j+2)) := pw
       _ ≤ (9/8:ℝ)^v := powR (by norm_num) H

/-- The finite interpolation error is polynomially smaller than the capacity. -/
lemma horizontal_rate {j v n : ℕ} (hj : 24 ≤ j) (ve : v=2^j) (lo : v^16 ≤ n) :
    (horizonSlack (n-v) n+1)*v^31 ≤ 50000*a n := by
  let p := n-v
  let k := p/32
  let Z := (320*a n/p)/(k+1)
  have big := large_scale hj
  rw [←ve] at big
  have v1 : 1 ≤ v := by omega
  have vR : (1:ℝ) ≤ v := mod_cast v1
  have v16 : 2*v ≤ v^16 := calc
    2*v ≤ v^15*v := mulNR _ (by
      have H : v ≤ v^15 := by simpa using (powR v1 (by decide : 1 ≤ 15))
      omega)
    _ = v^16 := by ring
  have hp : 128 ≤ p := by dsimp [p]; omega
  have plen : p+v=n := by dsimp [p]; omega
  have sg := scale_saving hj ve
  have dens := bad_saved (p:=p) (n:=n) (v:=v) (by dsimp [p]; omega)
  have badI : bad n k*v^32 ≤ a n := by
    have W := mulR sg (castN (α:=ℝ) (bad n (p/32)))
    exact_mod_cast (show (bad n (p/32):ℝ)*(v:ℝ)^32 ≤ a n by linarith)
  have term : a p*v^32 ≤ a n := by
    have H := terminal_growth p hp v
    rw [plen] at H
    have step := powL (show 0 ≤ (9/8:ℝ) by norm_num) (show (9/8:ℝ) ≤ 3/2 by norm_num) v
    have S : (v:ℝ)^32 ≤ (3/2:ℝ)^v := by linarith [show 0 ≤ (v:ℝ)^32 by positivity]
    exact_mod_cast (show (a p:ℝ)*(v:ℝ)^32 ≤ a n by linarith [mulR S (castN (α:=ℝ) (a p))])
  have one : 1 ≤ a p := le_a_of_initial (wins_of_small p (by decide))
  have term1 : v^32 ≤ a n := (by simpa using mulNR (v^32) one : v^32 ≤ a p*v^32) |>.trans term
  have dt : Z*(k+1)*p ≤ 320*a n := (mulNR p (Nat.div_mul_le_self (320*a n/p) (k+1))).trans (Nat.div_mul_le_self (320*a n) p)
  have ks : p ≤ 32*(k+1) := by dsimp [k]; omega
  have xs : v^16 ≤ 2*p := by dsimp [p]; omega
  have fac : v^32 ≤ 128*((k+1)*p) := calc
    v^32 = v^16*v^16 := by ring
    _ ≤ (2*p)*(2*p) := Nat.mul_le_mul xs xs
    _ = 4*p*p := by ring
    _ ≤ 4*(32*(k+1))*p := mulNR _ (mulNL _ ks)
    _ = 128*((k+1)*p) := by ring
  have cost : Z*v^32 ≤ 40960*a n := calc
    Z*v^32 ≤ Z*(128*((k+1)*p)) := mulNL _ fac
    _ = 128*(Z*(k+1)*p) := by ring
    _ ≤ 128*(320*a n) := mulNL _ dt
    _ = 40960*a n := by ring
  have tsmall : v^31 ≤ v^32 := powR v1 (by decide)
  have sA := (mulNL (a p) tsmall).trans term
  have len : n-p=v := by omega
  change (a p+(n-p)*(bad n k+Z+1)+1)*v^31 ≤ 50000*a n
  rw [len,show (a p+v*(bad n k+Z+1)+1)*v^31=a p*v^31+bad n k*v^32+Z*v^32+v^32+v^31 by ring]
  omega



noncomputable def slope (n : ℕ) : ℝ := density n - density (n+1)

lemma slope_id (n : ℕ) : slope n = (b n:ℝ)/(2:ℝ)^(n+1) := by
  simp only [slope,density,b,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,succPow]
  field_simp

lemma curvature_id (n : ℕ) : slope n-slope (n+1) = (c n:ℝ)/(2:ℝ)^(n+2) := by
  simp only [slope_id,c,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,succPow]
  field_simp

lemma density_error {j v n : ℕ} (hj : 24 ≤ j) (ve : v=2^j)
    (lo : v^16 ≤ n) (hi : n ≤ 262144*v^16) :
    |density n-2/(n:ℝ)| ≤ 20/(v:ℝ)^20 ∧ density n ≤ 3/(v:ℝ)^16 := by
  have u : v^2=2^(2*j) := by rw [ve,←pow_mul,Nat.mul_comm j 2]
  have big : 2^48 ≤ v^2 := by rw [u]; exact powR (by decide) (by omega)
  have H := dyadic_capacity (n:=n) (j:=2*j) (u:=v^2) u big (by rwa [←pow_mul]) (by rwa [←pow_mul])
  push_cast at H
  rw [←pow_mul] at H
  change |(n:ℝ)*density n-2| ≤ 20/(v:ℝ)^4 at H
  have v1 : (1:ℝ) ≤ v := by rw [ve,Nat.cast_pow,ofN]; exact one_le_pow₀ (by norm_num)
  have vpos : (0:ℝ)<v := by linarith
  have vn : (v:ℝ)^16 ≤ n := mod_cast lo
  have nn : (0:ℝ)<n := lt_of_lt_of_le (by positivity) vn
  have eq : |density n-2/(n:ℝ)| = |(n:ℝ)*density n-2|/n := by
    rw [←abs_of_pos nn,←abs_div]; rw [abs_of_pos nn]; congr 1; field_simp
  have vv : (20:ℝ) ≤ (v:ℝ)^4 := by
    have V : 2^24 ≤ v := by rw [ve]; exact powR (by decide) hj
    have W : v ≤ v^4 := by simpa using powR (show 1≤v by omega) (by decide : 1≤4)
    exact_mod_cast (show 20 ≤ v^4 by omega)
  have d3 : (n:ℝ)*density n ≤ 3 := by
    have c := (abs_le.mp H).2
    have : 20/(v:ℝ)^4 ≤ 1 := (div_le_one (by positivity)).mpr vv
    linarith
  refine ⟨?_,(le_div_iff₀ (by positivity)).mpr (by nlinarith only [d3,mulR vn (density_nonneg n)])⟩
  rw [eq]
  calc _ ≤ (20/(v:ℝ)^4)/n := div_le_div_of_nonneg_right H nn.le
       _ ≤ (20/(v:ℝ)^4)/(v:ℝ)^16 := div_le_div_of_nonneg_left (by positivity) (by positivity) vn
       _ = 20/(v:ℝ)^20 := by rw [div_div]; congr 1; ring

lemma slope_rate {j v n : ℕ} (hj : 24 ≤ j) (ve : v=2^j)
    (lo : v^16 ≤ n) (hi : n ≤ 262144*v^16) :
    slope n-slope (n+1) ≤ 10000000/(v:ℝ)^47 := by
  have vNat : 2^24 ≤ v := by rw [ve]; exact powR (by decide) hj
  have vhi : 2*v ≤ v^16 := calc
    2*v ≤ v^15*v := mulNR _ (by
      have V : v ≤ v^15 := by simpa using powR (show 1≤v by omega) (by decide : 1≤15)
      omega)
    _ = v^16 := by ring
  have v1 : (1:ℝ) ≤ v := mod_cast (show 1≤v by omega)
  have vp : (0:ℝ)<v := by linarith
  have v31 : (v:ℝ)^31 ≤ (v:ℝ)^32 := powR v1 (by decide)
  have bN : (0:ℝ) ≤ (b n:ℝ) := by rw [←show (defect n:ℝ)=(b n:ℝ) by exact_mod_cast defect_cast n]; positivity
  have aP : (0:ℝ) < a n := mod_cast (le_a_of_initial (wins_of_small n (by decide)) : 1 ≤ a n)
  have bh := scaled_defect n (by omega)
  have vn : (v:ℝ)^16 ≤ n := mod_cast lo
  have bb : (b n:ℝ)*(v:ℝ)^16 ≤ 64*(a n:ℝ) := by linarith [mulR vn bN]
  have bs := powL (prodPos bN (by positivity)) bb 2
  let t := horizonSlack (n-v) n+1
  have ts : (t:ℝ)*(v:ℝ)^31 ≤ 50000*(a n:ℝ) := mod_cast horizontal_rate hj ve lo
  have S := second_horizon (p:=n-v) (n:=n) (by omega) (subN _ _) (by omega)
  change (a n:ℝ)*(c n:ℝ) ≤ 4*(b n:ℝ)^2+12*(a n:ℝ)*(t:ℝ) at S
  have bound : (c n:ℝ)*(v:ℝ)^31 ≤ 1000000*(a n:ℝ) := by
    apply le_of_mul_le_mul_left (a:= (a n:ℝ)) ?_ aP
    nlinarith only [mulR S (show (0:ℝ)≤(v:ℝ)^31 by positivity),
      mulL ts aP.le,bs,mulL v31 (sq_nonneg (b n:ℝ)),
      sq_nonneg (a n:ℝ)]
  have dens := (density_error hj ve lo hi).2
  have D := (le_div_iff₀ (show (0:ℝ)<(v:ℝ)^16 by positivity)).mp dens
  change (a n:ℝ)/(2:ℝ)^n*(v:ℝ)^16 ≤ 3 at D
  rw [div_mul_eq_mul_div] at D
  have DF := (div_le_iff₀ (by positivity)).mp D
  rw [curvature_id]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [pow_add (2:ℝ) n 2]
  nlinarith only [mulR bound (show (0:ℝ)≤(v:ℝ)^16 by positivity),DF,
    show (0:ℝ) ≤ (2:ℝ)^n by positivity]



lemma telescopes (l h : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (rate : ∀ i < h, slope (l+i)-slope (l+i+1) ≤ K) :
    slope l ≤ slope (l+h)+(h:ℝ)*K ∧
    (h:ℝ)*slope l ≤ density l-density (l+h)+(h:ℝ)^2*K ∧
    density l-density (l+h) ≤ (h:ℝ)*slope (l+h)+(h:ℝ)^2*K := by
  induction h with
  | zero => simp
  | succ h ih =>
    have ⟨p0,p1,p2⟩ := ih (λ i hi ↦ rate i (by omega))
    have step := rate h (by omega)
    have vals : slope (l+h) = density (l+h)-density (l+h+1) := rfl
    have inc : (h:ℝ) * slope (l+h) ≤ (h:ℝ)*(slope (l+h+1)+K) :=
      mulL (by linarith) (castN _)
    push_cast
    change slope l ≤ slope (l+h+1)+((h:ℝ)+1)*K ∧
      ((h:ℝ)+1)*slope l ≤ density l-density (l+h+1)+((h:ℝ)+1)^2*K ∧
      density l-density (l+h+1) ≤ ((h:ℝ)+1)*slope (l+h+1)+((h:ℝ)+1)^2*K
    constructor
    · linarith
    constructor <;> nlinarith only [p0,p1,p2,step,vals,inc,prodPos (castN (α:=ℝ) h) hK,hK]

lemma inverse_differences {x h : ℝ} (hpos : 0 < h) (hx : h < x) :
    2/x-2/(x+h) ≤ h*(2/x^2) ∧ h*(2/x^2) ≤ 2/(x-h)-2/x := by
  have x0 : 0 < x := hpos.trans hx
  have l0 : 0 < x-h := sub_pos.mpr hx
  have r0 : 0 < x+h := add_pos x0 hpos
  have E1 : 2/x-2/(x+h)=h*(2/(x*(x+h))) := by field_simp; ring
  have E2 : 2/(x-h)-2/x=h*(2/((x-h)*x)) := by field_simp; ring
  rw [E1,E2]
  constructor
  · apply mulL _ hpos.le
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [prodPos x0.le hpos.le]
  · apply mulL _ hpos.le
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [prodPos x0.le hpos.le]

lemma window_bound {n h : ℕ} {K E : ℝ} (hpos : 0 < h) (hl : h < n) (hK : 0 ≤ K)
    (approximation : ∀ m, n-h ≤ m → m ≤ n+h → |density m-2/(m:ℝ)| ≤ E)
    (rate : ∀ m, n-h ≤ m → m < n+h → slope m-slope (m+1) ≤ K) :
    |slope n-2/(n:ℝ)^2| ≤ 2*E/h+(h:ℝ)*K := by
  have rr := telescopes n h hK (λ i hi ↦ rate (n+i) (by omega) (by omega))
  have ll := telescopes (n-h) h hK (λ i hi ↦ rate (n-h+i) (by omega) (by omega))
  rw [show n-h+h=n by omega] at ll
  have C := abs_le.mp (approximation n (by omega) (by omega))
  have A := abs_le.mp (approximation (n-h) (by omega) (by omega))
  have B := abs_le.mp (approximation (n+h) (by omega) (by omega))
  rw [castAdd] at B
  rw [Nat.cast_sub hl.le] at A
  have hR : (0:ℝ)<h := mod_cast hpos
  have nR : (h:ℝ)<n := mod_cast hl
  have ⟨I,J⟩ := inverse_differences hR nR
  have cancel : (h:ℝ)*(2*E/h)=2*E := by field_simp
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left (a:=(h:ℝ)) _ hR
    linarith only [ll.2.2,J,A.1,C.2,cancel]
  · apply le_of_mul_le_mul_left (a:=(h:ℝ)) _ hR
    linarith only [rr.2.1,I,B.1,C.2,cancel]


open Topology

lemma scale_increases (j : ℕ) : j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have pos : 0 < 2^j := by positivity
    rw [succPow]; omega

lemma select_scale (J n : ℕ) (lower : 2*(2^J)^16 ≤ n) :
    ∃ j ≥ J, 2*(2^j)^16 ≤ n ∧ n ≤ 131072*(2^j)^16 := by
  let S := (Finset.range (n+1)).filter (λ i : ℕ => 2*(2^i)^16 ≤ n)
  have small {i : ℕ} (h : 2*(2^i)^16 ≤ n) : i ≤ n := by
    have one : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have pow : 2^i ≤ (2^i)^16 := by simpa using powR one (by decide : 1≤16)
    have := scale_increases i; omega
  have hj : J ∈ S := Finset.mem_filter.mpr ⟨memR.mpr (by have := small lower; omega),lower⟩
  let j := S.max' ⟨J,hj⟩
  have mem : j ∈ S := Finset.max'_mem _ _
  have large : J ≤ j := Finset.le_max' _ _ hj
  have lo := (Finset.mem_filter.mp mem).2
  have top : n < 2*(2^(j+1))^16 := by
    by_contra! rev
    have ins : j+1 ∈ S := Finset.mem_filter.mpr ⟨memR.mpr (by have := small rev; omega),rev⟩
    have imp : j+1 ≤ j := Finset.le_max' _ _ ins
    omega
  refine ⟨j,large,lo,?_⟩
  rw [succPow 2 j,mul_pow] at top
  omega

lemma dyadic_slope {n j v : ℕ} (hj : 24 ≤ j) (ve : v=2^j)
    (lo : 2*v^16 ≤ n) (hi : n ≤ 131072*v^16) :
    |(n:ℝ)^2*slope n-2| ≤ 1000000000000000000/(v:ℝ) := by
  have v1 : 1 ≤ v := by rw [ve]; exact Nat.one_le_pow _ _ (by decide)
  have vp : (0:ℝ)<v := mod_cast v1
  have hpos : 0 < v^14 := by positivity
  have sz : v^14 ≤ v^16 := powR v1 (by decide)
  have cover (m : ℕ) (ha : n-v^14 ≤ m) (hb : m ≤ n+v^14) :
      v^16 ≤ m ∧ m ≤ 262144*v^16 := by omega
  let E : ℝ := 20/(v:ℝ)^20
  let K : ℝ := 10000000/(v:ℝ)^47
  have W := window_bound (n:=n) (h:=v^14) (E:=E) (K:=K) hpos (by omega)
    (by dsimp [K]; positivity) (λ m h1 h2 ↦
      (density_error hj ve (cover m h1 h2).1 (cover m h1 h2).2).1)
    (λ m h1 h2 ↦ slope_rate hj ve (cover m h1 h2.le).1 (cover m h1 h2.le).2)
  push_cast at W
  have err : 2*E/(v:ℝ)^14+(v:ℝ)^14*K ≤ 10000040/(v:ℝ)^33 := by
    dsimp [E,K]
    field_simp
    have vr : (1:ℝ) ≤ v := mod_cast v1
    nlinarith only [vr]
  have nn : (0:ℝ)<n := mod_cast (show 0<n by omega)
  have nr : (n:ℝ) ≤ 131072*(v:ℝ)^16 := mod_cast hi
  have nr2 := powL nn.le nr 2
  have exp : |(n:ℝ)^2*slope n-2| = (n:ℝ)^2 * |slope n-2/(n:ℝ)^2| := by
    rw [←abs_of_pos (sq_pos_of_pos nn),←abs_mul,abs_of_pos (sq_pos_of_pos nn)]
    congr 1; field_simp
  rw [exp]
  apply (mulL (W.trans err) (sq_nonneg (n:ℝ))).trans
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) vp).mpr
  nlinarith only [mulR nr2 vp.le,show (0:ℝ)≤(v:ℝ)^33 by positivity]

lemma normalized_slope_limit :
    Tendsto (λ n : ℕ => (n:ℝ)^2*slope n) atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro e he
  have ⟨k,hk⟩ := exists_nat_gt ((1000000000000000000:ℝ)/e)
  let J := max k 24
  refine ⟨2*(2^J)^16,?_⟩
  intro n hn
  have ⟨j,hj,lo,hi⟩ := select_scale J n hn
  let v := 2^j
  have vv : k ≤ v := by have := scale_increases j; dsimp [J] at hj; omega
  have vpos : 0 < v := by dsimp [v]; positivity
  have vr : (0:ℝ)<v := mod_cast vpos
  have K : (k:ℝ) ≤ v := mod_cast vv
  have H := dyadic_slope (j:=j) (v:=v) (by dsimp [J] at hj; omega) rfl lo hi
  rw [Real.dist_eq]
  apply H.trans_lt
  exact (div_lt_iff₀ vr).mpr (by linarith [((div_lt_iff₀ he).mp hk),mulR K he.le])



lemma final_limit (strict : ∀ n : ℕ, 4 ≤ n → 0 < b n) :
    (λ n ↦ (c n:ℝ)) =o[atTop] (λ n ↦ (b n:ℝ)) := by
  let F := λ n : ℕ => (n:ℝ)^2*slope n
  have U : Tendsto F atTop (𝓝 2) := normalized_slope_limit
  have V : Tendsto (λ n ↦ F (n+1)) atTop (𝓝 2) := U.comp (tendsto_add_atTop_nat 1)
  have r1 : Tendsto (λ n ↦ F (n+1)/F n) atTop (𝓝 1) := by
    change Tendsto ((λ n : ℕ => F (n+1)) / F) atTop (𝓝 1)
    simpa using V.div U (by norm_num : (2:ℝ)≠0)
  have r2 := (tendsto_natCast_div_add_atTop (1:ℝ)).pow 2
  have r3 : Tendsto (λ n : ℕ => (F (n+1)/F n)*((n:ℝ)/(n+1))^2) atTop (𝓝 1) := by simpa using r1.mul r2
  have nz (n : ℕ) (hn : 4 ≤ n) : (b n:ℝ)≠0 := by
    exact_mod_cast (ne_of_gt (strict n hn))
  have S : Tendsto (λ n ↦ slope (n+1)/slope n) atTop (𝓝 1) := by
    apply r3.congr'
    filter_upwards [eventually_ge_atTop 4] with n hn
    have nn : (0:ℝ)<n := mod_cast (show 0<n by omega)
    have np : (0:ℝ)<(n:ℝ)+1 := by positivity
    have gg : slope n≠0 := by rw [slope_id]; exact div_ne_zero (nz n hn) (by positivity)
    dsimp [F]; push_cast
    field_simp
  apply (isLittleO_iff_tendsto' ?_).mpr
  · have T : Tendsto (λ n ↦ 2*(1-slope (n+1)/slope n)) atTop (𝓝 0) := by
      have HH := (tendsto_const_nhds (x:=(2:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub S)
      simpa using HH
    apply T.congr'
    filter_upwards [eventually_ge_atTop 4] with n hn
    have bn := nz n hn
    simp only [slope_id,c,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,succPow]
    field_simp
  · filter_upwards [eventually_ge_atTop 4] with n hn eq
    exact False.elim (nz n hn eq)

end A010033Game

theorem OMA.solution : type_of% @OMA.S_oeis_a010033.main := by
  have ⟨first,strict,at_one,at_three⟩ := A010033Game.all_except_second_limit
  exact ⟨first,strict,at_one,at_three,A010033Game.final_limit (λ n hn ↦ strict n (by omega) (by omega))⟩
