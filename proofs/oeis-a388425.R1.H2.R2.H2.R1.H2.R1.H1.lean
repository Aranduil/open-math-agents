import OMAReductions.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A388425 and https://oeis.org/A368558
-- Source: https://lefttosolve.com/p/oeis-a388425
-- The addition and antiperiod arguments follow @vavo's notes 2607711
-- and 2607988. The word interpretation also appears in the first
-- reduction by @jh005479-sudo. Original formalization by @max-otc.

/-!
# Long intervals of Cantor grid counts

Every positive even value through 33,554,432 occurs at an even denominator
q ≤ 10^130, with q dividing 3^P - 1 for P = 5342931457063200.
For every positive r coprime to P we also get the 16,777,216 consecutive
even values starting at 2^r. In particular this proves the requested range
of t without the exception in the hypothesis.

The certificate works with small signed periods. Words with ternary digits
0 and 2 are counted by a generating polynomial modulo B^s - 1, where B is
a power of two strictly larger than the number of words. The coefficient of
residue zero is extracted exactly. No enumeration of the resulting enormous
grids is needed.

For coprime period lengths, an ordinary or signed rectangular identity on
digits forces every point onto one of two subgrids. This gives a rule for
adding half-counts with a known overlap. A natural number stores a set of
half-counts as its bits. Each layer can retain the old denominator or take
its least common multiple with one of the layer's seeds. The kernel checks
all seed counts, every arithmetic hypothesis and the absence of gaps.
-/

namespace CantorCounts

open Finset

/-! ## Orbits modulo twice the denominator -/

def posn (n i k : ℕ) : ℕ := 3^k*i % (2*n)

def Stay (n i : ℕ) : Prop := ∀ k : ℕ, posn n i k ≤ n

noncomputable def grid (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (Stay n)

noncomputable def F (n : ℕ) := (grid n).card

lemma mem_grid {n i : ℕ} : i ∈ grid n ↔ i ≤ n ∧ Stay n i := by
  classical
  simp [grid]

lemma origin {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : posn n i 0 = i := by
  simp [posn, Nat.mod_eq_of_lt (show i < 2*n by omega)]

lemma move (n i k : ℕ) : posn n i (k+1) = 3*posn n i k % (2*n) := by
  unfold posn
  rw [pow_succ',mul_assoc,Nat.mul_mod_mod]

lemma advance (n i a k : ℕ) : posn n (posn n i a) k = posn n i (k+a) := by
  unfold posn
  rw [Nat.mul_mod_mod,pow_add,mul_assoc]

lemma stay_move {n i : ℕ} (hi : Stay n i) (a : ℕ) : Stay n (posn n i a) :=
  fun k => by rw [advance];exact hi _

lemma trit {n i k : ℕ} (hn : 0 < n) (h : posn n i k ≤ n) :
    3 * posn n i k = posn n i (k+1) ∨ 3 * posn n i k = posn n i (k+1) + 2*n := by
  rw [move]
  by_cases hl : 3*posn n i k < 2*n
  · exact Or.inl (Nat.mod_eq_of_lt hl).symm
  right
  rw [Nat.mod_eq_sub_mod (by omega : 3*posn n i k ≥ 2*n),
    Nat.mod_eq_of_lt (show 3*posn n i k-2*n < 2*n by omega)]
  omega

lemma residue (n i k : ℕ) : posn n i k ≡ 3^k*i [MOD 2*n] := Nat.mod_mod ..

lemma strict_posn {n i : ℕ} (hco : n.Coprime 3) (hi : 0 < i) (hil : i < n)
    (hs : Stay n i) (k : ℕ) : 0 < posn n i k ∧ posn n i k < n := by
  have h : ¬n ∣ 3^k*i := fun e =>
    (Nat.not_dvd_of_pos_of_lt hi hil) ((hco.pow_right k).dvd_of_dvd_mul_left e)
  have hv : ¬ n ∣ posn n i k := by
    intro hd
    have hh := (residue n i k).of_dvd (dvd_mul_left n 2)
    exact h (Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have h0 : posn n i k ≠ 0 := fun e => hv (by rw [e];exact dvd_zero _)
  have h1 : posn n i k ≠ n := fun e => hv (dvd_of_eq e.symm)
  have := hs k
  omega

lemma scaled {n u : ℕ} (hu : 0 < u) (i : ℕ) :
    u*i ∈ grid (u*n) ↔ i ∈ grid n := by
  rw [mem_grid,mem_grid]
  have hs : Stay (u*n) (u*i) ↔ Stay n i := by
    unfold Stay posn
    apply forall_congr'
    intro j
    rw [mul_left_comm (3^j),mul_left_comm 2,Nat.mul_mod_mul_left]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h hu,Nat.mul_le_mul_left _⟩
  rw [hs]
  exact and_congr ⟨fun h => Nat.le_of_mul_le_mul_left h hu,Nat.mul_le_mul_left _⟩ Iff.rfl

lemma scaled_image {n u : ℕ} (hu : 0 < u) (i : ℕ) :
    i ∈ (grid n).image (u*·) ↔ i ∈ grid (u*n) ∧ u ∣ i := by
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(scaled hu j).mpr hj,dvd_mul_right ..⟩
  rintro ⟨hi,j,rfl⟩
  exact ⟨j,(scaled hu j).mp hi,rfl⟩

lemma image_size {u : ℕ} (hu : 0 < u) (n : ℕ) :
    ((grid n).image (u*·)).card = F n :=
  card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left hu e)

/-! ## Exact correspondence with Mathlib’s Cantor set -/

lemma cantor_next {n i : ℕ} (hn : 0 < n) (hx : (i:ℝ)/n ∈ cantorSet) :
    ((3*i % (2*n) : ℕ) : ℝ)/n ∈ cantorSet := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [cantorSet_eq_union_halves] at hx
  rcases hx with ⟨x,hx,he⟩|⟨x,hx,he⟩
  · obtain ⟨_,h1⟩ := cantorSet_subset_unitInterval hx
    have he' := (div_eq_div_iff (show (3:ℝ) ≠ 0 by norm_num) hnr.ne').mp he
    have h3 : 3*i ≤ n := by
      have : 3*(i:ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    rw [Nat.mod_eq_of_lt (by omega : 3*i < 2*n)]
    convert hx using 1
    rw [div_eq_iff hnr.ne']
    push_cast
    nlinarith
  obtain ⟨h0,h1⟩ := cantorSet_subset_unitInterval hx
  have he' := (div_eq_div_iff (show (3:ℝ) ≠ 0 by norm_num) hnr.ne').mp he
  have h3 : 2*n ≤ 3*i := by
    have : 2*(n:ℝ) ≤ 3*(i:ℝ) := by nlinarith
    exact_mod_cast this
  have h4 : 3*i ≤ 3*n := by
    have : 3*(i:ℝ) ≤ 3*(n:ℝ) := by nlinarith
    exact_mod_cast this
  rw [Nat.mod_eq_sub_mod h3,Nat.mod_eq_of_lt (by omega)]
  convert hx using 1
  rw [div_eq_iff hnr.ne',Nat.cast_sub h3]
  push_cast
  nlinarith

lemma grid_point {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    Stay n i ↔ (i:ℝ)/n ∈ cantorSet := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · intro h
    have aux (d k : ℕ) : (posn n i k:ℝ)/n ∈ preCantorSet d := by
      induction d generalizing k with
      | zero =>
        change _ ∈ Set.Icc (0:ℝ) 1
        exact ⟨by positivity,(div_le_one hnr).mpr (by exact_mod_cast h k)⟩
      | succ d ih =>
        rw [preCantorSet_succ]
        rcases trit hn (h k) with e|e
        · refine Or.inl ⟨_,ih (k+1),?_⟩
          rw [← e]
          push_cast
          field_simp
        refine Or.inr ⟨_,ih (k+1),?_⟩
        have hv : 3*(posn n i k:ℝ) = posn n i (k+1) + 2*(n:ℝ) := by exact_mod_cast e
        field_simp
        linarith
    apply Set.mem_iInter.mpr
    intro d
    simpa only [origin hn hi] using aux d 0
  intro h
  have aux (k : ℕ) : (posn n i k:ℝ)/n ∈ cantorSet := by
    induction k with
    | zero => rwa [origin hn hi]
    | succ k ih => rw [move];exact cantor_next hn ih
  intro k
  have h1 := (cantorSet_subset_unitInterval (aux k)).2
  exact_mod_cast (div_le_one hnr).mp h1

lemma grid_card {n : ℕ} (hn : 0 < n) :
    {i : ℕ | i ≤ n ∧ (i:ℝ)/n ∈ cantorSet}.ncard = F n := by
  have he : {i : ℕ | i ≤ n ∧ (i:ℝ)/n ∈ cantorSet} = (grid n : Set ℕ) := by
    ext i
    change (i ≤ n ∧ (i:ℝ)/n ∈ cantorSet) ↔ i ∈ grid n
    rw [mem_grid]
    by_cases h : i ≤ n
    · rw [grid_point hn h]
    simp [h]
  rw [he,Set.ncard_coe_finset];rfl

/-! ## The possible ternary prefixes -/

def words : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => (words k).image (fun w => 3*w) ∪ (words k).image (fun w => 3*w+2)

lemma mem_succ {k w : ℕ} :
    w ∈ words (k+1) ↔ ∃ u ∈ words k, w=3*u ∨ w=3*u+2 := by
  rw [words,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
    · exact ⟨u,hu,Or.inl rfl⟩
    exact ⟨u,hu,Or.inr rfl⟩
  rintro ⟨u,hu,rfl|rfl⟩
  · exact Or.inl ⟨u,hu,rfl⟩
  exact Or.inr ⟨u,hu,rfl⟩

lemma bounds {k w : ℕ} (h : w ∈ words k) : w < 3^k ∧ 2 ∣ w := by
  induction k generalizing w with
  | zero => simp [words] at h;subst w;decide
  | succ k ih =>
    obtain ⟨u,hu,he⟩ := mem_succ.mp h
    have := ih hu
    rw [pow_succ]
    omega

lemma separate (k : ℕ) :
    Disjoint ((words k).image (fun w => 3*w)) ((words k).image (fun w => 3*w+2)) := by
  rw [disjoint_left]
  intro w hx hy
  obtain ⟨x,_,hx⟩ := mem_image.mp hx
  obtain ⟨y,_,hy⟩ := mem_image.mp hy
  omega

lemma num_words (k : ℕ) : (words k).card = 2^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,card_union_of_disjoint (separate k),card_image_of_injective,
      card_image_of_injective,ih,pow_succ] <;>
      first | omega | (intro a b h;dsimp at h;omega)

lemma read_word {n i k w z : ℕ} (hn : 0 < n) (hw : w ∈ words k)
    (hz : z ≤ n) (he : 3^k*i=w*n+z) : posn n i k=z := by
  obtain ⟨d,hd⟩ := (bounds hw).2
  unfold posn
  rw [he,hd,show 2*d*n=2*n*d by ring,Nat.mul_add_mod,
    Nat.mod_eq_of_lt (show z < 2*n by omega)]

lemma form_prefix {n i k : ℕ} (hn : 0 < n) (hi : i ≤ n) (hk : ∀ j ≤ k, posn n i j ≤ n) :
    ∃ w ∈ words k, 3^k * i = w*n + posn n i k := by
  induction k with
  | zero => exact ⟨0,by simp [words],by simp [origin hn hi]⟩
  | succ k ih =>
    obtain ⟨w,hw,he⟩ := ih (fun j hj => hk j (by omega))
    have hp := hk k (by omega)
    have step := trit hn hp
    rw [pow_succ',mul_assoc,he,mul_add]
    rcases step with ht|ht
    · exact ⟨3*w,mem_succ.mpr ⟨w,hw,.inl rfl⟩,by rw [ht,mul_assoc]⟩
    exact ⟨3*w+2,mem_succ.mpr ⟨w,hw,.inr rfl⟩,by rw [ht];ring⟩

lemma read_prefix {n i k w z : ℕ} (hn : 0 < n) (hw : w ∈ words k)
    (hz : z ≤ n) (he : 3^k*i=w*n+z) : ∀ j ≤ k, posn n i j ≤ n := by
  induction k generalizing w z with
  | zero =>
    intro j hj
    obtain rfl : j=0 := by omega
    rw [read_word hn hw hz he]; exact hz
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h|rfl
    · obtain ⟨u,hu,hv⟩ := mem_succ.mp hw
      have h' : 3*(3^k*i) = w*n+z := by rwa [pow_succ',mul_assoc] at he
      have h1 : u*n ≤ 3^k*i ∧ 3^k*i ≤ u*n+n := by
        rcases hv with rfl|rfl
        · rw [mul_assoc] at h';omega
        rw [add_mul,mul_assoc] at h';omega
      exact ih hu (z := 3^k*i-u*n) (by omega) (by omega) j (by omega)
    rw [read_word hn hw hz he]
    exact hz

/-! ## Closing a prefix by repetition or by exchanging the two digits -/

lemma right_end {n : ℕ} (hn : 0 < n) (k : ℕ) : posn n n k = n := by
  induction k with
  | zero => exact origin hn le_rfl
  | succ k ih =>
    rw [move,ih,show 3*n = n+2*n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

lemma reflect_num {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) (j : ℕ) (h : posn n i j ≤ n) :
    posn n (n-i) j = n - posn n i j := by
  have eq : 3^j*i+3^j*(n-i) = 3^j*n := by rw [← mul_add,Nat.add_sub_of_le hi]
  have hc := (residue n i j).add (residue n (n-i) j)
  rw [eq] at hc
  have he := hc.trans (residue n n j).symm
  rw [right_end hn] at he
  have hlt : posn n (n-i) j < 2*n := Nat.mod_lt _ (by omega)
  change (posn n i j + posn n (n-i) j)%(2*n) = n%(2*n) at he
  rw [Nat.mod_eq_of_lt (show n < 2*n by omega)] at he
  by_cases ht : posn n i j+posn n (n-i) j < 2*n
  · rw [Nat.mod_eq_of_lt ht] at he;omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
  omega

lemma close_word {n k i w z : ℕ} (hn : 0 < n) (hk : 0 < k) (hi : i ≤ n)
    (hw : w ∈ words k) (hz : z=i ∨ z=n-i) (he : 3^k*i=w*n+z) : Stay n i := by
  have hz' : z ≤ n := by omega
  have hfirst := read_prefix hn hw hz' he
  have hnext := read_word hn hw hz' he
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.lt_or_ge j k with h|h
    · exact hfirst j h.le
    have ht := ih (j-k) (by omega)
    rw [← Nat.sub_add_cancel h,← advance,hnext]
    rcases hz with rfl|e
    · exact ht
    rw [e,reflect_num hn hi _ ht]
    exact Nat.sub_le ..

lemma close_period {n k i s : ℕ} (hn : 0 < n) (hk : 0 < k) (hs : n*s+1 = 3^k)
    (hi : i ≤ n) : Stay n i ↔ i*s ∈ words k := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := form_prefix hn hi (k := k) (fun j _ => h j)
    have hm : posn n i k ≡ i [MOD n] := by
      apply ((residue n i k).of_dvd (dvd_mul_left n 2)).trans
      rw [← hs,add_mul,mul_assoc,one_mul]
      exact Nat.ModEq.modulus_mul_add
    have hz : posn n i k = i := by
      rcases Nat.eq_zero_or_pos i with rfl|hp
      · simp [posn]
      rcases Nat.lt_or_eq_of_le hi with hl|rfl
      · have hg : n.Coprime 3 := by
          rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
          intro hd
          have h3 : 3 ∣ 3^k := by simpa using Nat.pow_dvd_pow 3 hk
          rw [← hs] at h3
          have := dvd_mul_of_dvd_left hd s
          omega
        exact hm.eq_of_lt_of_lt (strict_posn hg hp hl h k).2 hl
      exact right_end hn k
    rw [hz,← hs,add_mul,one_mul,show n*s*i = i*s*n by ring] at he
    have heq : i*s = w := Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel he)
    rwa [heq]
  intro hw
  exact close_word hn hk hi hw (Or.inl rfl) (by rw [← hs];ring)

lemma close_anti {n k i s : ℕ} (hn : 0 < n) (hk : 0 < k) (hs : n*s = 3^k+1)
    (hi : 0 < i) (hil : i < n) : Stay n i ↔ i*s-1 ∈ words k := by
  have hp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
  have hip := Nat.mul_pos hi hp
  have heq : 3^k*i = (i*s-1)*n+(n-i) := by
    have h := congrArg (· * i) hs
    rw [add_mul,one_mul,show n*s*i=i*s*n by ring] at h
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left n hip
    omega
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := form_prefix hn hil.le (k := k) (fun j _ => h j)
    have hg : n.Coprime 3 := by
      rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
      intro hd
      have h3 : 3 ∣ 3^k := by simpa using Nat.pow_dvd_pow 3 hk
      have := dvd_mul_of_dvd_left hd s
      omega
    have hv := (strict_posn hg hi hil h k).2
    have h1 := congrArg (· / n) (he.symm.trans heq)
    rw [mul_comm w,mul_comm _ n,Nat.mul_add_div hn,Nat.mul_add_div hn,
      Nat.div_eq_of_lt hv,Nat.div_eq_of_lt (by omega)] at h1
    rw [← Nat.add_right_cancel h1]
    exact hw
  intro hw
  exact close_word hn hk hil.le hw (.inr rfl) heq

/-! ## Counting the admissible words, with both endpoints accounted for -/

def selected (k s b : ℕ) : Finset ℕ := (words k).filter (fun w => s ∣ w+b)

lemma period_card {k n s : ℕ} (hn : 0 < n) (hk : 0 < k) (hs : n*s+1=3^k) :
    F n = (selected k s 0).card := by
  have h3 := Nat.one_lt_pow hk.ne' (by decide : 1 < 3)
  have hp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs;omega)
  have eq : (grid n).image (· * s) = selected k s 0 := by
    ext w
    rw [selected,mem_image,mem_filter,add_zero]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hi,hit⟩ := mem_grid.mp hi
      exact ⟨(close_period hn hk hs hi).mp hit,dvd_mul_left ..⟩
    rintro ⟨hw,i,ei⟩
    rw [mul_comm] at ei
    subst w
    have hh := (bounds hw).1
    have hil : i ≤ n := Nat.le_of_mul_le_mul_right (by omega : i*s ≤ n*s) hp
    exact ⟨i,mem_grid.mpr ⟨hil,(close_period hn hk hs hil).mpr hw⟩,rfl⟩
  rw [← eq,card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_right hp e)]
  rfl

lemma anti_card {k n s : ℕ} (hn : 0 < n) (hk : 0 < k) (hs : n*s=3^k+1) :
    F n = (selected k s 1).card + 2 := by
  have hp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
  let interior := ((grid n).erase 0).erase n
  have mem (i : ℕ) : i ∈ interior ↔ 0 < i ∧ i < n ∧ Stay n i := by
    unfold interior
    rw [mem_erase,mem_erase,mem_grid]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩;exact ⟨by omega,by omega,h4⟩
    rintro ⟨h1,h2,h3⟩;exact ⟨by omega,by omega,h2.le,h3⟩
  have h0 : 0 ∈ grid n := mem_grid.mpr ⟨Nat.zero_le _,fun j => by simp [posn]⟩
  have h1 : n ∈ (grid n).erase 0 :=
    mem_erase.mpr ⟨hn.ne',mem_grid.mpr ⟨le_rfl,fun j => (right_end hn j).le⟩⟩
  have eq : interior.image (fun i => i*s-1) = selected k s 1 := by
    ext w
    rw [mem_image,selected,mem_filter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hi,hil,h⟩ := (mem i).mp hi
      refine ⟨(close_anti hn hk hs hi hil).mp h,?_⟩
      rw [Nat.sub_add_cancel (Nat.mul_pos hi hp)];exact dvd_mul_left ..
    rintro ⟨hw,i,ei⟩
    rw [mul_comm] at ei
    have hi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at ei)
    have hh := (bounds hw).1
    have hil : i < n := Nat.lt_of_mul_lt_mul_right (by omega : i*s<n*s)
    have e : i*s-1=w := by omega
    exact ⟨i,(mem i).mpr ⟨hi,hil,(close_anti hn hk hs hi hil).mpr (by rwa [e])⟩,e⟩
  have hinj : Set.InjOn (fun i => i*s-1) (interior : Set ℕ) := by
    intro i hi j hj e
    change i*s-1=j*s-1 at e
    have hpi := Nat.mul_pos ((mem i).mp hi).1 hp
    have hpj := Nat.mul_pos ((mem j).mp hj).1 hp
    exact Nat.eq_of_mul_eq_mul_right hp (by omega)
  rw [← eq,card_image_iff.mpr hinj]
  unfold F interior
  have h2 := card_erase_add_one h0
  have h3 := card_erase_add_one h1
  omega

/-! ## Cyclic arithmetic in a power-of-two base -/

def ones (n : ℕ) := (1 <<< n) - 1

def foldHigh (n x : ℕ) := (x &&& ones n) + (x >>> n)

def packSum (t s b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 <<< (t*(b%s))
  | k+1, a =>
    let x := packSum t s b k (3*a)
    x + foldHigh (t*s) (x <<< (t*((2*a)%s)))

def count (k s b : ℕ) : ℕ :=
  let t := k+2
  (packSum t s b k 1 % ones (t*s)) &&& ones t

lemma ones_eq (t : ℕ) : ones t = 2^t-1 := by simp [ones,Nat.shiftLeft_eq]

lemma fold_eq (n x : ℕ) : foldHigh n x ≡ x [MOD ones n] := by
  have h : 2^n ≡ 1 [MOD 2^n-1] := Nat.modEq_sub (Nat.one_le_pow _ _ (by omega))
  rw [foldHigh,ones_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have ht := (h.symm.mul_right (x/2^n)).add_left (x%2^n)
  rwa [one_mul,Nat.mod_add_div] at ht

lemma power_reduce (B s j : ℕ) (hb : 0 < B) : B^(j%s) ≡ B^j [MOD B^s-1] := by
  have h : B^s ≡ 1 [MOD B^s-1] := Nat.modEq_sub (Nat.one_le_pow _ _ (by omega))
  have e := (h.symm.pow (j/s)).mul_left (B^(j%s))
  rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at e

lemma power_shift (t s j : ℕ) :
    2^(t*(j%s)) ≡ (2^t)^j [MOD ones (t*s)] := by
  rw [pow_mul 2 t,ones_eq,pow_mul]
  exact power_reduce _ _ _ (by positivity)

lemma pack_sum (t s b k a : ℕ) : packSum t s b k a ≡
    ∑ w ∈ words k, (2^t)^(a*w+b) [MOD ones (t*s)] := by
  induction k generalizing a with
  | zero =>
    simp only [packSum,words,sum_singleton,mul_zero,zero_add,Nat.shiftLeft_eq,one_mul]
    exact power_shift _ _ _
  | succ k ih =>
    let x := packSum t s b k (3*a)
    have e := fold_eq (t*s) (x <<< (t*((2*a)%s)))
    rw [Nat.shiftLeft_eq] at e
    have f := e.trans ((ih (3*a)).mul (power_shift t s (2*a)))
    rw [packSum,words,sum_union (separate k),sum_image,sum_image]
    · apply Nat.ModEq.add
      · have h := ih (3*a)
        simp only [mul_assoc, mul_comm 3 a] at h ⊢
        exact h
      rw [Nat.shiftLeft_eq]
      apply f.trans
      rw [sum_mul]
      apply Nat.ModEq.sum
      intro w _
      rw [← pow_add,show 3*a*w+b+2*a = a*(3*w+2)+b by ring]
    · intro i _ j _ h;dsimp at h;omega
    · intro i _ j _ h;dsimp at h;omega

lemma pack_mod (t s b k : ℕ) : packSum t s b k 1 ≡
    ∑ w ∈ words k, (2^t)^((w+b)%s) [MOD ones (t*s)] := by
  apply (pack_sum t s b k 1).trans
  apply Nat.ModEq.sum
  intro w _
  rw [one_mul,ones_eq,pow_mul 2 t s]
  exact (power_reduce _ _ _ (by positivity)).symm

/-! ## Proof that the packed count is exact -/

lemma no_carry {s : ℕ} (hs : 0 < s) (k b : ℕ) :
    (∑ w ∈ words k, (2^(k+2))^((w+b)%s)) < ones ((k+2)*s) := by
  let B := (2:ℕ)^(k+2)
  have hp : 0 < B := by unfold B;positivity
  have hbound : (∑ w ∈ words k, B^((w+b)%s)) ≤
      ∑ _w ∈ words k, B^(s-1) :=
    sum_le_sum fun w _ => Nat.pow_le_pow_right hp
      (Nat.le_pred_of_lt (Nat.mod_lt _ hs))
  rw [sum_const,smul_eq_mul,num_words] at hbound
  rw [ones_eq,pow_mul]
  have heq : B^s = 4 * (2^k * B^(s-1)) := by
    calc
      _ = B^(s-1+1) := by rw [Nat.sub_add_cancel hs]
      _ = B^(s-1)*B := pow_succ ..
      _ = _ := by unfold B;rw [pow_add 2 k];ring
  change (∑ w ∈ words k, B^((w+b)%s)) < B^s-1
  have hmul : 0 < 2^k * B^(s-1) := by positivity
  omega

/-- One base-2^(k+2) place per residue. Reducing cyclically modulo
B^s - 1 is exact since the entire word set has size 2^k. -/
lemma count_correct (k s b : ℕ) (hs : 0 < s) :
    count k s b = (selected k s b).card := by
  let B := (2:ℕ)^(k+2)
  have hp : 0 < B := by unfold B;positivity
  have he : (∑ w ∈ words k, B^((w+b)%s)) ≡ (selected k s b).card [MOD B] := by
    rw [selected,card_filter]
    apply Nat.ModEq.sum
    intro w _
    split
    next h =>
      rw [Nat.mod_eq_zero_of_dvd h,pow_zero]
    next h =>
      apply Nat.modEq_zero_iff_dvd.mpr
      have hz : 1 ≤ (w+b)%s :=
        Nat.pos_of_ne_zero (fun e => h (Nat.dvd_of_mod_eq_zero e))
      simpa only [pow_one] using Nat.pow_dvd_pow B hz
  have hsize : (selected k s b).card < B := by
    have h := card_filter_le (words k) (fun w => s ∣ w+b)
    rw [num_words] at h
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega : k < k+2))
  have eq := pack_mod (k+2) s b k
  unfold Nat.ModEq at eq he
  rw [Nat.mod_eq_of_lt (no_carry hs k b)] at eq
  dsimp only [count]
  rw [eq,ones_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact he.trans (Nat.mod_eq_of_lt hsize)

/-! ## A coprime pair of periods forces one of two digit constraints -/

lemma periodic_prop {d : ℕ} (P : ℕ → Prop) (h : ∀ i, P (i+d) ↔ P i)
    {i j : ℕ} (he : i ≡ j [MOD d]) : P i ↔ P j := by
  have aux (u v : ℕ) : P (u+d*v) ↔ P u := by
    induction v with
    | zero => simp
    | succ v ih => rw [mul_add,mul_one,← add_assoc,h,ih]
  have go (x : ℕ) : P x ↔ P (x%d) := by
    have := aux (x%d) (x/d)
    rwa [Nat.mod_add_div] at this
  rw [go i,go j,he]

lemma rigid_digits {r s : ℕ} (co : s.Coprime r) (e : ℕ → ℤ)
    {c n : ℤ} (hc : c = -1 ∨ c = 1)
    (hb : ∀ j, e j = 0 ∨ e j = 2*n)
    (hr : ∀ j, e (j+r+s) + c*e (j+s) = e (j+r) + c*e j) :
    (∀ j, e (j+r) + c*e j = n*(1+c)) ∨ (∀ j, e (j+s) = e j) := by
  let P : ℕ → Prop := fun j => e (j+r)+c*e j = n*(1+c)
  let Q : ℕ → Prop := fun j => e (j+s)=e j
  have hp (j : ℕ) : P (j+s) ↔ P j := by
    unfold P
    rw [show j+s+r=j+r+s by omega,hr]
  have hq (j : ℕ) : Q (j+r) ↔ Q j := by
    unfold Q
    have := hr j
    rcases hc with rfl|rfl <;> simp only [neg_one_mul,one_mul] at * <;> omega
  by_cases h : ∀ j, P j
  · exact .inl h
  obtain ⟨i,hi⟩ := not_forall.mp h
  right
  intro j
  obtain ⟨k,hki,hkj⟩ := Nat.chineseRemainder co i j
  apply (periodic_prop Q hq hkj).mp
  have hn : ¬P k := fun t => hi ((periodic_prop P hp hki).mp t)
  unfold P at hn
  unfold Q
  have h1 := hb k
  have h2 := hb (k+r)
  have h3 := hb (k+s)
  have h4 := hb (k+r+s)
  have h5 := hr k
  rcases hc with rfl|rfl <;> norm_num at hn h5 <;> omega

lemma expansion {f : ℕ → ℤ} (he : ∀ j, f (j+1) = 3*f j)
    {r : ℕ} (hr : 0 < r) {c : ℤ} (hc : c ≤ 1) (h : f r = c*f 0) : f 0 = 0 := by
  have aux (j : ℕ) : f j = 3^j * f 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [he,ih,pow_succ',mul_assoc]
  have hp : 1 < (3:ℤ)^r := one_lt_pow₀ (by decide) hr.ne'
  have hv : (3^r-c)*f 0 = 0 := by rw [sub_mul,← aux,h,sub_self]
  exact (mul_eq_zero.mp hv).resolve_left (by omega)

lemma rigid_orbit {r s : ℕ} (hs : 0 < s) (hr : 0 < r) (co : s.Coprime r)
    (f : ℕ → ℤ) {c n : ℤ} (hc : c = -1 ∨ c = 1)
    (hb : ∀ j, 3*f j = f (j+1) ∨ 3*f j = f (j+1) + 2*n)
    (hrect : ∀ j, f (j+r+s) + c*f (j+s) = f (j+r) + c*f j) :
    2*(f r+c*f 0)=n*(1+c) ∨ f s=f 0 := by
  let e := fun j => 3*f j - f (j+1)
  have he (j : ℕ) : e j = 0 ∨ e j = 2*n := by unfold e;have := hb j;omega
  have ht (j : ℕ) : e (j+r+s)+c*e (j+s)=e (j+r)+c*e j := by
    unfold e
    rw [show j+r+s+1=j+1+r+s by omega,show j+s+1=j+1+s by omega,show j+r+1=j+1+r by omega]
    linear_combination 3*hrect j - hrect (j+1)
  rcases rigid_digits co e hc he ht with h|h
  · left
    let g := fun j => 2*(f (j+r)+c*f j) - n*(1+c)
    have hg (j : ℕ) : g (j+1) = 3*g j := by
      have h0 := h j
      unfold e at h0
      unfold g
      rw [show j+1+r=j+r+1 by omega]
      linear_combination -2*h0
    have hper : g s = 1*g 0 := by
      unfold g
      rw [one_mul,zero_add,show s+r=r+s by omega]
      have h0 := hrect 0
      rw [zero_add,zero_add] at h0
      rw [h0]
    have hx := expansion hg hs le_rfl hper
    unfold g at hx
    rw [zero_add] at hx; omega
  right
  let g := fun j => f (j+s)-f j
  have hg (j : ℕ) : g (j+1) = 3*g j := by
    have h0 := h j
    unfold e at h0
    unfold g
    rw [show j+1+s=j+s+1 by omega]
    omega
  have hper : g r = (-c)*g 0 := by
    unfold g
    rw [zero_add]
    have h0 := hrect 0
    rw [zero_add,zero_add] at h0
    linear_combination h0
  have hx := expansion hg hr (by omega : -c ≤ 1) hper
  unfold g at hx;rw [zero_add] at hx;omega

/-! ## Separate the rational points by those constraints -/

def part (a : Bool) (r : ℕ) := if a then 3^r+1 else 3^r-1
def sign (a : Bool) : ℤ := if a then 1 else -1

lemma sign_cases (a : Bool) : sign a = -1 ∨ sign a = 1 := by cases a <;> decide

lemma part_int (a : Bool) (r : ℕ) : (part a r : ℤ) = 3^r + sign a := by
  cases a
  · simp only [part,sign,Bool.false_eq_true,if_false,Nat.cast_sub (Nat.one_le_pow r 3 (by decide)),
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,sub_eq_add_neg]
  simp [part,sign]

lemma rem_int (n i k : ℕ) :
    ∃ t : ℤ, (3:ℤ)^k*i - posn n i k = 2*(n:ℤ)*t := by
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp (residue n i k)
  push_cast at ht
  exact ⟨t,ht⟩

lemma rectangle {n i r s : ℕ} (a : Bool) (hlo : ∀ j, posn n i j < n)
    (hd : 2*n ∣ part a r * (3^s-1)) (j : ℕ) :
    (posn n i (j+r+s) : ℤ) + sign a*posn n i (j+s) =
    posn n i (j+r) + sign a*posn n i j := by
  obtain ⟨u,hu⟩ := hd
  have hcast := congrArg (fun x : ℕ => (x:ℤ)) hu
  push_cast [Nat.cast_sub (Nat.one_le_pow s 3 (by decide))] at hcast
  rw [part_int] at hcast
  obtain ⟨p,hp⟩ := rem_int n i (j+r+s)
  obtain ⟨q,hq⟩ := rem_int n i (j+s)
  obtain ⟨t,ht⟩ := rem_int n i (j+r)
  obtain ⟨v,hv⟩ := rem_int n i j
  rw [pow_add,pow_add] at hp
  rw [pow_add] at hq ht
  apply sub_eq_zero.mp
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show 2*(n:ℤ) ∣ _ from ?_) ?_
  · refine ⟨3^j*i*u - p - sign a*q + t + sign a*v,?_⟩
    linear_combination (3:ℤ)^j*i*hcast - hp - sign a*hq + ht + sign a*hv
  have h1 := hlo (j+r+s)
  have h2 := hlo (j+s)
  have h3 := hlo (j+r)
  have h4 := hlo j
  rcases sign_cases a with h|h <;> rw [h] <;> simp only [neg_one_mul,one_mul] <;> omega

lemma separate_points {r s n i : ℕ} (a : Bool) (hn : 0 < n) (hi : i ≤ n)
    (hs : 0 < s) (hr : 0 < r) (co : s.Coprime r) (hc : n.Coprime 3)
    (hd : 2*n ∣ part a r * (3^s-1)) (hg : Stay n i) :
    n ∣ part a r * i ∨ n ∣ (3^s-1)*i := by
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : i = n
  · subst i;exact Or.inl (dvd_mul_left ..)
  have hlo (j : ℕ) := (strict_posn hc (by omega : 0 < i) (by omega) hg j).2
  have hstep (j : ℕ) : 3*(posn n i j:ℤ) = posn n i (j+1) ∨
      3*(posn n i j:ℤ) = posn n i (j+1)+2*(n:ℤ) := by
    rcases trit hn (hg j) with h|h <;> omega
  have hx := rigid_orbit hs hr co (fun j => (posn n i j : ℤ)) (sign_cases a)
    hstep (rectangle a hlo hd)
  rw [origin hn hi] at hx
  rcases hx with h|h
  · left
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul,part_int]
    obtain ⟨t,ht⟩ := rem_int n i r
    obtain ⟨b,hb⟩ : (n:ℤ) ∣ (posn n i r:ℤ)+sign a*i := by
      rcases sign_cases a with hc|hc
      · exact ⟨0,by simp only [hc,neg_one_mul] at h ⊢;linarith only [h]⟩
      exact ⟨1,by simp only [hc,one_mul] at h ⊢;linarith only [h]⟩
    exact ⟨2*t+b,by linear_combination ht+hb⟩
  right
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub (Nat.one_le_pow s 3 (by decide))]
  obtain ⟨t,ht⟩ := rem_int n i s
  exact ⟨2*t,by linear_combination ht+h⟩

/-! ## Count by inclusion and exclusion -/

/-- Count a grid covered by two scaled subgrids. -/
lemma inclusion {g x y n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : n = g*x*y) (hxy : x.Coprime y)
    (h : ∀ i ∈ grid n, x ∣ i ∨ y ∣ i) :
    F n + F g = F (g*x) + F (g*y) := by
  let U := (grid (g*x)).image (y*·)
  let V := (grid (g*y)).image (x*·)
  have memU (i : ℕ) : i ∈ U ↔ i ∈ grid n ∧ y ∣ i := by
    unfold U; rw [scaled_image hy,he,mul_comm y]
  have memV (i : ℕ) : i ∈ V ↔ i ∈ grid n ∧ x ∣ i := by
    unfold V; rw [scaled_image hx,he,show x*(g*y) = g*x*y by ring]
  have hu : U ∪ V = grid n := by
    ext i;rw [mem_union,memU,memV]
    exact ⟨fun hi => hi.elim And.left And.left,fun hi =>
      (h i hi).elim (fun hd => Or.inr ⟨hi,hd⟩) (fun hd => Or.inl ⟨hi,hd⟩)⟩
  have hi : U ∩ V = (grid g).image ((x*y)*·) := by
    ext i
    rw [mem_inter,memU,memV,scaled_image (Nat.mul_pos hx hy),show x*y*g=n by rw [he];ring]
    exact ⟨fun e => ⟨e.1.1,hxy.mul_dvd_of_dvd_of_dvd e.2.2 e.1.2⟩,
      fun e => ⟨⟨e.1,dvd_trans (dvd_mul_left ..) e.2⟩,e.1,dvd_trans (dvd_mul_right ..) e.2⟩⟩
  have hh := card_union_add_card_inter U V
  rw [hu,hi,image_size (Nat.mul_pos hx hy)] at hh
  unfold U V at hh
  rw [image_size hy,image_size hx] at hh
  exact hh

lemma add_grids_aux {r s g x y u v : ℕ} (b : Bool) (hr : 0 < r) (hs : 0 < s)
    (co : s.Coprime r) (hg : 2 ∣ g) (hg0 : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (hu : 3^s-1 = g*x*u) (hv : part b r = g*y*v) (hc : (x*u).Coprime (y*v)) :
    F (g*x*y) + F g = F (g*x) + F (g*y) := by
  have h1 : x.Coprime (y*v) := hc.of_dvd_left (dvd_mul_right ..)
  have h2 : y.Coprime (x*u) := hc.symm.of_dvd_left (dvd_mul_right ..)
  have hxy : x.Coprime y := h1.of_dvd_right (dvd_mul_right ..)
  have hdiv : 2*(g*x*y) ∣ part b r * (3^s-1) := by
    obtain ⟨j,hj⟩ := hg
    exact ⟨j*u*v,by rw [hu,hv,hj];ring⟩
  have h3s : ¬3 ∣ 3^s-1 := by
    have h3 : 3 ∣ 3^s := by simpa using Nat.pow_dvd_pow 3 hs
    have := Nat.one_le_pow s 3 (by decide)
    omega
  have h3r : ¬3 ∣ part b r := by
    have h3 : 3 ∣ 3^r := by simpa using Nat.pow_dvd_pow 3 hr
    have := Nat.one_le_pow r 3 (by decide)
    cases b <;> simp only [part,Bool.false_eq_true,if_false,if_true] <;> omega
  have h3 : (g*x*y).Coprime 3 := by
    rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with h|h
    · exact h3s (by rw [hu];exact dvd_mul_of_dvd_left h _)
    exact h3r (by rw [hv];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  apply inclusion hx hy rfl hxy
  intro i hi
  obtain ⟨hi,hit⟩ := mem_grid.mp hi
  rcases separate_points b (by positivity) hi hs hr co h3 hdiv hit with h|h
  · left
    apply h1.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg0).mp
    have hh : g*x ∣ part b r*i := dvd_trans (dvd_mul_right ..) h
    rwa [show g*(y*v*i) = part b r*i by rw [hv];ring]
  right
  apply h2.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg0).mp
  have hh : g*y ∣ (3^s-1)*i := dvd_trans (by rw [show g*x*y=g*y*x by ring];exact dvd_mul_right ..) h
  rwa [show g*(x*u*i) = (3^s-1)*i by rw [hu];ring]

/-! ## Periods, bounds on the denominator, and the certificate checker -/

def overlap (b : Bool) := if b then 4 else 2

lemma plus_div (r : ℕ) : 3^r+1 ∣ (3:ℕ)^(r*2)-1 := by
  have h := Nat.one_le_pow r 3 (by decide)
  refine ⟨3^r-1,?_⟩
  rw [pow_mul,pow_two,add_mul,one_mul,Nat.mul_sub,mul_one]
  have := Nat.le_mul_of_pos_left (3^r) h
  omega

lemma plus_four {r : ℕ} (ho : Odd r) : 3^r+1 ≡ 4 [MOD 8] := by
  obtain ⟨j,rfl⟩ := ho
  have h := (((show 3^2 ≡ 1 [MOD 8] by decide).pow j).mul_right 3).add_right 1
  rw [one_pow,one_mul,← pow_mul,← pow_succ] at h
  exact h

lemma overlap_dvd {s r : ℕ} (b : Bool) (ho : Odd r) (co : s.Coprime r) :
    Nat.gcd (3^s-1) (part b r) ∣ overlap b := by
  cases b
  · simp only [part,overlap,Bool.false_eq_true,if_false,Nat.pow_sub_one_gcd_pow_sub_one,
      co.gcd_eq_one]
    decide
  change Nat.gcd (3^s-1) (3^r+1) ∣ 4
  let g := Nat.gcd (3^s-1) (3^r+1)
  have hr : g ∣ 3^r+1 := Nat.gcd_dvd_right ..
  have ht : g ∣ Nat.gcd (3^s-1) (3^(r*2)-1) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left ..) (dvd_trans hr (plus_div r))
  have hl : Nat.gcd s (r*2) ∣ 2 := by
    have hc := co.of_dvd_left (Nat.gcd_dvd_left s (r*2))
    exact hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right ..)
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at ht
  have hg : g ∣ 8 := dvd_trans ht (Nat.pow_sub_one_dvd_pow_sub_one 3 hl)
  exact Nat.modEq_zero_iff_dvd.mp
    (((plus_four ho).of_dvd hg).symm.trans (Nat.modEq_zero_iff_dvd.mpr hr))

lemma mult_period {r s : ℕ} (b : Bool) (h : Even s) :
    part b r ∣ 3^(s*r)-1 := by
  cases b
  · exact Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left r s)
  change 3^r+1 ∣ 3^(s*r)-1
  apply dvd_trans (plus_div r)
  obtain ⟨j,hj⟩ := h
  exact Nat.pow_sub_one_dvd_pow_sub_one 3 ⟨j,by rw [hj];ring⟩

lemma lcm_period {g x y M : ℕ} (hg : 0 < g) (hxy : x.Coprime y)
    (hdx : g*x ∣ M) (hdy : g*y ∣ M) : g*x*y ∣ M := by
  obtain ⟨j,hj⟩ := hdx
  rw [hj,mul_assoc] at hdy
  have hv := hxy.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg).mp hdy)
  exact (mul_dvd_mul_left (g*x) hv).trans (dvd_of_eq hj.symm)

lemma glue {s r q a : ℕ} (b : Bool) (hs : 0 < s) (hr : 0 < r) (he : Even s)
    (ho : Odd r) (co : s.Coprime r)
    (hq : 0 < q) (ha : 0 < a) (hqg : overlap b ∣ q) (hag : overlap b ∣ a)
    (hdq : q ∣ 3^s-1) (hda : a ∣ part b r) :
    ∃ n, 0 < n ∧ q ∣ n ∧ n ≤ q*a ∧ n ∣ 3^(s*r)-1 ∧ F n+F (overlap b)=F q+F a := by
  have hg : 0 < overlap b := by cases b <;> decide
  have hg2 : 2 ∣ overlap b := by cases b <;> decide
  obtain ⟨x,rfl⟩ := hqg
  obtain ⟨y,rfl⟩ := hag
  obtain ⟨u,hu⟩ := hdq
  obtain ⟨v,hv⟩ := hda
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hd := overlap_dvd b ho co
  rw [hu,hv,mul_assoc,mul_assoc,Nat.gcd_mul_left] at hd
  have hc : (x*u).Coprime (y*v) := by
    have heq := (Nat.mul_dvd_mul_iff_left hg).mp (hd.trans (dvd_of_eq (mul_one _).symm))
    exact Nat.eq_one_of_dvd_one heq
  have hxy := (hc.of_dvd_left (dvd_mul_right x u)).of_dvd_right (dvd_mul_right y v)
  refine ⟨overlap b*x*y,Nat.mul_pos hq hy,dvd_mul_right ..,
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left y hg),?_,
    add_grids_aux b hr hs co hg2 hg hx hy hu hv hc⟩
  exact lcm_period hg hxy
    ((show overlap b*x ∣ 3^s-1 from ⟨u,hu⟩).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_right ..)))
    ((show overlap b*y ∣ part b r from ⟨v,hv⟩).trans (mult_period b he))

structure Seed where
  anti : Bool
  k : ℕ
  q : ℕ
  s : ℕ
  m : ℕ

def Seed.ok (e : Seed) : Prop := 0 < e.k ∧ 0 < e.q ∧ 0 < e.s ∧
  e.q * e.s = part e.anti e.k ∧
  count e.k e.s (if e.anti then 1 else 0) + (if e.anti then 2 else 0) = 2*e.m

instance (e : Seed) : Decidable e.ok := by unfold Seed.ok;infer_instance

lemma Seed.good (e : Seed) (h : e.ok) :
    0 < e.q ∧ e.q ∣ part e.anti e.k ∧ F e.q = 2*e.m := by
  obtain ⟨hk,hq,hs,he,hm⟩ := h
  refine ⟨hq,⟨_,he.symm⟩,?_⟩
  rw [count_correct _ _ _ hs] at hm
  cases ha : e.anti
  · rw [ha] at he hm
    change e.q*e.s = 3^e.k-1 at he
    rw [period_card hq hk (s := e.s) (by rw [he,Nat.sub_add_cancel (Nat.one_le_pow e.k 3 (by decide))])]
    exact hm
  rw [ha] at he hm
  rw [anti_card hq hk (s := e.s) he]
  exact hm

lemma overlap_count (a : Bool) : F (overlap a) = overlap a := by
  cases a
  · exact (Seed.good ⟨false,1,2,1,1⟩ (by decide +kernel)).2.2
  exact (Seed.good ⟨false,2,4,2,2⟩ (by decide +kernel)).2.2

def Realizes (p B m : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ 2 ∣ q ∧ q ∣ 3^p-1 ∧ F q=2*m

def Anchor (s B m : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ 4 ∣ q ∧ q ∣ 3^s-1 ∧ F q=2*m

def Seed.special (p B : ℕ) (e : Seed) : Prop :=
  e.ok ∧ e.q ≤ B ∧ 2 ∣ e.q ∧ 2*e.k ∣ p

instance (e : Seed) (p B : ℕ) : Decidable (e.special p B) := by
  unfold Seed.special;infer_instance

lemma Seed.realizes {e : Seed} {p B : ℕ} (h : e.special p B) : Realizes p B e.m := by
  obtain ⟨hq,hd,hf⟩ := e.good h.1
  exact ⟨e.q,hq,h.2.1,h.2.2.1,(hd.trans (mult_period e.anti even_two)).trans
    (Nat.pow_sub_one_dvd_pow_sub_one 3 h.2.2.2),hf⟩

def Seed.start (s : ℕ) (e : Seed) : Prop := e.ok ∧ 4 ∣ e.q ∧ e.q ∣ 3^s-1

instance (e : Seed) (s : ℕ) : Decidable (e.start s) := by unfold Seed.start;infer_instance

lemma Seed.anchored {s : ℕ} {e : Seed} (hs : 0 < s) (h : e.start s) :
    Anchor s (3^s) e.m := by
  have hl := Nat.one_lt_pow hs.ne' (by decide : 1 < 3)
  have hq := Nat.le_of_dvd (by omega : 0 < 3^s-1) h.2.2
  exact ⟨e.q,h.1.2.1,by omega,h.2.1,h.2.2,(e.good h.1).2.2⟩

def Seed.inc (r : ℕ) (e : Seed) : Prop :=
  e.ok ∧ overlap e.anti ∣ e.q ∧ e.q ∣ part e.anti r ∧ overlap e.anti ≤ 2*e.m

instance (e : Seed) (r : ℕ) : Decidable (e.inc r) := by unfold Seed.inc;infer_instance

def Seed.delta (e : Seed) := e.m - overlap e.anti / 2

lemma Anchor.bump {s r B m : ℕ} (h : Anchor s B m) {e : Seed} (hi : e.inc r)
    (hs : 0 < s) (hr : 0 < r) (he : Even s) (ho : Odd r) (co : s.Coprime r) :
    Anchor (s*r) (B*(3^r+1)) (m+e.delta) := by
  obtain ⟨q,hq,hB,h4,hd,hf⟩ := h
  obtain ⟨ha,_,ha'⟩ := e.good hi.1
  have hg : overlap e.anti ∣ q := dvd_trans (by cases e.anti <;> decide : overlap e.anti ∣ 4) h4
  obtain ⟨n,hn,hqn,hbound,hn',hcnt⟩ := glue e.anti hs hr he ho co hq ha hg hi.2.1 hd hi.2.2.1
  have hq' : e.q ≤ 3^r+1 := by
    have hh := Nat.one_lt_pow hr.ne' (by decide : 1 < 3)
    have hh' : 0 < part e.anti r ∧ part e.anti r ≤ 3^r+1 := by
      unfold part;split <;> omega
    exact (Nat.le_of_dvd hh'.1 hi.2.2.1).trans hh'.2
  refine ⟨n,hn,hbound.trans (Nat.mul_le_mul hB hq'),h4.trans hqn,hn',?_⟩
  rw [overlap_count,hf,ha'] at hcnt
  have hl := hi.2.2.2
  unfold Seed.delta
  have hor : overlap e.anti = 2 ∨ overlap e.anti = 4 := by cases e.anti <;> decide
  omega

lemma Anchor.widen {s B m : ℕ} (h : Anchor s B m) (r : ℕ) : Anchor (s*r) (B*(3^r+1)) m := by
  obtain ⟨q,hq,hB,h4,hd,hf⟩ := h
  exact ⟨q,hq,hB.trans (Nat.le_mul_of_pos_right _ (by positivity)),h4,hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_right ..)),hf⟩

/-- A bit records a half-count. Each stage offers an optional shift by
one of the admissible increments with the same odd period. -/
def unionShift (w : Seed → ℕ) (x : ℕ) : List Seed → ℕ
  | [] => 0
  | e::es => (x <<< w e) ||| unionShift w x es

lemma choose {w : Seed → ℕ} {x m : ℕ} {L : List Seed}
    (h : (unionShift w x L).testBit m = true) :
    ∃ e ∈ L, ∃ i, x.testBit i = true ∧ m=i+w e := by
  induction L with
  | nil => simp [unionShift] at h
  | cons e es ih =>
    rw [unionShift,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨e,List.mem_cons_self,m-w e,h.2,(Nat.sub_add_cancel h.1).symm⟩
    obtain ⟨a,ha,t,ht,he⟩ := ih h
    exact ⟨a,List.mem_cons_of_mem _ ha,t,ht,he⟩

lemma seed_bit {m : ℕ} {L : List Seed} (h : (unionShift Seed.m 1 L).testBit m = true) :
    ∃ e ∈ L, m=e.m := by
  obtain ⟨e,he,i,hi,rfl⟩ := choose h
  have h0 : (2^0 : ℕ).testBit i = true := hi
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h0
  exact ⟨e,he,by omega⟩

structure Layer where
  r : ℕ
  seeds : List Seed

def Layer.apply (L : Layer) (x : ℕ) := x ||| unionShift Seed.delta x L.seeds

def Layer.test (s : ℕ) (L : Layer) : Bool :=
  decide (0 < L.r) && decide (L.r%2=1) && decide (s.gcd L.r = 1) &&
    L.seeds.all (fun e => decide (e.inc L.r))

def AnchorMask (s B x : ℕ) : Prop := ∀ m, x.testBit m = true → Anchor s B m

lemma Layer.advance {s B x : ℕ} (hs : 0 < s) (he : Even s) (hx : AnchorMask s B x)
    {L : Layer} (hL : L.test s = true) : AnchorMask (s*L.r) (B*(3^L.r+1)) (L.apply x) := by
  intro m hm
  rw [Layer.apply,Nat.testBit_or,Bool.or_eq_true] at hm
  rcases hm with h|h
  · exact (hx m h).widen _
  obtain ⟨e,hi,i,hx',eq⟩ := choose h
  simp only [Layer.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hL
  obtain ⟨⟨⟨hr,ho⟩,co⟩,hv⟩ := hL
  rw [eq]
  exact (hx i hx').bump (hv e hi) hs hr he (Nat.odd_iff.mpr ho) co

def layersOK : ℕ → List Layer → Bool
  | _, [] => true
  | s, L::ls => L.test s && layersOK (s*L.r) ls

def extend : ℕ → List Layer → ℕ
  | x, [] => x
  | x, L::ls => extend (L.apply x) ls

def period : ℕ → List Layer → ℕ
  | s, [] => s
  | s, L::ls => period (s*L.r) ls

def budget : ℕ → List Layer → ℕ
  | B, [] => B
  | B, L::ls => budget (B*(3^L.r+1)) ls

lemma extend_sound {ls : List Layer} {s B x : ℕ} (hs : 0 < s) (he : Even s)
    (hx : AnchorMask s B x) (hl : layersOK s ls = true) {m : ℕ}
    (hm : (extend x ls).testBit m = true) : Realizes (period s ls) (budget B ls) m := by
  induction ls generalizing s B x with
  | nil =>
    obtain ⟨q,hq,hB,h4,hd,hf⟩ := hx m hm
    exact ⟨q,hq,hB,dvd_trans (by decide : 2 ∣ 4) h4,hd,hf⟩
  | cons L ls ih =>
    rw [layersOK,Bool.and_eq_true] at hl
    have hr : 0 < L.r := by
      have ht := hl.1
      simp only [Layer.test,Bool.and_eq_true,decide_eq_true_eq] at ht
      exact ht.1.1.1
    exact ih (Nat.mul_pos hs hr) (he.mul_right _) (Layer.advance hs he hx hl.1) hl.2 hm

def check (N p B s : ℕ) (base extra : List Seed) (ls : List Layer) : Bool :=
  decide (period s ls = p) && decide (budget (3^s) ls ≤ B) &&
  decide (0 < s) && decide (s%2=0) &&
  base.all (fun e => decide (e.start s)) &&
  extra.all (fun e => decide (e.special p B)) &&
  layersOK s ls &&
  let data := extend (unionShift Seed.m 1 base) ls ||| unionShift Seed.m 1 extra ||| 1
  data &&& ones (N+1) == ones (N+1)

theorem check_sound {N p B s : ℕ} {base extra : List Seed} {ls : List Layer}
    (h : check N p B s base extra ls = true) (m : ℕ) (hp : 1 ≤ m) (hm : m ≤ N) : Realizes p B m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨heq,hle⟩,hs⟩,he⟩,hb⟩,hx⟩,hl⟩,hd⟩ := h
  have hm' := congrArg (fun x => Nat.testBit x m) hd
  have hv : (ones (N+1)).testBit m = true := by
    rw [ones_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq];omega
  have h0 : Nat.testBit 1 m = false := Nat.testBit_lt_two_pow
    (Nat.one_lt_pow (by omega) (by decide))
  rw [Nat.testBit_and,Nat.testBit_or,h0,hv,Bool.or_false,Bool.and_true,
    Nat.testBit_or,Bool.or_eq_true] at hm'
  rcases hm' with hm'|hm'
  · have hu : AnchorMask s (3^s) (unionShift Seed.m 1 base) := by
      intro t ht
      obtain ⟨e,hi,rfl⟩ := seed_bit ht
      exact Seed.anchored hs (hb e hi)
    obtain ⟨q,hq,hqB,h2,hq',hf⟩ := extend_sound hs (Nat.even_iff.mpr he) hu hl hm'
    rw [heq] at hq'
    exact ⟨q,hq,hqB.trans hle,h2,hq',hf⟩
  obtain ⟨e,hi,rfl⟩ := seed_bit hm'
  exact Seed.realizes (hx e hi)

/-! ## Increasing the count by an independent period -/

lemma Realizes.witness {s B m : ℕ} (hs : 0 < s) (ha : Realizes s B m) :
    ∃ q t : ℕ, 0 < q ∧ q ≤ B ∧ 2 ∣ q ∧ ¬3 ∣ q ∧ q*t+1=3^s ∧
      {i : ℕ | i ≤ q ∧ (i:ℝ)/q ∈ cantorSet}.ncard=2*m := by
  obtain ⟨q,hq,hl,h2,⟨t,ht⟩,hf⟩ := ha
  have hh := Nat.one_le_pow s 3 (by decide)
  have h3 : 3 ∣ 3^s := by simpa using Nat.pow_dvd_pow 3 hs
  refine ⟨q,t,hq,hl,h2,?_,by omega,(grid_card hq).trans hf⟩
  intro hd
  have := dvd_mul_of_dvd_left hd t
  omega

lemma full_count {r : ℕ} (hr : 0 < r) : F (3^r-1) = 2^r := by
  have ht := Nat.one_lt_pow hr.ne' (by decide : 1 < 3)
  rw [period_card (by omega : 0 < 3^r-1) hr (s := 1) (by rw [mul_one];omega)]
  simp [selected,num_words]

/-- An odd period coprime to the preceding one gives an independent
increment of 2^r - 2 in the count. This operation can be iterated. -/
lemma Realizes.translate {s B m r : ℕ} (hs : 0 < s) (he : Even s)
    (hr : 0 < r) (co : s.Coprime r) (ha : Realizes s B (m+1)) :
    Realizes (s*r) (B*(3^r-1)) (m+2^(r-1)) := by
  obtain ⟨q,hq,hl,h2,hd,hf⟩ := ha
  have h2s : 2 ∣ s := even_iff_two_dvd.mp he
  have ho : Odd r := Nat.coprime_two_left.mp (co.of_dvd_left h2s)
  have h3 := Nat.one_lt_pow hr.ne' (by decide : 1 < 3)
  have h2r : 2 ∣ 3^r-1 := by
    have h := (show 1 ≡ 3 [MOD 2] by decide).pow r
    rw [one_pow] at h
    exact (Nat.modEq_iff_dvd' h3.le).mp h
  obtain ⟨n,hn,hqn,hb,hdn,hc⟩ := glue false hs hr he ho co hq
    (by omega : 0 < 3^r-1) h2 h2r hd (dvd_refl _)
  refine ⟨n,hn,hb.trans (Nat.mul_le_mul_right _ hl),h2.trans hqn,hdn,?_⟩
  rw [overlap_count,hf,full_count hr] at hc
  have hh : (2:ℕ)^r = 2^(r-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hr]
  change F n + 2 = _ at hc
  omega

/-! ## The 103 entries and the eleven shifts -/

def starters : List Seed :=
  [
    ⟨true,1,4,1,2⟩,
    ⟨false,4,20,4,4⟩,
    ⟨false,4,80,1,8⟩,
    ⟨false,8,164,40,10⟩,
    ⟨false,16,3860,11152,12⟩,
    ⟨false,8,328,20,18⟩,
    ⟨false,16,15440,2788,32⟩,
    ⟨false,8,1640,4,64⟩,
    ⟨false,16,63304,680,106⟩,
    ⟨false,8,6560,1,128⟩,
    ⟨false,16,126608,340,194⟩,
    ⟨false,16,131240,328,328⟩,
    ⟨false,16,316520,136,488⟩,
    ⟨false,16,262480,164,648⟩,
    ⟨false,16,1049920,41,920⟩,
    ⟨false,16,633040,68,968⟩,
    ⟨false,16,538084,80,1002⟩,
    ⟨false,16,1076168,40,1714⟩,
    ⟨false,16,2532160,17,1928⟩,
    ⟨false,16,2152336,20,3402⟩,
    ⟨false,16,8609344,5,6554⟩,
    ⟨false,16,5380840,8,8256⟩,
    ⟨false,16,10761680,4,16384⟩,
    ⟨false,16,43046720,1,32768⟩,
    ⟨false,32,60007130468,30880,167626⟩,
    ⟨false,32,141193248160,13124,839808⟩,
    ⟨false,32,564772992640,3281,1031840⟩,
    ⟨false,32,282472589764,6560,1038402⟩,
    ⟨false,32,681257422372,2720,1613106⟩,
    ⟨false,32,1920228174976,965,2236058⟩,
    ⟨false,32,1129890359056,1640,2935026⟩,
    ⟨false,32,2658565550720,697,3094832⟩,
    ⟨false,32,1362514844744,1360,3176938⟩,
    ⟨false,32,1412362948820,1312,3471652⟩,
    ⟨false,32,2259780718112,820,5392882⟩,
    ⟨false,32,2400285218720,772,5626720⟩,
    ⟨false,32,2725029689488,680,6319746⟩,
    ⟨false,32,2824725897640,656,6821640⟩,
    ⟨false,32,3406287111860,544,7895980⟩,
    ⟨false,32,9039122872448,205,10540370⟩,
    ⟨false,32,9601140874880,193,11154368⟩,
    ⟨false,32,5450059378976,340,12637522⟩,
    ⟨false,32,5649451795280,328,13411144⟩]

def supplements : List Seed :=
  [
    ⟨false,1,2,1,1⟩,
    ⟨true,2,10,1,3⟩,
    ⟨false,12,130,4088,6⟩,
    ⟨true,4,82,1,9⟩]

def steps : List Layer :=
  [
  ⟨7,[
    ⟨false,7,2186,1,64⟩]⟩,
  ⟨11,[
    ⟨true,11,2644,67,13⟩,
    ⟨false,11,7702,23,45⟩,
    ⟨false,11,177146,1,1024⟩]⟩,
  ⟨13,[
    ⟨false,13,1594322,1,4096⟩]⟩,
  ⟨17,[
    ⟨false,17,69022,1871,35⟩,
    ⟨true,17,126484,1021,70⟩,
    ⟨true,17,420652,307,155⟩,
    ⟨true,17,1253788,103,597⟩,
    ⟨false,17,129140162,1,65536⟩]⟩,
  ⟨19,[
    ⟨true,19,407668,2851,116⟩,
    ⟨false,19,727778,1597,153⟩,
    ⟨false,19,1162261466,1,262144⟩]⟩,
  ⟨25,[
    ⟨false,5,242,1,16⟩,
    ⟨false,25,8605322,98461,126⟩,
    ⟨true,25,91986604,9211,1702⟩,
    ⟨false,25,94658542,8951,1741⟩,
    ⟨true,25,5611182844,151,111217⟩,
    ⟨false,25,7002385202,121,151876⟩,
    ⟨true,25,13889977204,61,277502⟩,
    ⟨false,25,77026237222,11,1525201⟩]⟩,
  ⟨31,[
    ⟨false,31,6015928202,102673,10882⟩,
    ⟨true,31,89738979556,6883,156273⟩,
    ⟨false,31,904353435262,683,1573220⟩]⟩,
  ⟨37,[
    ⟨true,37,4182035143084,107671,639251⟩,
    ⟨true,37,24436094095132,18427,3732858⟩]⟩,
  ⟨23,[
    ⟨false,23,2003046358,47,89241⟩,
    ⟨false,23,94143178826,1,4194304⟩]⟩,
  ⟨29,[
    ⟨false,29,2404961186,28537,8846⟩,
    ⟨true,29,11267505724,6091,44198⟩,
    ⟨true,29,131224430908,523,513447⟩,
    ⟨false,29,1163226734998,59,4549753⟩]⟩,
  ⟨27,[
    ⟨false,3,26,1,4⟩,
    ⟨true,9,1036,19,14⟩,
    ⟨false,9,1514,13,28⟩,
    ⟨true,9,2812,7,38⟩,
    ⟨false,9,19682,1,256⟩,
    ⟨true,27,382676644,19927,392⟩,
    ⟨true,27,392243068,19441,635⟩,
    ⟨false,27,71456258,106717,784⟩,
    ⟨false,27,92416922,82513,949⟩,
    ⟨false,27,161569538,47197,1606⟩,
    ⟨false,27,928931354,8209,8626⟩,
    ⟨false,27,774880346,9841,19684⟩,
    ⟨true,27,1549603228,4921,21494⟩,
    ⟨false,27,5381508458,1417,47413⟩,
    ⟨false,27,10073444498,757,114754⟩,
    ⟨true,27,10847222596,703,117914⟩,
    ⟨false,27,17611079642,433,154750⟩,
    ⟨true,27,29442461332,259,259148⟩,
    ⟨true,27,57335319436,133,504227⟩,
    ⟨false,27,69959609954,109,615613⟩,
    ⟨true,27,206097229324,37,1813325⟩,
    ⟨true,27,401347236052,19,3532046⟩,
    ⟨false,27,586584421922,13,5173012⟩,
    ⟨true,27,1089371069284,7,9586982⟩]⟩]

theorem covered (m : ℕ) (hp : 1 ≤ m) (hm : m ≤ 16777216) : Realizes 5342931457063200 (10^130) m :=
  check_sound (s := 32) (base := starters) (extra := supplements) (ls := steps)
    (by decide +kernel) m hp hm

/-! ## Consecutive counts and their translates -/

/-- Every positive even count up to 33,554,432 occurs at an even denominator
coprime to three and at most 10^130. All denominators divide 3^P-1 for the
same P. -/
theorem consecutive (m : ℕ) (hp : 1 ≤ m) (hm : m ≤ 16777216) :
    ∃ q t : ℕ, 0 < q ∧ q ≤ 10^130 ∧ 2 ∣ q ∧ ¬3 ∣ q ∧ q*t+1=3^5342931457063200 ∧
      {i : ℕ | i ≤ q ∧ (i:ℝ)/q ∈ cantorSet}.ncard = 2*m :=
  Realizes.witness (by decide : 0 < 5342931457063200) (covered m hp hm)

/-- Whole blocks of 16,777,216 adjacent positive even values, for every
exponent r coprime to P. For instance one can take r = 1 + j*P. -/
theorem translated {r : ℕ} (hr : 0 < r) (hc : Nat.Coprime 5342931457063200 r)
    {u : ℕ} (hu : u < 16777216) :
    ∃ q t : ℕ, 0 < q ∧ q ≤ 10^130*(3^r-1) ∧ 2 ∣ q ∧ ¬3 ∣ q ∧
      q*t+1=3^(5342931457063200*r) ∧
      {i : ℕ | i ≤ q ∧ (i:ℝ)/q ∈ cantorSet}.ncard = 2^r+2*u := by
  have hp : 0 < 5342931457063200 := by decide
  have he : Even 5342931457063200 := ⟨2671465728531600,rfl⟩
  have h := Realizes.translate hp he hr hc (covered (u+1) (by omega) hu)
  have ht := Realizes.witness (Nat.mul_pos hp hr) h
  rwa [show 2^r+2*u = 2*(u+2^(r-1)) by
    have hpow : (2:ℕ)^r = 2^(r-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hr]
    omega]

end CantorCounts

theorem OMA.solution : OMA.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro t ht hu _
  obtain ⟨q,s,hq,_,_,h3,he,hf⟩ := CantorCounts.consecutive (4*t+3) (by omega) (by omega)
  exact ⟨5342931457063200,q,s,by decide,hq,h3,he,hf⟩
