import OMAReductions.R_oeis_a269361_R1_H2_R3
import Mathlib.Algebra.Ring.GeomSum

/-!
# One arithmetic test per odd part in A269361

Credit: @flash631. This builds on the matching in #399451 and
@Cameron-Lyons, #334090, on the rank of a forced neighbor.

Let m(u) be the least positive compatible multiplier. Work below the
first power of two strictly above both u and m(u). Every larger power
of two with a matching at x = 2^e u contains this whole interval.
Indeed the source sent to x is compatible with u, so m(u) lies below
the cutoff even if u is a strict local minimum.

When every neighbor occurs only once in this interval, H1 seeks one
source whose first choice is marked. When a neighbor occurs at least
twice, H2 permits a collective shortage of cheaper choices. These
tests require no matching as input. They also permit neighbors above u.

The proof handles two infinite families directly. Odd powers give the
multiplier (2^M+1)/(2^j+1) for a product (2^j+1)p with p fibbinary.
For 3(2^n-1), six progressions give a source compatible with 9.
The conclusion holds at every power of two and only uses marks
that are themselves compatible with a bounded positive integer.
-/

open OMA.S_oeis_a269361
namespace OMA.R_oeis_a269361_R1_H2_R3_H2_R1

/-- No neighbor has a second dyadic copy in the first interval containing
both u and its least multiplier. Choose one neighbor, possibly a later one. -/
def H1 : Prop :=
  let m := fun x : ℕ => sInf {z : ℕ | 0 < z ∧ IsFibbinary (x*z)}
  ∃ A : ℕ, ∀ u : ℕ, u%4=1 → 2^u.log2 ≤ m u → 13 < m (m (m u)) →
    (∀ n : ℕ, 2 ≤ n → u ≠ 3*(2^n-1)) →
    (∀ j p : ℕ, 2 ≤ j → IsFibbinary p → u ≠ (2^j+1)*p) →
    ∃ w : ℕ, 0 < w ∧ w < 2^((m u).log2+1) ∧ IsFibbinary (u*w) ∧ m (m w) ≤ A

/-- At least the first neighbor occurs twice. For each selected source find
a marked threshold. All cheaper legal choices together must fit into fewer
labels than there are selected sources. The sets can use several odd parts. -/
def H2 : Prop :=
  let m := fun x : ℕ => sInf {z : ℕ | 0 < z ∧ IsFibbinary (x*z)}
  ∃ B : ℕ, ∀ u : ℕ, u%4=1 → m u < 2^u.log2 → 13 < m (m (m u)) →
    B < m u → B < m (m u) →
    (∀ n : ℕ, 2 ≤ n → u ≠ 3*(2^n-1)) →
    (∀ j p : ℕ, 2 ≤ j → IsFibbinary p → u ≠ (2^j+1)*p) →
    ∃ W Y : Finset ℕ, Y.card < W.card ∧
      ∀ w ∈ W, 0 < w ∧ w < 2^(u.log2+1) ∧ w ≠ u ∧ IsFibbinary (u*w) ∧
        ∃ v : ℕ, 0 < v ∧ IsFibbinary (w*v) ∧ m v ≤ B ∧
          ∀ z : ℕ, 1 < z → z ≠ w → z < v → IsFibbinary (w*z) → z ∈ Y

-- pairF and lowBlock adapted from @Cameron-Lyons, #334090.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aafddc6fdbc5d8d0470dfd1170adf4843a4eda3e/proofs/oeis-a269361.R1.H2.R2.H2.lean
theorem pairF (x b : ℕ) (hb : b < 2) :
    IsFibbinary (2*x+b) ↔ IsFibbinary x ∧ x%2+b<2 := by
  have div : (2*x+b)/2 = x := by omega
  have step (i : ℕ) : (2*x+b).testBit (i+1) = x.testBit i := by
    rw [Nat.testBit_succ,div]
  have head : (¬ ((2*x+b).testBit 0 = true ∧ (2*x+b).testBit (0+1) = true)) ↔
      x%2+b<2 := by
    rw [step]
    simp only [Nat.testBit_zero,decide_eq_true_eq]
    omega
  constructor
  · intro h
    exact ⟨fun i => by simpa only [step] using h (i+1),head.mp (h 0)⟩
  · rintro ⟨h,t⟩ (_|i)
    · exact head.mpr t
    · simpa only [step] using h i

theorem lowBlock {x : ℕ} (h : IsFibbinary x) (n : ℕ) :
    IsFibbinary (x%2^n) := by
  rintro i ⟨p,q⟩
  rw [Nat.testBit_mod_two_pow] at p q
  exact h i ⟨(Bool.and_eq_true_iff.mp p).2,(Bool.and_eq_true_iff.mp q).2⟩

theorem splitF (n H L : ℕ) (hl : L < 2^n) :
    IsFibbinary (2^n*H+L) ↔
      IsFibbinary H ∧ IsFibbinary L ∧ (H%2=0 ∨ 2*L < 2^n) := by
  induction n generalizing L with
  | zero =>
    have z : L = 0 := by simpa using hl
    have f : IsFibbinary 0 := FibGraph.fibOfMask (by decide)
    simp [z, f]
  | succ n ih =>
    rw [pow_succ'] at hl ⊢
    have split : 2*2^n*H+L = 2*(2^n*H+L/2)+L%2 := by
      rw [Nat.mul_add,Nat.mul_assoc]
      omega
    rw [split, pairF _ _ (by omega), ih (L/2) (by omega)]
    by_cases hn : n = 0
    · subst n
      have hl' : L/2 = 0 := by simp only [pow_zero] at hl; omega
      have fl : IsFibbinary L := FibGraph.fibOfMask (by
        simp only [pow_zero] at hl
        rcases (by omega : L=0 ∨ L=1) with rfl|rfl <;> decide)
      have f : IsFibbinary 0 := FibGraph.fibOfMask (by decide)
      simp only [hl', pow_zero, one_mul, Nat.add_zero, f, fl, true_and]
      constructor
      · rintro ⟨⟨fh,_⟩,e⟩
        exact ⟨fh,by omega⟩
      · rintro ⟨fh,e⟩
        exact ⟨⟨fh, by omega⟩,by omega⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have ev : (2^(k+1)*H+L/2)%2 = (L/2)%2 := by
        rw [pow_succ',Nat.mul_assoc]
        omega
      have ff : IsFibbinary L ↔ IsFibbinary (L/2) ∧ (L/2)%2+L%2<2 := by
        simpa only [Nat.div_add_mod] using pairF (L/2) (L%2) (by omega)
      rw [ff, ev, pow_succ']
      constructor
      · rintro ⟨⟨fh,fl,e⟩,p⟩
        exact ⟨fh,⟨fl,p⟩,by omega⟩
      · rintro ⟨fh,⟨fl,p⟩,e⟩
        exact ⟨⟨fh,fl,by omega⟩,p⟩


theorem spread {j : ℕ} (hj : 2 ≤ j) : IsFibbinary (2^j+1) := by
  have lo : (4 : ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) hj
  have one : IsFibbinary 1 := FibGraph.fibOfMask (by decide)
  simpa only [Nat.mul_one] using
    (splitF j 1 1 (by omega)).mpr ⟨one,one,.inr (by omega)⟩

theorem period {j k p : ℕ} (hj : 2 ≤ j) (hp : 0 < p) (hx : (2^j+1)*p < 2^k) :
    ∃ M w : ℕ, j ≤ M ∧ 2*p < 2^M ∧ 0 < w ∧ w < 2^k ∧ (2^j+1)*w = 2^M+1 := by
  let t := k / (2*j)
  let M := j*(2*t+1)
  have eq : M = 2*j*t+j := by unfold M; ring
  have e : 2*j*t+k%(2*j) = k := Nat.div_add_mod _ _
  have r := Nat.mod_lt k (show 0 < 2*j by omega)
  have le : j ≤ M := by omega
  have hk : M ≤ k+j := by omega
  have hk' : k+1 ≤ j+M := by omega
  have div : 2^j+1 ∣ 2^M+1 := by
    have h : Odd (2*t+1) := ⟨t,by omega⟩
    simpa only [one_pow, ← pow_mul] using h.nat_add_dvd_pow_add_pow (2^j) 1
  obtain ⟨w,hw⟩ := div
  have hp' : 2^j*p+p < 2^k := by simpa only [Nat.add_mul,one_mul] using hx
  have small : 2*p < 2^M := by
    refine Nat.lt_of_mul_lt_mul_left (a:=2^j) ?_
    have bound := Nat.pow_le_pow_right (by decide : 0<2) hk'
    rw [pow_succ',pow_add] at bound
    rw [← Nat.mul_assoc, Nat.mul_comm (2^j) 2, Nat.mul_assoc]
    omega
  refine ⟨M,w,le,small,?_,?_,hw.symm⟩
  · by_contra! h
    have : w = 0 := by omega
    simp [this] at hw
  · refine Nat.lt_of_mul_lt_mul_left (a:=2^j+1) ?_
    have b := Nat.pow_le_pow_right (by decide : 0<2) hk
    rw [pow_add,Nat.mul_comm] at b
    rw [← hw, Nat.add_mul, one_mul]
    omega

theorem choices {j M w : ℕ} (hj : 2 ≤ j) (hle : j ≤ M) (hw : (2^j+1)*w=2^M+1)
    {u : ℕ} (hu : 0 < u) (hf : IsFibbinary (w*u)) :
    ∃ v : ℕ, 0 < v ∧ v ≤ u ∧ IsFibbinary (w*v) ∧ IsFibbinary v := by
  by_cases hl : 2^j+1 ≤ u
  · exact ⟨2^j+1, Nat.succ_pos _, hl, by rw [Nat.mul_comm,hw]; exact spread (by omega), spread hj⟩
  refine ⟨u,hu,le_rfl,hf,?_⟩
  by_cases he : u = 2^j
  · simpa only [he,Nat.mul_one] using
      (FibGraph.fibShift j 1).mpr (FibGraph.fibOfMask (by decide))
  have eq : w ≡ 1 [MOD 2^j] := by
    obtain ⟨z,hz⟩ := Nat.pow_dvd_pow 2 hle
    rw [hz,Nat.add_mul,one_mul] at hw
    calc
      w ≡ 2^j*w+w [MOD 2^j] := by simp [Nat.ModEq]
      _ = 2^j*z+1 := hw
      _ ≡ 1 [MOD 2^j] := by simp [Nat.ModEq]
  have e : w*u%2^j = u := by
    have h : w*u%2^j = 1*u%2^j := eq.mul_right u
    rw [h,one_mul,Nat.mod_eq_of_lt (by omega)]
  simpa only [e] using lowBlock hf j

/-- A sparse factor produces a witness for each choice of successor at one source. -/
theorem twoBlocks {j k p x : ℕ} (hj : 2 ≤ j) (hf : IsFibbinary p)
    (ex : x = (2^j+1)*p) (hx : 0 < x) (hk : x < 2^k) :
    ∃ w : ℕ, 0 < w ∧ w < 2^k ∧ w ≠ x ∧ IsFibbinary (x*w) ∧
      (IsFibbinary w ∨ ∀ u : ℕ, 0 < u → IsFibbinary (w*u) →
        ∃ v : ℕ, 0 < v ∧ v ≤ u ∧ IsFibbinary (w*v) ∧ IsFibbinary v) := by
  have hp : 0 < p := by
    by_contra! h
    have z : p = 0 := by omega
    simp [z] at ex
    omega
  have hq : 2^j+1 ≤ x := by rw [ex]; exact Nat.le_mul_of_pos_right _ hp
  obtain ⟨M,w,le,small,hw,hw',e⟩ := period hj hp (ex ▸ hk)
  by_cases h : w = x
  · subst w
    by_cases eq : x = 2^j+1
    · have gt : 1 < x := by
        have pow : 0 < 2^j := by positivity
        omega
      exact ⟨1,by decide,by omega,by omega,by rw [Nat.mul_one,eq]; exact spread hj,
        .inl (FibGraph.fibOfMask (by decide))⟩
    exact ⟨2^j+1, Nat.succ_pos _, by omega, Ne.symm eq, by
      rw [Nat.mul_comm,e]
      exact spread (by omega), .inl (spread hj)⟩
  refine ⟨w,hw,hw',h,?_,.inr (fun u hu fu => choices hj le e hu fu)⟩
  rw [ex,Nat.mul_right_comm,e,Nat.add_mul,one_mul]
  exact (splitF M p p (by omega)).mpr ⟨hf,hf,.inr small⟩

theorem block21 {n a L : ℕ} (ha : a = 1 ∨ a = 2)
    (hl : L < 2^n) (hf : IsFibbinary L) (hc : a = 1 → 2*L < 2^n) :
    IsFibbinary (2^n*(21*a)+L) := by
  apply (splitF _ _ _ hl).mpr
  rcases ha with h|h <;> subst a
  · exact ⟨FibGraph.fibOfMask (by decide),hf,.inr (hc rfl)⟩
  · exact ⟨FibGraph.fibOfMask (by decide),hf,.inl (by decide)⟩

theorem foldBlocks (n C E w k : ℕ)
    (hw : 3*w = 2^n*k+C+k+1) (he : C+k+E+1 = 2^n) :
    3*(2^n-1)*w = 2^n*(2^n*k+C)+E := by
  have hq : 2^n-1+1=2^n := by omega
  suffices h : 3*(2^n-1)*w + 3*w = 2^n*(2^n*k+C)+E + 3*w from Nat.add_right_cancel h
  calc
    _ = (2^n-1+1)*(3*w) := by ring
    _ = _ := by rw [hq,hw]; nlinarith only [he]

/-- Increasing n by six prepends complementary six-bit words to the two low blocks. -/
theorem run6 (t n k a d w C E : ℕ) (hn : 2 ≤ n) (ha : a = 1 ∨ a = 2)
    (hk : k%2=0) (hfk : IsFibbinary k)
    (hfc : IsFibbinary (3*k+a)) (hfd : IsFibbinary d)
    (hd : 2*d < 2^n) (hb : 3*k+a ≤ 32)
    (hw : 3*w = 2^n*k+C+k+1) (he : C+k+E+1 = 2^n)
    (hw9 : 9*w = 2^n*(3*k+a)+d)
    (hc : C%2=0) (fc : IsFibbinary C) (fe : IsFibbinary E)
    (sc : a=1 → 2*C < 2^n) (se : a=2 → 2*E < 2^n) :
    ∃ v : ℕ, 0 < v ∧ v < 4*2^(n+6*t) ∧
      IsFibbinary (3*(2^(n+6*t)-1)*v) ∧ IsFibbinary (v*9) := by
  induction t generalizing n w C E with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    have cap := Nat.mul_le_mul_left (2^n) hb
    refine ⟨w,by omega,by omega,?_,?_⟩
    · rw [foldBlocks n C E w k hw he]
      have even : (2^n*k+C)%2=0 := by simp [Nat.mul_mod,Nat.add_mod,hk,hc]
      exact (splitF n _ E (by omega)).mpr
        ⟨(splitF n k C (by omega)).mpr ⟨hfk,fc,.inl hk⟩,fe,.inl even⟩
    · rw [Nat.mul_comm,hw9]
      exact (splitF n _ d (by omega)).mpr ⟨hfc,hfd,.inr hd⟩
  | succ t ih =>
    rw [show n+6*(t+1)=(n+6)+6*t by omega]
    have eq : (2:ℕ)^(n+6) = 2^n*64 := by rw [pow_add]; rfl
    have hq : 2^n%2=0 :=
      Nat.mod_eq_zero_of_dvd (show 2^1 ∣ 2^n from Nat.pow_dvd_pow 2 (by omega))
    refine ih (n+6) (w+2^n*(7*(3*k+a))) (2^n*(21*a)+C) (2^n*(21*(3-a))+E)
      (by omega) (by rw [eq]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [eq]
      nlinarith only [hw]
    · rw [eq]
      rcases ha with rfl|rfl <;> norm_num <;> omega
    · rw [eq]
      nlinarith only [hw9]
    · simp [Nat.add_mod,Nat.mul_mod,hq,hc]
    · exact block21 ha (by omega) fc sc
    · exact block21 (by omega) (by omega) fe (by intro h; exact se (by omega))
    · intro h
      rw [eq,h]
      omega
    · intro h
      rw [eq,h]
      norm_num
      omega

/-- The least power of two strictly above 3*(2^n-1) is 4*2^n for n at least two. -/
theorem three (n : ℕ) (hn : 2 ≤ n) :
    ∃ v : ℕ, 0 < v ∧ v < 4*2^n ∧
      IsFibbinary (3*(2^n-1)*v) ∧ IsFibbinary (v*9) := by
  let t := (n-2)/6
  have mod6 : n = 2+6*t ∨ n = 3+6*t ∨ n = 4+6*t ∨ n = 5+6*t ∨
      n = 6+6*t ∨ n = 7+6*t := by unfold t; omega
  rcases mod6 with h|h|h|h|h|h <;> rw [h]
  · apply run6 t 2 0 2 1 1 2 1 <;> first | decide | exact FibGraph.fibOfMask (by decide)
  · apply run6 t 3 0 1 1 1 2 5 <;> first | decide | exact FibGraph.fibOfMask (by decide)
  · apply run6 t 4 10 2 1 57 0 5 <;> first | decide | exact FibGraph.fibOfMask (by decide)
  · apply run6 t 5 2 2 5 29 20 9 <;> first | decide | exact FibGraph.fibOfMask (by decide)
  · apply run6 t 6 2 2 1 57 40 21 <;> first | decide | exact FibGraph.fibOfMask (by decide)
  · apply run6 t 7 10 2 17 457 80 37 <;> first | decide | exact FibGraph.fibOfMask (by decide)

/-- The stronger statement at every power-of-two cutoff. -/
theorem window : H1 → H2 →
    ∃ D : ℕ, ∀ n x : ℕ, 0 < x → x < 2^n → oddPart x % 4 = 1 →
    let U := {w : ℕ | 0 < w ∧ w < 2^n ∧ w ≠ x ∧ IsFibbinary (x*w)}
    ∀ s : ℕ → ℕ, Set.InjOn s U →
      (∀ w ∈ U, 1 < s w ∧ s w ≤ x ∧ s w ≠ w ∧ IsFibbinary (w*s w)) →
      x ∈ s '' U →
      ∃ w ∈ U, ∃ v : ℕ, (v = w ∨ (0 < v ∧ v ≤ s w ∧ IsFibbinary (w*v))) ∧
        ∃ y : ℕ, 0 < y ∧ y ≤ D ∧ IsFibbinary (v*y) := by
  classical
  rintro ⟨A,high⟩ ⟨B,low⟩
  let m := fun x : ℕ => sInf {z : ℕ | 0 < z ∧ IsFibbinary (x*z)}
  have spec (w : ℕ) (hw : 0 < w) : 0 < m w ∧ IsFibbinary (w*m w) := by
    obtain ⟨y,hy,hf⟩ := FibGraph.compatibleAbove hw 0
    exact Nat.sInf_mem (s := {z : ℕ | 0 < z ∧ IsFibbinary (w*z)}) ⟨y,hy,hf⟩
  have least {w v : ℕ} (hv : 0 < v) (f : IsFibbinary (w*v)) : m w ≤ v :=
    Nat.sInf_le (s := {z : ℕ | 0 < z ∧ IsFibbinary (w*z)}) ⟨hv,f⟩
  let D := max 13 (max A B)
  have big : 13 ≤ D ∧ A ≤ D ∧ B ≤ D := by unfold D; omega
  refine ⟨D,?_⟩
  intro n x hx lt cls U s hs valid cover
  obtain ⟨e,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  rw [eq,FibGraph.oddPartSplit _ hu] at cls
  have ux : u ≤ x := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have ut : u < 2^n := ux.trans_lt lt
  have shift (w : ℕ) : IsFibbinary (x*w) ↔ IsFibbinary (u*w) := by
    rw [eq,Nat.mul_assoc,FibGraph.fibShift]
  obtain ⟨p,hp,ep⟩ := cover
  have fup := (shift p).mp hp.2.2.2
  have mt : m u < 2^n := (least hp.1 fup).trans_lt hp.2.1
  by_contra avoid
  have no (w : ℕ) (hw : w ∈ U) (v : ℕ)
      (hv : v = w ∨ (0 < v ∧ v ≤ s w ∧ IsFibbinary (w*v))) : D < m v := by
    have pos : 0 < v := hv.elim (fun h => h.symm ▸ hw.1) (fun h => h.1)
    exact lt_of_not_ge fun h =>
      avoid ⟨w,hw,v,hv,m v,(spec v pos).1,h,(spec v pos).2⟩
  have du : D < m u := no p hp u (.inr ⟨hu.pos,by rwa [ep],by rwa [Nat.mul_comm]⟩)
  have heavy (w : ℕ) (hw : 0 < w) (wt : w < 2^n) (fw : IsFibbinary (u*w)) :
      D < m w := by
    by_cases h : w = x
    · exact no p hp w (.inr ⟨hw,by rw [ep,h],by rw [h,Nat.mul_comm]; exact hp.2.2.2⟩)
    exact no w ⟨hw,wt,h,(shift w).mpr fw⟩ w (.inl rfl)
  have deep (w : ℕ) (hw : 0 < w) (wt : w < 2^n) (fw : IsFibbinary (u*w)) :
      D < m (m w) := by
    obtain ⟨hm,fm⟩ := spec w hw
    by_cases h : w = x
    · have le : m w ≤ u := least hu.pos (by rwa [Nat.mul_comm])
      exact heavy _ hm (le.trans_lt ut) ((shift _).mp (by rw [← h]; exact fm))
    have mem : w ∈ U := ⟨hw,wt,h,(shift w).mpr fw⟩
    obtain ⟨pos,_,_,f⟩ := valid w mem
    exact no w mem _ (.inr ⟨hm,least (by omega) f,fm⟩)
  obtain ⟨mu,fu⟩ := spec u hu.pos
  have du2 := heavy _ mu mt fu
  have du3 := deep _ mu mt fu
  have noProduct (j r : ℕ) (hj : 2 ≤ j) (hr : IsFibbinary r)
      (pr : u = (2^j+1)*r) : False := by
    obtain ⟨w,hw,wt,_,fw,alt⟩ := twoBlocks hj hr pr hu.pos ut
    rcases alt with f|a
    · have one : m w ≤ 1 := least (by decide) (by rwa [Nat.mul_one])
      exact (heavy _ hw wt fw).not_ge (by omega)
    obtain ⟨hm,fm⟩ := spec w hw
    obtain ⟨v,hv,le,fv,f⟩ := a _ hm fm
    have h : v = m w := le_antisymm le (least hv fv)
    have one : m v ≤ 1 := least (by decide) (by rwa [Nat.mul_one])
    rw [h] at one
    exact (deep _ hw wt fw).not_ge (by omega)
  have noThree (j : ℕ) (hj : 2 ≤ j) (pr : u = 3*(2^j-1)) : False := by
    have lo : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) hj
    have gap : j+2 ≤ n := by
      by_contra! h
      have q := Nat.pow_le_pow_right (by decide : 0<2) (show n ≤ j+1 by omega)
      rw [pow_succ'] at q
      omega
    have cap := Nat.pow_le_pow_right (by decide : 0<2) gap
    rw [pow_add,show 2^2=4 by decide,Nat.mul_comm] at cap
    obtain ⟨w,hw,wt,fw,f9⟩ := three j hj
    have le : m w ≤ 9 := least (by decide) f9
    exact (heavy w hw (wt.trans_le cap) (by rw [pr]; exact fw)).not_ge (by omega)
  have scale {r : ℕ} (pos : 0 < r) (rt : r < 2^n) :
      2^(r.log2+1) ≤ 2^n :=
    Nat.pow_le_pow_right (by decide) ((Nat.log2_lt pos.ne').mpr rt)
  rcases le_or_gt (2^u.log2) (m u) with hi|lo
  · obtain ⟨w,hw,wt,fw,small⟩ :=
      high u cls hi (lt_of_le_of_lt big.1 du3) noThree noProduct
    exact (deep w hw (wt.trans_le (scale mu mt)) fw).not_ge (small.trans big.2.1)
  obtain ⟨W,Y,count,choices⟩ :=
    low u cls lo (lt_of_le_of_lt big.1 du3) (lt_of_le_of_lt big.2.2 du)
      (lt_of_le_of_lt big.2.2 du2) noThree noProduct
  have sub : (↑W : Set ℕ) ⊆ U := by
    intro w hw
    obtain ⟨pos,bnd,ne,fw,_⟩ := choices w hw
    refine ⟨pos,bnd.trans_le (scale hu.pos ut),?_,(shift w).mpr fw⟩
    intro h
    by_cases he : e = 0
    · exact ne (by rw [h,eq,he,pow_zero,one_mul])
    have tw : 2 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ e by omega)
    have l := Nat.mul_le_mul_right u tw
    have bit := Nat.log2_self_le hu.pos.ne'
    rw [pow_succ'] at bnd
    omega
  apply count.not_ge
  refine Finset.card_le_card_of_injOn s ?_ (hs.mono sub)
  intro w hw
  obtain ⟨_,_,_,_,v,hv,fv,small,cheap⟩ := choices w hw
  obtain ⟨pos,_,ne,fw⟩ := valid w (sub hw)
  refine cheap (s w) pos ne ?_ fw
  exact lt_of_not_ge fun le =>
    (no w (sub hw) v (.inr ⟨hv,le,fv⟩)).not_ge (small.trans big.2.2)

theorem main : H1 → H2 → OMA.R_oeis_a269361_R1_H2_R3.H2 := by
  intro hi lo
  obtain ⟨D,ok⟩ := window hi lo
  refine ⟨D,fun B => ⟨2^B,Nat.lt_two_pow_self,?_⟩⟩
  intro x hx lt h U s inj val cov
  obtain ⟨w,hw,v,why,mark⟩ := ok B x hx lt h s inj val cov
  exact ⟨w,hw,v,why,.inr (.inl mark)⟩

end OMA.R_oeis_a269361_R1_H2_R3_H2_R1
