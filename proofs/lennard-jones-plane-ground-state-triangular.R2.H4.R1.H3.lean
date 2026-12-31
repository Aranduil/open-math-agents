import OMAReductions.R_lennard_jones_plane_ground_state_triangular_R2_H4_R1
import Mathlib
/- 根据 Keqin Hu 等，FormalChem/FormalChem-Research (Apache-2.0)
LJ2DCrystallization/Crystallization 下的证明裁剪和移植到 Lean 4.33.1。
原作的若干解析估计和区间算法改编自 OpenAI, openai/math 090 (Apache-2.0)。
本移植只证明二维有限粒子的能量下界。区间运算、覆盖证明、与题设的衔接和归约均有修改。
来源 https://github.com/FormalChem/FormalChem-Research/tree/a68103d12023fe99f370aa08329108d8eef9e976/lean/FormalChemResearch/LJ2DCrystallization/Crystallization -/

section
open MeasureTheory Set Filter
open scoped Topology
namespace LJKernelIV
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def scale : ℤ := 2^160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scale_pos : (0:ℝ) < (scale:ℤ) := by norm_num [scale]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scale_int_pos : 0 < scale := by norm_num [scale]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
structure RI where
  lp : ℕ
  ln : ℕ
  hp : ℕ
  hn : ℕ
  lz : lp = 0 ∨ ln = 0
  hz : hp = 0 ∨ hn = 0
  deriving DecidableEq
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.lo (a : RI) : ℤ := (a.lp:ℤ) - a.ln
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.hi (a : RI) : ℤ := (a.hp:ℤ) - a.hn
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.ofI (x y : ℤ) : RI :=
  ⟨x.toNat,(-x).toNat,y.toNat,(-y).toNat,by omega,by omega⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
@[simp] theorem RI.lo_ofI (x y : ℤ) : (RI.ofI x y).lo = x := by simp [RI.ofI,RI.lo]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
@[simp] theorem RI.hi_ofI (x y : ℤ) : (RI.ofI x y).hi = y := by simp [RI.ofI,RI.hi]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.parts (p n q m : ℕ) : RI :=
  ⟨Nat.sub p n,Nat.sub n p,Nat.sub q m,Nat.sub m q,
    by simp only [Nat.sub_eq]; omega,by simp only [Nat.sub_eq]; omega⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
@[simp] lemma RI.lo_parts (p n q m : ℕ) : (RI.parts p n q m).lo = (p:ℤ) - n := by
  simp only [RI.parts, RI.lo, Nat.sub_eq]; omega
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
@[simp] lemma RI.hi_parts (p n q m : ℕ) : (RI.parts p n q m).hi = (q:ℤ) - m := by
  simp only [RI.parts, RI.hi, Nat.sub_eq]; omega
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.Mem (a : RI) (x : ℝ) : Prop := (a.lo:ℝ) ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ a.hi
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.point (n : ℤ) := RI.ofI (scale*n) (scale*n)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.add (a b : RI) := RI.parts (Nat.add a.lp b.lp) (Nat.add a.ln b.ln)
  (Nat.add a.hp b.hp) (Nat.add a.hn b.hn)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.neg (a : RI) : RI := ⟨a.hn,a.hp,a.ln,a.lp,a.hz.symm,a.lz.symm⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.sub (a b : RI) := a.add b.neg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def fmax (x y : ℕ) := Nat.add x (Nat.sub y x)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem fmax_eq (x y : ℕ) : fmax x y = max x y := by
  simp only [fmax,Nat.add_eq,Nat.sub_eq]; omega
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.rawMul (a b : RI) : RI :=
  RI.parts (Nat.add (Nat.mul a.lp b.lp) (Nat.mul a.hn b.hn))
    (fmax (Nat.mul a.ln b.hp) (Nat.mul a.hp b.ln))
    (fmax (Nat.mul a.ln b.ln) (Nat.mul a.hp b.hp))
    (Nat.add (Nat.mul a.lp b.hn) (Nat.mul a.hn b.lp))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.divNat (a : RI) (n : ℕ) : RI :=
  RI.parts (Nat.div a.lp n) (Nat.div (Nat.add a.ln (Nat.sub n 1)) n)
    (Nat.succ (Nat.div a.hp n)) (Nat.div (Nat.add a.hn (Nat.sub n 1)) n)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.mul (a b : RI) := (a.rawMul b).divNat 1461501637330902918203684832716283019655932542976
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.ediv_parts (p k n : ℕ) (hz : p = 0 ∨ k = 0) (hn : 0 < n) :
    (↑(p/n):ℤ) - ↑((k+(n-1))/n) = ((p:ℤ)-k)/n := by
  rw [Int.natCast_ediv,Int.natCast_ediv, Int.natCast_add, Nat.cast_sub hn, Nat.cast_one]
  rcases hz with rfl|rfl
  · simp only [Nat.cast_zero,Int.zero_ediv,zero_sub]
    have hn' : 0 < (n:ℤ) := by omega
    have h := (Int.ediv_eq_iff_of_pos (x := (k:ℤ)+(n-1:ℤ)) hn').mp rfl
    rw [eq_comm,Int.ediv_eq_iff_of_pos hn',neg_mul]
    omega
  · simp only [Nat.cast_zero,add_zero,zero_add,sub_zero]
    rw [Int.ediv_eq_zero_of_lt (a := (n:ℤ)-1) (b := (n:ℤ)) (by omega) (by omega)]
    ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.div_lo (a : RI) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).lo = a.lo/n := by
  rw [RI.divNat,RI.lo_parts]
  exact RI.ediv_parts a.lp a.ln n a.lz hn
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.div_hi (a : RI) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).hi = a.hi/n+1 := by
  rw [RI.divNat,RI.hi_parts, Nat.cast_succ,add_sub_right_comm]
  exact congrArg (· + 1) (RI.ediv_parts a.hp a.hn n a.hz hn)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.neg_lo (a : RI) : a.neg.lo = -a.hi := by simp [RI.neg,RI.lo,RI.hi]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.neg_hi (a : RI) : a.neg.hi = -a.lo := by simp [RI.neg,RI.lo,RI.hi]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.add_lo (a b : RI) : (a.add b).lo = a.lo+b.lo := by
  rw [RI.add,RI.lo_parts]; simp [Nat.add_eq,RI.lo]; ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.add_hi (a b : RI) : (a.add b).hi = a.hi+b.hi := by
  rw [RI.add,RI.hi_parts]; simp [Nat.add_eq,RI.hi]; ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.widen (a : RI) (r : ℤ) : RI := (RI.ofI (a.lo-r) (a.hi+r))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.pow (a : RI) : ℕ → RI
  | 0 => .point 1
  | n+1 => (a.pow n).mul a
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_point (n : ℤ) : (RI.point n).Mem (n:ℝ) := by
  simp [RI.Mem,RI.point]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_add {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x+y) := by
  rcases hx with ⟨hx₀,hx₁⟩; rcases hy with ⟨hy₀,hy₁⟩
  constructor <;> simp only [RI.add_lo,RI.add_hi,Int.cast_add] <;> nlinarith
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_neg {a : RI} {x : ℝ} (hx : a.Mem x) : a.neg.Mem (-x) := by
  rcases hx with ⟨hx₀,hx₁⟩
  constructor <;> simp only [RI.neg_lo,RI.neg_hi,Int.cast_neg] <;> nlinarith
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_sub {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x-y) := by simpa [RI.sub,sub_eq_add_neg] using RI.mem_add hx (RI.mem_neg hy)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma div_floor_bounds (a n : ℤ) (hn : 0 < n) :
    ((a/n:ℤ):ℝ)*(n:ℝ) ≤ a ∧ (a:ℝ) ≤ ((a/n+1:ℤ):ℝ)*(n:ℝ) := by
  constructor
  · exact_mod_cast Int.ediv_mul_le a (ne_of_gt hn)
  · exact_mod_cast (Int.lt_ediv_add_one_mul_self a hn).le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.bounds (a : RI) (x : ℝ) (hx : a.Mem x) :
    (a.lp:ℝ) - a.ln ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ (a.hp:ℝ) - a.hn := by
  simpa [RI.Mem,RI.lo,RI.hi] using hx
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.half {a : RI} {x : ℝ} (hx : a.Mem x) :
    (0 ≤ (scale:ℝ)*x ∧ (a.lp:ℝ) ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ a.hp ∧ a.hn = 0) ∨
    (0 ≤ -((scale:ℝ)*x) ∧ (a.hn:ℝ) ≤ -((scale:ℝ)*x) ∧ -((scale:ℝ)*x) ≤ a.ln ∧ a.lp = 0) := by
  obtain ⟨hl,hu⟩ := a.bounds x hx
  have h1 := Nat.cast_nonneg (α := ℝ) a.ln
  have h2 := Nat.cast_nonneg (α := ℝ) a.hn
  have h3 := Nat.cast_nonneg (α := ℝ) a.lp
  have h4 := Nat.cast_nonneg (α := ℝ) a.hp
  rcases le_total 0 ((scale:ℝ)*x) with h|h
  · left
    refine ⟨h,?_,by linarith,?_⟩
    · rcases a.lz with h'|h' <;> simp only [h', Nat.cast_zero] at * <;> linarith
    rcases a.hz with h'|h'
    · rw [h',Nat.cast_zero] at hu
      exact_mod_cast (show (a.hn:ℝ) = 0 by linarith)
    exact h'
  · right
    refine ⟨by linarith,?_,by linarith,?_⟩
    · rcases a.hz with h'|h' <;> simp only [h', Nat.cast_zero] at * <;> linarith
    rcases a.lz with h'|h'
    · exact h'
    rw [h',Nat.cast_zero] at hl
    exact_mod_cast (show (a.lp:ℝ) = 0 by linarith)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.prodLow {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    ((a.rawMul b).lo:ℝ) ≤ ((scale:ℝ)*x)*((scale:ℝ)*y) := by
  simp only [RI.rawMul, RI.lo_parts, fmax_eq, Nat.add_eq, Nat.mul_eq, Int.cast_sub,
    Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_max, Int.cast_add, Int.cast_max, Int.cast_mul]
  have hm : 0 ≤ max ((a.ln:ℝ)*b.hp) ((a.hp:ℝ)*b.ln) := le_max_of_le_left (by positivity)
  rcases RI.half hx with ⟨px,h,l,z⟩|⟨px,h,l,z⟩ <;>
    rcases RI.half hy with ⟨py,g,k,w⟩|⟨py,g,k,w⟩
  · rw [z,Nat.cast_zero,zero_mul,add_zero]
    exact (sub_le_self _ hm).trans (mul_le_mul h g (by positivity) px)
  · simp only [z,w,Nat.cast_zero,mul_zero,zero_mul,zero_add,zero_sub]
    have q := (mul_le_mul l k py (by positivity)).trans (le_max_left ((a.hp:ℝ)*b.ln) ((a.ln:ℝ)*b.hp))
    rw [mul_neg,max_comm] at q
    linarith
  · simp only [z,w,Nat.cast_zero,zero_mul,mul_zero,zero_add,zero_sub]
    have q := (mul_le_mul l k py (by positivity)).trans (le_max_left ((a.ln:ℝ)*b.hp) ((a.hp:ℝ)*b.ln))
    rw [neg_mul] at q
    linarith
  · rw [z,Nat.cast_zero,zero_mul,zero_add]
    exact (sub_le_self _ hm).trans (by simpa only [neg_mul_neg] using mul_le_mul h g (by positivity) px)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.prodHigh {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    ((scale:ℝ)*x)*((scale:ℝ)*y) ≤ ((a.rawMul b).hi:ℝ) := by
  have hh := RI.prodLow hx (RI.mem_neg hy)
  rw [show (a.rawMul b.neg).lo = -(a.rawMul b).hi by
    rw [RI.rawMul, RI.lo_parts, RI.rawMul, RI.hi_parts]; simp [RI.neg], Int.cast_neg,
    mul_neg, mul_neg, neg_le_neg_iff] at hh
  exact hh
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_mul {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x*y) := by
  have h1 := RI.prodLow hx hy
  have h2 := RI.prodHigh hx hy
  have hl := (div_floor_bounds (a.rawMul b).lo scale scale_int_pos).1
  have hu := (div_floor_bounds (a.rawMul b).hi scale scale_int_pos).2
  change ((a.rawMul b).divNat (2^160)).Mem (x*y)
  rw [RI.Mem,RI.div_lo _ (by positivity),RI.div_hi _ (by positivity)]
  change (((a.rawMul b).lo/scale:ℤ):ℝ) ≤ (scale:ℝ)*(x*y) ∧
    (scale:ℝ)*(x*y) ≤ (((a.rawMul b).hi/scale+1:ℤ):ℝ)
  constructor <;> apply (mul_le_mul_iff_right₀ scale_pos).mp <;> nlinarith
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_divNat {a : RI} {x : ℝ} (hx : a.Mem x) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).Mem (x/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnl : (0:ℤ) < n := by exact_mod_cast hn
  have hl := (div_floor_bounds a.lo n hnl).1
  have hu := (div_floor_bounds a.hi n hnl).2
  constructor
  · simpa only [RI.div_lo _ hn,mul_div_assoc,Int.cast_natCast] using
      (le_div_iff₀ hn').mpr (hl.trans hx.1)
  · rw [RI.div_hi _ hn]
    change (scale:ℝ)*(x/(n:ℝ)) ≤ ((a.hi/(n:ℤ)+1:ℤ):ℝ)
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hn').mpr (hx.2.trans hu)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_pow {a : RI} {x : ℝ} (hx : a.Mem x) (n : ℕ) : (a.pow n).Mem (x^n) := by
  induction n with
  | zero => simpa [RI.pow] using RI.mem_point 1
  | succ n ih => simpa [RI.pow,pow_succ] using RI.mem_mul ih hx
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_widen {a : RI} {x y : ℝ} {r : ℤ} (hx : a.Mem x)
    (hxy : |y-x| ≤ (r:ℝ)/(scale:ℝ)) : (a.widen r).Mem y := by
  have hh := abs_le.mp hxy
  have hl := (div_le_iff₀ scale_pos).mp (show -(r:ℝ)/(scale:ℝ) ≤ y-x by simpa only [neg_div] using hh.1)
  have hu := (le_div_iff₀ scale_pos).mp hh.2
  rcases hx with ⟨hx₀,hx₁⟩
  constructor <;> simp only [RI.lo_ofI, RI.hi_ofI, RI.widen,Int.cast_sub,Int.cast_add] <;> nlinarith
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.invPos (a : RI) : RI := (RI.ofI (scale^2/a.hi) (scale^2/a.lo+1))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_invPos {a : RI} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo) :
    a.invPos.Mem x⁻¹ := by
  have halo : (0:ℝ) < a.lo := by exact_mod_cast ha
  have hsx : 0 < (scale:ℝ)*x := halo.trans_le hx.1
  have hahi : (0:ℝ) < a.hi := hsx.trans_le hx.2
  have hahi' : (0:ℤ) < a.hi := by exact_mod_cast hahi
  have hl := (div_floor_bounds (scale^2) a.hi hahi').1
  have hu := (div_floor_bounds (scale^2) a.lo ha).2
  push_cast at hl hu
  have hlow : (((scale^2/a.hi:ℤ):ℝ)) ≤ (scale:ℝ)^2/((scale:ℝ)*x) := by
    exact ((le_div_iff₀ hahi).mpr hl).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hsx hx.2)
  have hupp : (scale:ℝ)^2/((scale:ℝ)*x) ≤ (((scale^2/a.lo+1:ℤ):ℝ)) := by
    exact (div_le_div_of_nonneg_left (sq_nonneg _) halo hx.1).trans
      ((div_le_iff₀ halo).mpr (by simpa only [Int.cast_add,Int.cast_one] using hu))
  have heq : (scale:ℝ)^2/((scale:ℝ)*x) = (scale:ℝ)*x⁻¹ := by
    field_simp [ne_of_gt scale_pos]
  simpa only [heq,RI.Mem,RI.lo_ofI, RI.hi_ofI, RI.invPos] using And.intro hlow hupp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
structure CI where
  re : RI
  im : RI
  deriving DecidableEq
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.Mem (a : CI) (z : ℂ) : Prop := a.re.Mem z.re ∧ a.im.Mem z.im
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.ofReal (a : RI) : CI := ⟨a,RI.point 0⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.point (n : ℤ) : CI := .ofReal (.point n)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.imag : CI := ⟨RI.point 0,RI.point 1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.add (a b : CI) : CI := ⟨a.re.add b.re,a.im.add b.im⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.neg (a : CI) : CI := ⟨a.re.neg,a.im.neg⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.sub (a b : CI) : CI := a.add b.neg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.mul (a b : CI) : CI :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.conj (a : CI) : CI := ⟨a.re,a.im.neg⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.divNat (a : CI) (n : ℕ) : CI := ⟨a.re.divNat n,a.im.divNat n⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.widen (a : CI) (r : ℤ) : CI := ⟨a.re.widen r,a.im.widen r⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.normSq (a : CI) : RI := (a.re.mul a.re).add (a.im.mul a.im)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.inv (a : CI) : CI := a.conj.mul (.ofReal a.normSq.invPos)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.pow (a : CI) : ℕ → CI
  | 0 => .point 1
  | n+1 => (a.pow n).mul a
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_ofReal {a : RI} {x : ℝ} (h : a.Mem x) : (CI.ofReal a).Mem (x:ℂ) := by
  exact ⟨h,by simpa [CI.ofReal] using RI.mem_point 0⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_point (n : ℤ) : (CI.point n).Mem (n:ℂ) := by
  exact CI.mem_ofReal (RI.mem_point n)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_imag : CI.imag.Mem Complex.I := by
  exact ⟨by simpa [CI.imag] using RI.mem_point 0,by simpa [CI.imag] using RI.mem_point 1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_add {a b : CI} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x+y) := by exact ⟨RI.mem_add hx.1 hy.1,RI.mem_add hx.2 hy.2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_neg {a : CI} {x : ℂ} (hx : a.Mem x) : a.neg.Mem (-x) := by
  exact ⟨RI.mem_neg hx.1,RI.mem_neg hx.2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_sub {a b : CI} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x-y) := by simpa [sub_eq_add_neg,CI.sub] using CI.mem_add hx (CI.mem_neg hy)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_mul {a b : CI} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x*y) := by
  rw [CI.Mem, Complex.mul_re, Complex.mul_im]
  exact ⟨RI.mem_sub (RI.mem_mul hx.1 hy.1) (RI.mem_mul hx.2 hy.2),
    RI.mem_add (RI.mem_mul hx.1 hy.2) (RI.mem_mul hx.2 hy.1)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_divNat {a : CI} {x : ℂ} (hx : a.Mem x) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).Mem (x/n) := by
  simpa only [CI.Mem,CI.divNat,Complex.div_natCast_re,Complex.div_natCast_im] using
    And.intro (RI.mem_divNat hx.1 hn) (RI.mem_divNat hx.2 hn)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_conj {a : CI} {x : ℂ} (hx : a.Mem x) : a.conj.Mem (starRingEnd ℂ x) := by
  exact ⟨hx.1,RI.mem_neg hx.2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_normSq {a : CI} {x : ℂ} (hx : a.Mem x) : a.normSq.Mem (Complex.normSq x) := by
  exact RI.mem_add (RI.mem_mul hx.1 hx.1) (RI.mem_mul hx.2 hx.2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_inv {a : CI} {x : ℂ} (hx : a.Mem x) (ha : 0 < a.normSq.lo) :
    a.inv.Mem x⁻¹ := by
  have hh := CI.mem_mul (CI.mem_conj hx) (CI.mem_ofReal (RI.mem_invPos (CI.mem_normSq hx) ha))
  simpa only [CI.inv,Complex.inv_def] using hh
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_pow {a : CI} {x : ℂ} (hx : a.Mem x) (n : ℕ) : (a.pow n).Mem (x^n) := by
  induction n with
  | zero => simpa [CI.pow] using CI.mem_point 1
  | succ n ih => simpa [CI.pow,pow_succ] using CI.mem_mul ih hx
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_widen {a : CI} {x y : ℂ} {r : ℤ} (hx : a.Mem x)
    (hxy : ‖y-x‖ ≤ (r:ℝ)/(scale:ℝ)) : (a.widen r).Mem y := by
  constructor
  · apply RI.mem_widen hx.1
    exact (Complex.abs_re_le_norm (y-x)).trans hxy
  · apply RI.mem_widen hx.2
    exact (Complex.abs_im_le_norm (y-x)).trans hxy
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.taylor (a : CI) : ℕ → CI × CI
  | 0 => (CI.point 1, CI.point 1)
  | n+1 =>
    let previous := a.taylor n
    let term := (previous.1.mul a).divNat (n+1)
    (term, previous.2.add term)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_taylor {a : CI} {x : ℂ} (hx : a.Mem x) (n : ℕ) :
    (a.taylor n).1.Mem (x^n/(n.factorial : ℂ)) ∧
    (a.taylor n).2.Mem (∑ j ∈ Finset.range (n+1), x^j/(j.factorial : ℂ)) := by
  induction n with
  | zero => simpa [CI.taylor] using And.intro (CI.mem_point 1) (CI.mem_point 1)
  | succ n ih =>
    have hf : x^(n+1)/((n+1).factorial : ℂ) = (x^n/(n.factorial : ℂ))*x/((n+1:ℕ):ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    constructor
    · rw [hf]
      exact CI.mem_divNat (CI.mem_mul ih.1 hx) (Nat.succ_pos n)
    · rw [Finset.sum_range_succ, hf]
      exact CI.mem_add ih.2 (CI.mem_divNat (CI.mem_mul ih.1 hx) (Nat.succ_pos n))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.square (a : CI) : ℕ → CI
  | 0 => a
  | n+1 => (a.square n).mul (a.square n)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_square {a : CI} {x : ℂ} (hx : a.Mem x) (n : ℕ) :
    (a.square n).Mem (x^(2^n)) := by
  induction n with
  | zero => simpa [CI.square] using hx
  | succ n ih =>
    rw [CI.square, show 2^(n+1) = 2^n*2 by rw [pow_succ], pow_mul, pow_two]
    exact CI.mem_mul ih ih
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_of_subset {a b : RI} {x : ℝ} (hx : a.Mem x)
    (hl : b.lo ≤ a.lo) (hu : a.hi ≤ b.hi) : b.Mem x := by
  have hl' : (b.lo:ℝ) ≤ a.lo := by exact_mod_cast hl
  have hu' : (a.hi:ℝ) ≤ b.hi := by exact_mod_cast hu
  exact ⟨hl'.trans hx.1, hx.2.trans hu'⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_of_subset {a b : CI} {x : ℂ} (hx : a.Mem x)
    (hrl : b.re.lo ≤ a.re.lo) (hru : a.re.hi ≤ b.re.hi)
    (hil : b.im.lo ≤ a.im.lo) (hiu : a.im.hi ≤ b.im.hi) : b.Mem x := by
  exact ⟨RI.mem_of_subset hx.1 hrl hru, RI.mem_of_subset hx.2 hil hiu⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.abs (a : RI) : RI := (RI.ofI (max 0 (max a.lo (-a.hi))) ( max a.hi (-a.lo)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.imax (a b : RI) : RI := (RI.ofI (max a.lo b.lo) ( max a.hi b.hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.imin (a b : RI) : RI := (RI.ofI (min a.lo b.lo) ( min a.hi b.hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.inv (a : RI) : RI := if a.hi < 0 then a.neg.invPos.neg else a.invPos
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_abs {a : RI} {x : ℝ} (hx : a.Mem x) : a.abs.Mem |x| := by
  rcases hx with ⟨hl,hu⟩
  simp only [RI.Mem, RI.abs, RI.lo_ofI, RI.hi_ofI]
  change (↑(max 0 (max a.lo (-a.hi))) : ℝ) ≤ (scale:ℝ)*|x| ∧
    (scale:ℝ)*|x| ≤ ↑(max a.hi (-a.lo))
  push_cast
  rw [← abs_of_pos scale_pos, ← abs_mul]
  constructor
  · exact max_le (abs_nonneg _) (max_le (hl.trans (le_abs_self _)) (by simpa using (neg_le_neg hu).trans (neg_le_abs _)))
  · exact (abs_le.mpr ⟨by linarith [le_max_right (a.hi:ℝ) (-(a.lo:ℝ))], hu.trans (le_max_left _ _)⟩)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_max {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.imax b).Mem (max x y) := by
  constructor
  · simp only [RI.lo_ofI, RI.hi_ofI, RI.imax, Int.cast_max, mul_max_of_nonneg _ _ scale_pos.le]
    exact max_le_max hx.1 hy.1
  · simp only [RI.lo_ofI, RI.hi_ofI, RI.imax, Int.cast_max, mul_max_of_nonneg _ _ scale_pos.le]
    exact max_le_max hx.2 hy.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_min {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.imin b).Mem (min x y) := by
  constructor
  · simp only [RI.lo_ofI, RI.hi_ofI, RI.imin, Int.cast_min, mul_min_of_nonneg _ _ scale_pos.le]
    exact min_le_min hx.1 hy.1
  · simp only [RI.lo_ofI, RI.hi_ofI, RI.imin, Int.cast_min, mul_min_of_nonneg _ _ scale_pos.le]
    exact min_le_min hx.2 hy.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_inv {a : RI} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo ∨ a.hi < 0) :
    a.inv.Mem x⁻¹ := by
  unfold RI.inv
  split_ifs with hh
  · have hp : 0 < a.neg.lo := by simpa [RI.neg_lo] using neg_pos.mpr hh
    simpa using RI.mem_neg (RI.mem_invPos (RI.mem_neg hx) hp)
  · exact RI.mem_invPos hx (ha.resolve_right hh)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_sqrt {a r : RI} {x : ℝ} (hx : a.Mem x) (h₀ : 0 ≤ x)
    (hr₀ : 0 ≤ r.lo) (hr₁ : r.lo * r.lo ≤ scale * max 0 a.lo)
    (hr₂ : scale * a.hi ≤ r.hi * r.hi) (hr₃ : 0 ≤ r.hi) :
    r.Mem (Real.sqrt x) := by
  have hs := Real.sq_sqrt h₀
  have hp := Real.sqrt_nonneg x
  have hrl : (0:ℝ) ≤ r.lo := by exact_mod_cast hr₀
  have hrh : (0:ℝ) ≤ r.hi := by exact_mod_cast hr₃
  have hrls : (r.lo:ℝ) * r.lo ≤ (scale:ℝ) * max (0:ℝ) (a.lo:ℝ) := by exact_mod_cast hr₁
  have hrhs : (scale:ℝ) * a.hi ≤ (r.hi:ℝ) * r.hi := by exact_mod_cast hr₂
  have hsl := mul_le_mul_of_nonneg_left (max_le (mul_nonneg scale_pos.le h₀) hx.1) scale_pos.le
  have hsh := mul_le_mul_of_nonneg_left hx.2 scale_pos.le
  have he : ((scale:ℝ) * Real.sqrt x)^2 = (scale:ℝ) * ((scale:ℝ)*x) := by
    rw [mul_pow, hs]
    ring
  constructor <;> nlinarith [mul_nonneg scale_pos.le hp]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_norm {a : CI} {r : RI} {x : ℂ} (hx : a.Mem x)
    (hr₀ : 0 ≤ r.lo) (hr₁ : r.lo * r.lo ≤ scale * max 0 a.normSq.lo)
    (hr₂ : scale * a.normSq.hi ≤ r.hi * r.hi) (hr₃ : 0 ≤ r.hi) :
    r.Mem ‖x‖ := by
  have hh := RI.mem_sqrt (CI.mem_normSq hx) (Complex.normSq_nonneg x) hr₀ hr₁ hr₂ hr₃
  simpa [Complex.normSq_eq_norm_sq] using hh
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.sum {ι : Type*} [Fintype ι] (v : ι → RI) : RI :=
  RI.ofI (∑ i, (v i).lo) (∑ i, (v i).hi)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_sum {ι : Type*} [Fintype ι] {v : ι → RI} {x : ι → ℝ}
    (hv : ∀ i, (v i).Mem (x i)) : (RI.sum v).Mem (∑ i, x i) := by
  constructor
  · simp only [RI.lo_ofI, RI.hi_ofI, RI.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hv i).1
  · simp only [RI.lo_ofI, RI.hi_ofI, RI.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hv i).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.sum {ι : Type*} [Fintype ι] (v : ι → CI) : CI :=
  ⟨RI.sum (fun i => (v i).re), RI.sum (fun i => (v i).im)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_sum {ι : Type*} [Fintype ι] {v : ι → CI} {x : ι → ℂ}
    (hv : ∀ i, (v i).Mem (x i)) : (CI.sum v).Mem (∑ i, x i) := by
  constructor
  · simp only [Complex.re_sum]
    exact RI.mem_sum fun i => (hv i).1
  · simp only [Complex.im_sum]
    exact RI.mem_sum fun i => (hv i).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.singleton (z : ℤ) : RI := (RI.ofI (z) (z))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_singleton (z : ℤ) : (RI.singleton z).Mem ((z:ℝ)/(scale:ℝ)) := by
  have hs : (scale:ℝ) ≠ 0 := scale_pos.ne'
  have hh : (scale:ℝ)*((z:ℝ)/(scale:ℝ)) = (z:ℝ) := by field_simp
  constructor <;> simp only [RI.Mem,RI.lo_ofI, RI.hi_ofI, RI.singleton] <;> rw [hh]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.le_upper {a : RI} {x : ℝ} (hx : a.Mem x) : x ≤ (a.hi:ℝ)/(scale:ℝ) := by
  apply (le_div_iff₀ scale_pos).mpr
  simpa only [mul_comm] using hx.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.lower_le {a : RI} {x : ℝ} (hx : a.Mem x) : (a.lo:ℝ)/(scale:ℝ) ≤ x := by
  apply (div_le_iff₀ scale_pos).mpr
  simpa only [mul_comm] using hx.1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.rat (m : ℤ) (n : ℕ) := (RI.point m).divNat n
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_rat (m : ℤ) (n : ℕ) (hn : 0 < n) : (RI.rat m n).Mem ((m:ℝ) / n) :=
  RI.mem_divNat (RI.mem_point m) hn
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.pos_of_lo_pos {a : RI} {x : ℝ} (hx : a.Mem x) (h : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast h) scale_pos) (RI.lower_le hx)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.lt_of_hi_lt_lo {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y)
    (h : a.hi < b.lo) : x < y :=
  (RI.le_upper hx).trans_lt ((div_lt_div_of_pos_right (by exact_mod_cast h) scale_pos).trans_le
    (RI.lower_le hy))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.abs_bound {a : RI} {x : ℝ} (hx : a.Mem x) : |x| ≤ (a.abs.hi:ℝ) / scale :=
  RI.le_upper (RI.mem_abs hx)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_re {a : CI} {z : ℂ} (hz : a.Mem z) : a.re.Mem z.re := hz.1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.mem_im {a : CI} {z : ℂ} (hz : a.Mem z) : a.im.Mem z.im := hz.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CI.bound (a : CI) := a.re.abs.hi + a.im.abs.hi
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.abs_bound {a : CI} {z : ℂ} (hz : a.Mem z) : ‖z‖ ≤ (a.bound:ℝ) / scale := by
  simp only [bound, Int.cast_add, add_div]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (RI.abs_bound hz.1) (RI.abs_bound hz.2))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma CI.norm_le {a : CI} {z : ℂ} {k : ℤ} (hz : a.Mem z) (hk : a.bound ≤ k) :
    ‖z‖ ≤ (k:ℝ) / scale :=
  (CI.abs_bound hz).trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) scale_pos.le)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def sqrtBox (lo hi : ℤ) : RI := (RI.ofI (lo) ( hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_sqrtBox {a : RI} {x : ℝ} {lo hi : ℤ} (hx : a.Mem x) (h₀ : 0 ≤ x)
    (h : 0 ≤ lo ∧ lo^2 ≤ scale * max 0 a.lo ∧ scale * a.hi ≤ hi^2 ∧ 0 ≤ hi) :
    (sqrtBox lo hi).Mem (Real.sqrt x) := by
  rw [sq, sq] at h
  apply RI.mem_sqrt hx h₀ <;> simp only [sqrtBox,RI.lo_ofI,RI.hi_ofI] <;> tauto
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_sqrtBox_int {x lo hi : ℤ} (hx : 0 ≤ x)
    (h : 0 ≤ lo ∧ lo^2 ≤ x * scale^2 ∧ x * scale^2 ≤ hi^2 ∧ 0 ≤ hi) :
    (sqrtBox lo hi).Mem (Real.sqrt (x:ℝ)) := by
  apply mem_sqrtBox (RI.mem_point x) (by exact_mod_cast hx)
  simpa only [RI.lo_ofI, RI.hi_ofI, RI.point, max_eq_right (mul_nonneg hx scale_int_pos.le),
    sq, mul_assoc, mul_left_comm, mul_comm] using h
section Matrices
open Matrix
variable {n : Type*} [Fintype n]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def colNorm (A : Matrix n n ℝ) (j : n) : ℝ := ∑ i, |A i j|
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def l1Op [DecidableEq n] (A : Matrix n n ℝ) :
    PiLp 1 (fun _ : n => ℝ) →L[ℝ] PiLp 1 (fun _ : n => ℝ) :=
  (Matrix.toLpLin 1 1 A).toContinuousLinearMap
variable [Nonempty n]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def matNorm (A : Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (colNorm A)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matNorm_le {A : Matrix n n ℝ} {b : ℝ} (h : ∀ j, colNorm A j ≤ b) :
    matNorm A ≤ b := Finset.sup'_le _ _ (fun j _ => h j)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma colNorm_le_matNorm (A : Matrix n n ℝ) (j : n) :
    colNorm A j ≤ matNorm A := Finset.le_sup' _ (Finset.mem_univ j)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matNorm_nonneg (A : Matrix n n ℝ) : 0 ≤ matNorm A := by
  obtain ⟨j⟩ := ‹Nonempty n›
  exact (Finset.sum_nonneg fun i _ => abs_nonneg _).trans (colNorm_le_matNorm A j)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matNorm_eq_opNorm [DecidableEq n] (A : Matrix n n ℝ) : matNorm A = ‖l1Op A‖ := by
  classical
  apply le_antisymm
  · apply matNorm_le
    intro j
    have h := (l1Op A).le_opNorm (PiLp.single 1 j 1)
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h
    change ‖WithLp.toLp 1 (A *ᵥ Pi.single j 1)‖ ≤ _ at h
    rw [Matrix.mulVec_single_one, PiLp.norm_eq_of_L1] at h
    simpa only [colNorm, WithLp.ofLp_toLp, Matrix.col_apply, Real.norm_eq_abs] using h
  · apply ContinuousLinearMap.opNorm_le_bound _ (matNorm_nonneg A)
    intro x
    change ‖WithLp.toLp 1 (A *ᵥ WithLp.ofLp x)‖ ≤ _
    simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc
      _ ≤ ∑ i, ∑ j, |A i j * x j| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro j _
        simp_rw [abs_mul, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (colNorm_le_matNorm A j) (abs_nonneg _)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matNorm_add (A B : Matrix n n ℝ) : matNorm (A+B) ≤ matNorm A + matNorm B := by
  apply matNorm_le
  intro j
  refine le_trans ?_ (add_le_add (colNorm_le_matNorm A j) (colNorm_le_matNorm B j))
  unfold colNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matNorm_mul [DecidableEq n] (A B : Matrix n n ℝ) : matNorm (A*B) ≤ matNorm A * matNorm B := by
  classical
  have hm : l1Op (A*B) = (l1Op A).comp (l1Op B) := by
    ext x i
    change (toLpLin 1 1 (A * B) x) i = _
    rw [Matrix.toLpLin_mul_same]
    rfl
  simp only [matNorm_eq_opNorm, hm]
  exact ContinuousLinearMap.opNorm_comp_le _ _
end Matrices
section MatrixBoxes
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def matrixMul (a : m → n → RI) (b : n → p → RI) (i : m) (j : p) : RI :=
  RI.sum (fun k => (a i k).mul (b k j))
omit [Fintype m] [Fintype p] in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matrixMul_mem {a : m → n → RI} {b : n → p → RI}
    {A : Matrix m n ℝ} {B : Matrix n p ℝ} (ha : ∀ i j, (a i j).Mem (A i j))
    (hb : ∀ i j, (b i j).Mem (B i j)) (i : m) (j : p) :
    (matrixMul a b i j).Mem ((A*B) i j) :=
  RI.mem_sum (fun k => RI.mem_mul (ha i k) (hb k j))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def matrixOne [DecidableEq n] (i j : n) : RI := RI.point (if i=j then 1 else 0)
omit [Fintype n] in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matrixOne_mem [DecidableEq n] (i j : n) : (matrixOne i j).Mem ((1:Matrix n n ℝ) i j) := by
  simpa only [matrixOne,Matrix.one_apply,Int.cast_ite,Int.cast_zero,Int.cast_one] using
    RI.mem_point (if i=j then 1 else 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def matrixColBound (a : m → n → RI) (j : n) : ℤ := ∑ i, ((a i j).abs).hi
omit [Fintype m] in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matrixNorm_bound [Nonempty n] {a : n → n → RI} {A : Matrix n n ℝ} {b : ℤ}
    (ha : ∀ i j, (a i j).Mem (A i j)) (hb : ∀ j, matrixColBound a j ≤ b) :
    matNorm A ≤ (b:ℝ)/(scale:ℝ) := by
  apply matNorm_le
  intro j
  have hh := (RI.mem_sum (fun i => RI.mem_abs (ha i j))).2
  apply (le_div_iff₀ scale_pos).mpr
  change colNorm A j * (scale:ℝ) ≤ (b:ℝ)
  rw [mul_comm]
  apply hh.trans
  simp only [RI.sum, RI.hi_ofI]
  exact_mod_cast hb j
omit [Fintype m] in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma matrixEntry_le_norm [Nonempty n] (A : Matrix n n ℝ) (i : n) (j : n) :
    |A i j| ≤ matNorm A := by
  have hh : |A i j| ≤ colNorm A j :=
    Finset.single_le_sum (fun k _ => abs_nonneg (A k j)) (Finset.mem_univ i)
  exact hh.trans (colNorm_le_matNorm A j)
end MatrixBoxes
section InverseEnclosure
open Matrix
variable {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma isUnit_of_right_residual (A B : Matrix n n ℝ)
    (h : matNorm (1 - A * B) < 1) : IsUnit A := by
  have hunit : IsUnit (A * B) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w hvw
    by_contra hne
    let x : PiLp 1 (fun _ : n => ℝ) := WithLp.toLp 1 (v - w)
    have hx : x ≠ 0 := fun he => hne (sub_eq_zero.mp (congrArg WithLp.ofLp he))
    have he : l1Op (1 - A * B) x = x := by
      change WithLp.toLp 1 ((1 - A * B) *ᵥ (v - w)) = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hvw, sub_self, sub_zero]
    have ht := (l1Op (1 - A * B)).le_opNorm x
    rw [he, ← matNorm_eq_opNorm] at ht
    exact (not_le.mpr (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) h)) ht
  have hdet := (Matrix.isUnit_iff_isUnit_det (A * B)).mp hunit
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left hdet)
omit [Nonempty n] in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma inverse_right_residual_identity (A B : Matrix n n ℝ) (hA : IsUnit A) :
    A⁻¹ - B = A⁻¹ * (1 - A * B) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma inverse_bound_of_right_residual (A B : Matrix n n ℝ) (k e : ℝ)
    (hB : matNorm B ≤ k) (hE : matNorm (1 - A * B) ≤ e) (he : e < 1) :
    matNorm A⁻¹ ≤ k / (1 - e) := by
  have hA := isUnit_of_right_residual A B (hE.trans_lt he)
  have hsplit : A⁻¹ = B + A⁻¹ * (1 - A * B) := by
    rw [← inverse_right_residual_identity A B hA]
    abel
  have hbound : matNorm A⁻¹ ≤ k + matNorm A⁻¹ * e := by
    calc
      matNorm A⁻¹ ≤ matNorm B + matNorm (A⁻¹ * (1 - A * B)) := by
        conv_lhs => rw [hsplit]
        exact matNorm_add _ _
      _ ≤ k + matNorm A⁻¹ * e :=
        add_le_add hB ((matNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left hE (matNorm_nonneg _)))
  apply (le_div_iff₀ (sub_pos.mpr he)).mpr
  nlinarith
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma inverse_second_order_right_residual_bound (A B : Matrix n n ℝ) (k e : ℝ)
    (hB : matNorm B ≤ k) (hE : matNorm (1 - A * B) ≤ e)
    (he0 : 0 ≤ e) (he : e < 1) :
    matNorm (A⁻¹ - (B + B * (1 - A * B))) ≤ k * e ^ 2 / (1 - e) := by
  have hA := isUnit_of_right_residual A B (hE.trans_lt he)
  have hrem : A⁻¹ - (B + B * (1 - A * B)) =
      A⁻¹ * ((1 - A * B) * (1 - A * B)) := by
    rw [← Matrix.mul_assoc, ← inverse_right_residual_identity A B hA,
      Matrix.sub_mul, ← inverse_right_residual_identity A B hA]
    abel
  have hE2 : matNorm ((1 - A * B) * (1 - A * B)) ≤ e ^ 2 := by
    exact (matNorm_mul _ _).trans ((mul_le_mul hE hE
      (matNorm_nonneg _) he0).trans_eq (by ring))
  rw [hrem]
  calc
    matNorm (A⁻¹ * ((1 - A * B) * (1 - A * B))) ≤
        matNorm A⁻¹ * matNorm ((1 - A * B) * (1 - A * B)) := matNorm_mul _ _
    _ ≤ (k / (1 - e)) * e ^ 2 := mul_le_mul
      (inverse_bound_of_right_residual A B k e hB hE he) hE2 (matNorm_nonneg _)
      (div_nonneg ((matNorm_nonneg B).trans hB) (sub_pos.mpr he).le)
    _ = k * e ^ 2 / (1 - e) := by ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma inverse_entry_second_order_right_residual_bound (A B : Matrix n n ℝ) (k e : ℝ)
    (hB : matNorm B ≤ k) (hE : matNorm (1 - A * B) ≤ e)
    (he0 : 0 ≤ e) (he : e < 1) (i j : n) :
    |A⁻¹ i j - (B + B * (1 - A * B)) i j| ≤ k * e ^ 2 / (1 - e) := by
  exact (matrixEntry_le_norm (A⁻¹ - (B + B * (1 - A * B))) i j).trans
    (inverse_second_order_right_residual_bound A B k e hB hE he0 he)
end InverseEnclosure
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.rangeSum (f : ℕ → RI) : ℕ → RI
  | 0 => .point 0
  | k+1 => (rangeSum f k).add (f k)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_rangeSum {f : ℕ → RI} {g : ℕ → ℝ} (h : ∀ i, (f i).Mem (g i)) (k : ℕ) :
    (RI.rangeSum f k).Mem (∑ i ∈ Finset.range k, g i) := by
  induction k with
  | zero => simpa [RI.rangeSum] using RI.mem_point 0
  | succ k ih => rw [Finset.sum_range_succ]; exact RI.mem_add ih (h k)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def atanSum (d k : ℕ) : RI :=
  RI.rangeSum (fun j => RI.rat ((-1)^j) (d^(2*j+1) * (2*j+1))) k
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def atanBox (d k : ℕ) : RI := (RI.ofI ((atanSum d (2*k)).lo) ( (atanSum d (2*k+1)).hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_atanBox {d : ℕ} (hd : 1 < d) (k : ℕ) :
    (atanBox d k).Mem (Real.arctan (d:ℝ)⁻¹) := by
  let x := (d:ℝ)⁻¹
  have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := inv_lt_one_of_one_lt₀ hd'
  let f := fun j : ℕ => x^(2*j+1) / ((2*j+1:ℕ):ℝ)
  have hf : Antitone f := by
    intro a b hab
    dsimp only [f]
    apply div_le_div₀
    · positivity
    · exact pow_le_pow_of_le_one hx.le hx'.le (by omega)
    · positivity
    · gcongr
  have hs : HasSum (fun j => (-1)^j * f j) (Real.arctan x) := by
    simp only [f, ← mul_div_assoc]
    exact Real.hasSum_arctan (by rwa [Real.norm_eq_abs, abs_of_pos hx])
  have hbox (m : ℕ) : (atanSum d m).Mem (∑ i ∈ Finset.range m, (-1)^i * f i) := by
    apply RI.mem_rangeSum
    intro j
    convert RI.mem_rat ((-1)^j) (d^(2*j+1) * (2*j+1)) (by positivity) using 1
    dsimp only [f, x]
    push_cast
    rw [inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
    ring
  have h₁ := hf.alternating_series_le_tendsto hs.tendsto_sum_nat k
  have h₂ := hf.tendsto_le_alternating_series hs.tendsto_sum_nat k
  simp only [atanBox, RI.Mem, RI.lo_ofI, RI.hi_ofI]
  exact ⟨(hbox _).1.trans (mul_le_mul_of_nonneg_left h₁ scale_pos.le),
    (mul_le_mul_of_nonneg_left h₂ scale_pos.le).trans (hbox _).2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def machinBox : RI :=
  ((RI.point 16).mul (atanBox 5 18)).sub ((RI.point 4).mul (atanBox 239 6))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def piBox : RI :=
  (RI.ofI (4591442807048218921384805199743311128454155023700) (4591442807048218921384805199743311128454155025100))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_piBox : piBox.Mem Real.pi := by
  have h : machinBox.Mem Real.pi := by
    have h' := RI.mem_sub
      (RI.mem_mul (RI.mem_point 16) (mem_atanBox (d := 5) (by decide) 18))
      (RI.mem_mul (RI.mem_point 4) (mem_atanBox (d := 239) (by decide) 6))
    simp only [Int.cast_ofNat, Nat.cast_ofNat] at h'
    rw [show Real.pi = 16 * Real.arctan 5⁻¹ - 4 * Real.arctan 239⁻¹ by
      linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]]
    exact h'
  exact RI.mem_of_subset h (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma exp_tail {x r : ℝ} {m : ℕ} (hx : |x| ≤ r) (hr : r / (m.succ : ℝ) ≤ 1/2) :
    |Real.exp x - ∑ j ∈ Finset.range m, x^j / j.factorial| ≤
      r^m / m.factorial * 2 := by
  have hn : ‖(x:ℂ)‖ ≤ r := by simpa using hx
  have ht := Complex.exp_bound' (n := m) (x := x)
    ((div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)).trans hr)
  have h : ‖(↑(Real.exp x - ∑ j ∈ Finset.range m, x^j / j.factorial) : ℂ)‖ ≤
      r^m / m.factorial * 2 := by
    push_cast
    exact ht.trans (by gcongr)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.taylor (a : RI) : ℕ → RI × RI
  | 0 => (RI.point 1, RI.point 1)
  | n+1 =>
    let previous := a.taylor n
    let term := (previous.1.mul a).divNat (n+1)
    (term, previous.2.add term)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_taylor {a : RI} {x : ℝ} (hx : a.Mem x) (n : ℕ) :
    (a.taylor n).1.Mem (x^n/(n.factorial : ℝ)) ∧
    (a.taylor n).2.Mem (∑ j ∈ Finset.range (n+1), x^j/(j.factorial : ℝ)) := by
  induction n with
  | zero => simpa [RI.taylor] using And.intro (RI.mem_point 1) (RI.mem_point 1)
  | succ n ih =>
    have hf : x^(n+1)/((n+1).factorial : ℝ) = (x^n/(n.factorial : ℝ))*x/((n+1:ℕ):ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    rw [Finset.sum_range_succ, hf]
    have h := RI.mem_divNat (RI.mem_mul ih.1 hx) (Nat.succ_pos n)
    exact ⟨h, RI.mem_add ih.2 h⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def RI.square (a : RI) : ℕ → RI
  | 0 => a
  | n+1 => (a.square n).mul (a.square n)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma RI.mem_square {a : RI} {x : ℝ} (hx : a.Mem x) (n : ℕ) :
    (a.square n).Mem (x^(2^n)) := by
  induction n with
  | zero => simpa [RI.square] using hx
  | succ n ih =>
    rw [RI.square, pow_succ, pow_mul, pow_two]
    exact RI.mem_mul ih ih
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def expBox (a : RI) (k : ℕ := 10) : RI :=
  (((a.divNat (2^k)).taylor 26).2.widen 1).square k
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_expBox {a : RI} {x : ℝ} (hx : a.Mem x) (k : ℕ)
    (hk : |x| ≤ (2:ℝ)^k / 8) : (expBox a k).Mem (Real.exp x) := by
  have hb : |x / ((2^k:ℕ):ℝ)| ≤ 1/8 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((2^k:ℕ):ℝ)), div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have ht := (RI.mem_taylor (RI.mem_divNat hx (by positivity : 0 < 2^k)) 26).2
  have he := RI.mem_widen (r := 1) ht
    ((exp_tail (m := 27) hb (by norm_num)).trans (by norm_num [scale]))
  have h := RI.mem_square he k
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def reduced (a : RI) (q : ℤ) := a.sub ((RI.point (2*q)).mul piBox)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def cisBox (a : RI) (q : ℤ := 0) : CI :=
  let z := CI.mk (RI.point 0) (reduced a q)
  (((z.divNat 32).taylor 26).2.widen 1).square 5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def cosBox (a : RI) (q : ℤ := 0) : RI := (cisBox a q).re
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def sinBox (a : RI) (q : ℤ := 0) : RI := (cisBox a q).im
end LJKernelIV
end
section
open MeasureTheory Set Filter
open scoped Topology
namespace LJKernelIV
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_cisBox {a : RI} {x : ℝ} (hx : a.Mem x) (q : ℤ)
    (hq : |x - 2 * q * Real.pi| ≤ 4) :
    (cisBox a q).Mem (Complex.exp (Complex.I * x)) := by
  let y := x - 2 * q * Real.pi
  let z := CI.mk (RI.point 0) (reduced a q)
  have hz : z.Mem ((y:ℂ) * Complex.I) := by
    have hr := RI.mem_sub hx (RI.mem_mul (RI.mem_point (2*q)) mem_piBox)
    constructor
    · simp [z, RI.point, RI.Mem]
    · simpa [z, reduced, y] using hr
  have hn : ‖(y:ℂ) * Complex.I / ((32:ℕ):ℂ)‖ ≤ 1/8 := by
    simp only [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one,
      Complex.norm_natCast, y]
    norm_num
    linarith
  have h := (CI.mem_taylor (CI.mem_divNat hz (by decide : 0 < (32:ℕ))) 26).2
  have tail := Complex.exp_bound' (n := 27) (x := (y:ℂ) * Complex.I / ((32:ℕ):ℂ))
    (by exact (div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)).trans (by norm_num))
  have he := CI.mem_widen (r := 1) h (tail.trans (by
    calc
      _ ≤ (1/8:ℝ)^27 / (Nat.factorial 27 : ℝ) * 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hn 27) (Nat.cast_nonneg _)) (by norm_num)
      _ ≤ _ := by norm_num [scale]))
  have hs := CI.mem_square he 5
  rw [← Complex.exp_nat_mul] at hs
  have hy : ((↑(2^5:ℕ):ℂ) * ((y:ℂ) * Complex.I / ((32:ℕ):ℂ))) =
      Complex.I * x - (q:ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [y]
    push_cast
    ring
  rw [hy, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one] at hs
  exact hs
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_cosBox {a : RI} {x : ℝ} (hx : a.Mem x) (q : ℤ)
    (hq : |x - 2 * q * Real.pi| ≤ 4) : (cosBox a q).Mem (Real.cos x) := by
  simpa only [cosBox, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using (mem_cisBox hx q hq).1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_sinBox {a : RI} {x : ℝ} (hx : a.Mem x) (q : ℤ)
    (hq : |x - 2 * q * Real.pi| ≤ 4) : (sinBox a q).Mem (Real.sin x) := by
  simpa only [sinBox, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] using (mem_cisBox hx q hq).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def integrand (n : ℕ) (x u : ℝ) := Real.exp (-x*u) / (1+u)^n
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def scaledExpInt (n : ℕ) (x : ℝ) :=
  ∫ u in Ioi (0:ℝ), Real.exp (-x*u) / (1+u)^n
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma integrand_bounds (n : ℕ) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ integrand n x u ∧ integrand n x u ≤ Real.exp (-x*u) := by
  unfold integrand
  exact ⟨by positivity, div_le_self (Real.exp_pos _).le (one_le_pow₀ (by linarith))⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma integrand_integrable (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (integrand n x) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).mono'
    (Measurable.aestronglyMeasurable (by unfold integrand; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨ha, hb⟩ := integrand_bounds n x (mem_Ioi.mp hu).le
  rwa [Real.norm_eq_abs, abs_of_nonneg ha]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_nonneg (n : ℕ) (x : ℝ) : 0 ≤ scaledExpInt n x :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hu => (integrand_bounds n x (mem_Ioi.mp hu).le).1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_antitone (n : ℕ) : AntitoneOn (scaledExpInt n) (Ioi 0) := by
  intro x hx y hy h
  refine setIntegral_mono_on (integrand_integrable n hy) (integrand_integrable n hx)
    measurableSet_Ioi ?_
  intro u hu
  have hu' := mem_Ioi.mp hu
  gcongr
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_zero_order {x : ℝ} (hx : 0 < x) : scaledExpInt 0 x = 1 / x := by
  simp only [scaledExpInt, pow_zero, div_one, integral_exp_mul_Ioi (neg_neg_of_pos hx),
    mul_zero, Real.exp_zero, neg_div_neg_eq]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_le (n : ℕ) {x : ℝ} (hx : 0 < x) : scaledExpInt n x ≤ 1 / x := by
  rw [← scaledExpInt_zero_order hx]
  refine setIntegral_mono_on (integrand_integrable n hx) (integrand_integrable 0 hx)
    measurableSet_Ioi (fun u hu => ?_)
  simpa only [integrand, pow_zero, div_one] using (integrand_bounds n x (mem_Ioi.mp hu).le).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma shift_Ioi (g : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), g (1+u)) = ∫ t in Ioi (1:ℝ), g t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi (1:ℝ)).indicator g) 1]
  congr 1
  funext u
  simp [Set.indicator]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_eq_integral (n : ℕ) (x : ℝ) :
    Real.exp (-x) * scaledExpInt n x = ∫ t in Ioi (1:ℝ), Real.exp (-x*t) / t^n := by
  rw [scaledExpInt, ← integral_const_mul, ← shift_Ioi]
  congr 1
  funext u
  rw [mul_add, mul_one, Real.exp_add, mul_div_assoc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_zero {n : ℕ} (hn : 2 ≤ n) : scaledExpInt n 0 = 1 / ((n:ℝ) - 1) := by
  have h := scaledExpInt_eq_integral n 0
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h
  rw [h]
  have hn' : -(n:ℝ) < -1 := by exact_mod_cast (show -(n:ℤ) < -1 by omega)
  refine Eq.trans ?_ ((integral_Ioi_rpow_of_lt hn' zero_lt_one).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Real.rpow_neg (by linarith [mem_Ioi.mp ht] : 0 ≤ t), Real.rpow_natCast, one_div]
  · rw [Real.one_rpow, show -(n:ℝ) + 1 = -((n:ℝ) - 1) by ring, neg_div_neg_eq]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_doubling (n : ℕ) {y : ℝ} (hy : 0 < y) :
    scaledExpInt n y = (∫ u in (0:ℝ)..1, Real.exp (-y*u) / (1+u)^n) +
      (2:ℝ)^(1 - (n:ℤ)) * Real.exp (-y) * scaledExpInt n (2*y) := by
  have hi := integrand_integrable n hy
  refine (intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))).symm.trans (congrArg ((∫ u in (0:ℝ)..1, integrand n y u) + ·) ?_)
  rw [← shift_Ioi (integrand n y)]
  have h := integral_comp_mul_left_Ioi' (fun v => integrand n y (1+v)) 0 (by norm_num : (0:ℝ) < 2)
  rw [mul_zero, smul_eq_mul] at h
  rw [← h, scaledExpInt, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext u
  unfold integrand
  rw [show -y * (1+2*u) = -y + -(2*y)*u by ring, Real.exp_add,
    show (1:ℝ) + (1+2*u) = 2 * (1+u) by ring, mul_pow,
    zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, zpow_natCast]
  ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma integrand_deriv (n : ℕ) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (integrand n x) (-x * integrand n x u - (n:ℝ) * integrand (n+1) x u) u := by
  have ht : 0 < 1 + u := by linarith
  unfold integrand
  convert (((hasDerivAt_id' u).const_mul (-x)).exp.div
    (((hasDerivAt_id' u).const_add 1).pow n) (by simp only [Pi.pow_apply]; positivity)) using 1 <;> try rfl
  try simp only [Pi.pow_apply]
  cases n with
  | zero => simp [mul_comm]
  | succ n =>
    rw [Nat.succ_sub_one]
    simp only [pow_succ, Nat.cast_succ]
    field_simp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_ibp (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * scaledExpInt n x + (n:ℝ) * scaledExpInt (n+1) x = 1 := by
  have h₁ := (integrand_integrable n hx).const_mul (-x)
  have h₂ := (integrand_integrable (n+1) hx).const_mul (n:ℝ)
  have hlim : Tendsto (integrand n x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hx) tendsto_id))
    · filter_upwards [Ici_mem_atTop (0:ℝ)] with u hu using (integrand_bounds n x hu).1
    · filter_upwards [Ici_mem_atTop (0:ℝ)] with u hu using (integrand_bounds n x hu).2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hu => integrand_deriv n x hu) (h₁.sub h₂) hlim
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul] at h
  simp only [integrand, mul_zero, Real.exp_zero, add_zero, one_pow, div_one] at h
  unfold scaledExpInt
  linarith
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_antitone_zero {n : ℕ} (hn : 2 ≤ n) :
    AntitoneOn (scaledExpInt n) (Ici 0) := by
  intro x hx y hy hxy
  rcases (mem_Ici.mp hx).eq_or_lt with hx' | hx'
  · subst x
    rcases hxy.eq_or_lt with rfl | hy'
    · exact le_rfl
    have hi : IntegrableOn (integrand n 0) (Ioi 0) := by
      by_contra h
      have hz : scaledExpInt n 0 = 0 := integral_undef h
      rw [scaledExpInt_zero hn] at hz
      exact (by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                exact div_pos zero_lt_one (by linarith : (0:ℝ) < n - 1) : 0 < 1 / ((n:ℝ)-1)).ne' hz
    refine setIntegral_mono_on (integrand_integrable n hy') hi measurableSet_Ioi ?_
    intro u hu
    have hu' := mem_Ioi.mp hu
    gcongr
  · exact scaledExpInt_antitone n hx' (hx'.trans_le hxy) hxy
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma unscaled_integrable (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x*t) / t^n) (Ioi 1) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 1).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mem_Ioi.mp ht
  have ht0 : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_self (Real.exp_pos _).le (one_le_pow₀ ht'.le)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma hasDerivAt_unscaled_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.exp (-y) * scaledExpInt (n+1) y)
      (-(Real.exp (-x) * scaledExpInt n x)) x := by
  simp_rw [scaledExpInt_eq_integral, ← integral_neg]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1:ℝ)))
    (F := fun y t : ℝ => Real.exp (-y*t) / t^(n+1))
    (F' := fun y t : ℝ => -(Real.exp (-y*t) / t^n))
    (Ioi_mem_nhds (show x/2 < x by linarith))
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop))
    (unscaled_integrable (n+1) hx)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (bound := fun t => Real.exp (-(x/2)*t) / t^n)
  refine (h ?_ (unscaled_integrable n (by positivity)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have ht' : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    have hy' := mem_Ioi.mp hy
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y _
    have ht' : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    convert ((((hasDerivAt_id' y).neg.mul_const t).exp).div_const (t^(n+1))) using 1 <;> try rfl
    try simp only [Pi.neg_apply, pow_succ]
    field_simp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma hasDerivAt_unscaled {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.exp (-y) * scaledExpInt n y)
      (-(Real.exp (-x) * scaledExpInt (n-1) x)) x := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hasDerivAt_unscaled_succ (n-1) hx
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma hasDerivAt_unscaled_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.exp (-y) * scaledExpInt 1 y) (-Real.exp (-x) / x) x := by
  simpa only [scaledExpInt_zero_order hx, mul_one_div, neg_div] using hasDerivAt_unscaled_succ 0 hx
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def asymSum (n K : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range K, (-1:ℝ)^j * n.ascFactorial j / x^(j+1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_remainder (n K : ℕ) {x : ℝ} (hx : 0 < x) :
    scaledExpInt n x = asymSum n K x +
      (-1:ℝ)^K * n.ascFactorial K / x^K * scaledExpInt (n+K) x := by
  induction K with
  | zero => simp [asymSum]
  | succ K ih =>
    rw [ih, asymSum, asymSum, Finset.sum_range_succ, Nat.ascFactorial_succ]
    push_cast
    rw [pow_succ, pow_succ, ← Nat.add_assoc]
    have h := scaledExpInt_ibp (n+K) hx
    push_cast at h
    field_simp
    linear_combination ((-1:ℝ)^K * n.ascFactorial K) * h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_bracket (n K : ℕ) {x : ℝ} (hx : 0 < x) :
    scaledExpInt n x ∈ uIcc (asymSum n K x) (asymSum n (K+1) x) := by
  have h₁ := scaledExpInt_nonneg (n+K) x
  have h₂ := scaledExpInt_le (n+K) hx
  let c := (-1:ℝ)^K * n.ascFactorial K / x^K
  have hs : asymSum n (K+1) x = asymSum n K x + c * (1 / x) := by
    unfold asymSum c
    rw [Finset.sum_range_succ, pow_succ]
    ring
  rw [hs, scaledExpInt_remainder n K hx, mem_uIcc]
  rcases le_total 0 c with h | h
  · left
    exact ⟨le_add_of_nonneg_right (mul_nonneg h h₁), add_le_add_right
      (mul_le_mul_of_nonneg_left h₂ h) _⟩
  · right
    exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left h₂ h) _,
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h h₁)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_error (n K : ℕ) {x : ℝ} (hx : 0 < x) :
    |scaledExpInt n x - asymSum n K x| ≤ (n.ascFactorial K:ℝ) / x^(K+1) := by
  rw [scaledExpInt_remainder n K hx, add_sub_cancel_left, abs_mul, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by positivity : 0 < x^K), abs_of_nonneg (scaledExpInt_nonneg _ _), pow_succ]
  exact (mul_le_mul_of_nonneg_left (scaledExpInt_le (n+K) hx)
    (by positivity : 0 ≤ (n.ascFactorial K:ℝ) / x^K)).trans_eq (by ring)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_six_error {x : ℝ} (hx : 100 ≤ x) :
    |scaledExpInt 6 x - asymSum 6 94 x| ≤ 778 / 10^39 := by
  refine (scaledExpInt_error 6 94 (by linarith : 0 < x)).trans ?_
  calc
    _ ≤ ((6:ℕ).ascFactorial 94:ℝ) / 100^(94+1) := by gcongr
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by decide +kernel :
        (6:ℕ).ascFactorial 94 * 10^39 ≤ 778 * 100^(94+1))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def asymBox (a : RI) (n : ℕ) : ℕ → RI
  | 0 => (RI.ofI (0) ( a.invPos.hi))
  | k+1 =>
    ((RI.point 1).sub ((RI.point n).mul (asymBox a (n+1) k))).mul a.invPos
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_asymBox {a : RI} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo) (n K : ℕ) :
    (asymBox a n K).Mem (scaledExpInt n x) := by
  have h := RI.pos_of_lo_pos hx ha
  have hi := RI.mem_invPos hx ha
  induction K generalizing n with
  | zero =>
    simp only [RI.Mem, asymBox, RI.lo_ofI, RI.hi_ofI]
    constructor
    · simpa only [Int.cast_zero] using mul_nonneg scale_pos.le (scaledExpInt_nonneg n x)
    · exact (mul_le_mul_of_nonneg_left (by simpa only [one_div] using scaledExpInt_le n h)
        scale_pos.le).trans hi.2
  | succ k ih =>
    have he : scaledExpInt n x = (1 - n * scaledExpInt (n+1) x) * x⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff h.ne']
      linarith [scaledExpInt_ibp n h]
    rw [he]
    simpa only [asymBox, Int.cast_one, Int.cast_natCast] using
      RI.mem_mul (RI.mem_sub (RI.mem_point 1) (RI.mem_mul (RI.mem_point n) (ih (n+1)))) hi
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def momentBox (k : ℕ) (b : RI) : RI :=
  if k % 2 = 0 then (b.add b).divNat (k+1) else RI.point 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def midState (d : ℕ) (z : RI) : ℕ → RI × RI × RI
  | 0 =>
    let b := RI.rat 1 d
    (RI.point 1, b, momentBox 0 b)
  | k+1 =>
    let p := midState d z k
    let e := (p.1.mul z).divNat (k+1)
    let b := (e.add p.2.1).divNat d
    (e, b, p.2.2.add (momentBox (k+1) b))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def midBox (d : ℕ) (z : RI) : RI :=
  let p := midState d z 81
  p.2.2.widen (2 * (1 + p.2.1.abs.hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def cellBox (N i : ℕ) (a : RI) : RI :=
  let z := a.divNat (2*N)
  ((expBox z.neg 6).pow (2*i+1)).mul (midBox (2*N + (2*i+1)) z)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def baseQuad (N : ℕ) (a : RI) : RI := RI.rangeSum (fun i => cellBox N i a) N
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def midCoeff (d : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => 1 / d
  | k+1 => (z^(k+1) / ((k+1).factorial:ℝ) + midCoeff d z k) / d
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def midPoly (d : ℕ) (z : ℝ) (k : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (k+1), midCoeff d z j * t^j
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_momentBox {b : RI} {x : ℝ} (hx : b.Mem x) (k : ℕ) :
    (momentBox k b).Mem (∫ t in (-1:ℝ)..1, x * t^k) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, pow_succ,
    neg_one_pow_eq_ite, momentBox]
  simp only [Nat.even_iff]
  split_ifs with h
  · convert RI.mem_divNat (RI.mem_add hx hx) (Nat.succ_pos k) using 1
    push_cast
    ring
  · simpa using RI.mem_point 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_midState {a : RI} {z : ℝ} (hz : a.Mem z) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (midState d a k).1.Mem (z^k / k.factorial) ∧
    (midState d a k).2.1.Mem (midCoeff d z k) ∧
    (midState d a k).2.2.Mem (∫ t in (-1:ℝ)..1, midPoly d z k t) := by
  suffices h : (midState d a k).1.Mem (z^k / k.factorial) ∧
      (midState d a k).2.1.Mem (midCoeff d z k) ∧
      (midState d a k).2.2.Mem (∑ j ∈ Finset.range (k+1),
        ∫ t in (-1:ℝ)..1, midCoeff d z j * t^j) by
    unfold midPoly
    rw [intervalIntegral.integral_finsetSum (f := fun j t => midCoeff d z j * t^j)
      (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact h
  induction k with
  | zero =>
    have hb : (RI.rat 1 d).Mem (midCoeff d z 0) := by
      simpa only [midCoeff, Int.cast_one] using RI.mem_rat 1 d hd
    refine ⟨by simpa [midState] using RI.mem_point 1, hb, ?_⟩
    rw [Finset.sum_range_one]
    exact mem_momentBox hb 0
  | succ k ih =>
    have he : ((midState d a k).1.mul a |>.divNat (k+1)).Mem
        (z^(k+1) / (Nat.factorial (k+1):ℝ)) := by
      convert RI.mem_divNat (RI.mem_mul ih.1 hz) (Nat.succ_pos k) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    have hb : (midState d a (k+1)).2.1.Mem (midCoeff d z (k+1)) :=
      RI.mem_divNat (RI.mem_add he ih.2.1) hd
    rw [Finset.sum_range_succ]
    exact ⟨he, hb, RI.mem_add ih.2.2 (mem_momentBox hb _)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma midPoly_residual {d : ℕ} (hd : 0 < d) (z t : ℝ) (k : ℕ) :
    ((d:ℝ)-t) * midPoly d z k t =
      (∑ j ∈ Finset.range (k+1), (z*t)^j / j.factorial) - midCoeff d z k * t^(k+1) := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  induction k with
  | zero =>
    simp [midPoly, midCoeff]
    field_simp
  | succ k ih =>
    have he : midPoly d z (k+1) t = midPoly d z k t + midCoeff d z (k+1) * t^(k+1) :=
      Finset.sum_range_succ _ _
    rw [he, mul_add, ih, Finset.sum_range_succ _ (k+1), midCoeff, mul_pow, pow_succ t (k+1)]
    field_simp
    ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma midPoly_error {d : ℕ} (hd : 2 ≤ d) {z t : ℝ} (hz : |z| ≤ 8) (ht : |t| ≤ 1) :
    |Real.exp (z*t) / ((d:ℝ)-t) - midPoly d z 81 t| ≤
      1 / (scale:ℝ) + |midCoeff d z 81| := by
  have hdt : 1 ≤ (d:ℝ) - t := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith [(abs_le.mp ht).2]
  have hdt' : 0 < (d:ℝ)-t := by linarith
  have hzt : |z*t| ≤ 8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hz
  have he := exp_tail (m := 82) hzt (by norm_num)
  have hb : (8:ℝ)^82 / (Nat.factorial 82 : ℝ) * 2 ≤ 1 / (scale:ℝ) := by norm_num [scale]
  rw [div_sub' hdt'.ne', midPoly_residual (by omega : 0 < d), sub_sub_eq_add_sub,
    add_sub_right_comm, abs_div, abs_of_pos hdt']
  refine (div_le_self (abs_nonneg _) hdt).trans ((abs_add_le _ _).trans (add_le_add
    (he.trans hb) ?_))
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_midBox {a : RI} {z : ℝ} (ha : a.Mem z) {d : ℕ} (hd : 2 ≤ d)
    (hz : |z| ≤ 8) :
    (midBox d a).Mem (∫ t in (-1:ℝ)..1, Real.exp (z*t) / ((d:ℝ)-t)) := by
  have hs := mem_midState ha (show 0 < d by omega) 81
  apply RI.mem_widen hs.2.2
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hg : IntervalIntegrable (fun t => Real.exp (z*t) / ((d:ℝ)-t)) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (g := fun t : ℝ => (d:ℝ) - t) (by fun_prop) (by fun_prop)
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact ne_of_gt (by linarith [ht.2])
  have hp : IntervalIntegrable (midPoly d z 81) volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold midPoly; fun_prop) _ _
  rw [← intervalIntegral.integral_sub hg hp, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / (scale:ℝ) +
    |midCoeff d z 81|) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    rw [Real.norm_eq_abs]
    exact midPoly_error hd hz (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  · push_cast
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 1 - -1)]
    rw [mul_div_assoc, add_div]
    linarith [RI.abs_bound hs.2.1]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma quad_cell_identity (y : ℝ) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (∫ u in (i:ℝ)/N..((i+1:ℕ):ℝ)/N, integrand 1 y u) =
    Real.exp (-(y / ((2*N:ℕ):ℝ))) ^ (2*i+1) *
      ∫ t in (-1:ℝ)..1, Real.exp (y / ((2*N:ℕ):ℝ) * t) / (((2*N+(2*i+1):ℕ):ℝ)-t) := by
  let m := (2 * (i:ℝ)+1) / (2*N)
  have hc : m + 1 / (-(2*(N:ℝ))) = (i:ℝ) / N := by
    dsimp [m]; field_simp; ring
  have hd : m + (-1) / (-(2*(N:ℝ))) = ((i+1:ℕ):ℝ) / N := by
    dsimp [m]; push_cast; field_simp; ring
  have h := intervalIntegral.inv_smul_integral_comp_add_div
    (a := 1) (b := -1) (integrand 1 y) (-(2*(N:ℝ))) m
  rw [hc, hd, smul_eq_mul, intervalIntegral.integral_symm, inv_neg, neg_mul_neg] at h
  rw [← h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  unfold integrand
  rw [pow_one, ← Real.exp_nat_mul, ← mul_div_assoc (Real.exp _), ← Real.exp_add]
  push_cast
  have he : -y * (m + t / -(2 * (N:ℝ))) =
      (2 * (i:ℝ) + 1) * -(y / (2*N)) + y / (2*N) * t := by
    dsimp [m]
    ring
  rw [he]
  dsimp only [m]
  rw [← div_eq_inv_mul, ← div_mul_eq_div_div]
  congr 1
  field_simp
  ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_cellBox {a : RI} {y : ℝ} (ha : a.Mem y) {N : ℕ} (hN : 0 < N)
    (hy : |y / ((2*N:ℕ):ℝ)| ≤ 8) (i : ℕ) :
    (cellBox N i a).Mem (∫ u in (i:ℝ)/N..((i+1:ℕ):ℝ)/N, integrand 1 y u) := by
  rw [quad_cell_identity y hN i]
  have hz := RI.mem_divNat ha (by positivity : 0 < 2*N)
  have he := mem_expBox (RI.mem_neg hz) 6 (by rw [abs_neg]; norm_num only [show (2:ℝ)^6 / 8 = 8 by norm_num]; exact hy)
  exact RI.mem_mul (RI.mem_pow he _) (mem_midBox hz (by omega) hy)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_baseQuad {a : RI} {y : ℝ} (ha : a.Mem y) {N : ℕ} (hN : 0 < N)
    (hy : |y| ≤ 16 * N) :
    (baseQuad N a).Mem (∫ u in (0:ℝ)..1, integrand 1 y u) := by
  have hz : |y / ((2*N:ℕ):ℝ)| ≤ 8 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ((2*N:ℕ):ℝ)), div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hi (i : ℕ) (_ : i < N) :
      IntervalIntegrable (integrand 1 y) volume ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N) := by
    apply ContinuousOn.intervalIntegrable
    unfold integrand
    apply ContinuousOn.div (f := fun u : ℝ => Real.exp (-y*u)) (g := fun u : ℝ => (1+u)^1) (by fun_prop) (by fun_prop)
    intro t ht
    have ht' : 0 ≤ t := (le_min (by positivity) (by positivity)).trans ht.1
    exact ne_of_gt (by positivity)
  have h := RI.mem_rangeSum (mem_cellBox ha hN hz) N
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/N) hi,
    Nat.cast_zero, zero_div, div_self (by positivity : (N:ℝ) ≠ 0)] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def shortIntegral (n : ℕ) (y : ℝ) :=
  ∫ u in (0:ℝ)..1, integrand n y u
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma shortIntegral_recurrence (n : ℕ) {y : ℝ} (hy : 0 < y) :
    shortIntegral (n+2) y =
      (1 - Real.exp (-y) / 2^(n+1) - y * shortIntegral (n+1) y) / ((n+1:ℕ):ℝ) := by
  have split (k : ℕ) : shortIntegral (k+1) y =
      scaledExpInt (k+1) y - (Real.exp (-y) / 2^k) * scaledExpInt (k+1) (2*y) := by
    rw [scaledExpInt_doubling _ hy, Nat.cast_succ, show (1:ℤ) - ((k:ℤ)+1) = -k by ring,
      zpow_neg, zpow_natCast, div_eq_inv_mul]
    exact (add_sub_cancel_right _ _).symm
  rw [split (n+1), split n, eq_div_iff (by positivity), pow_succ]
  have h₁ := scaledExpInt_ibp (n+1) hy
  have h₂ := scaledExpInt_ibp (n+1) (show 0 < 2*y by positivity)
  linear_combination h₁ - (Real.exp (-y) / (2^n * 2)) * h₂
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def quadSucc (a : RI) (N : ℕ) : ℕ → RI
  | 0 => baseQuad N a
  | k+1 =>
    let boundary := (expBox a.neg).divNat (2^(k+1))
    (((RI.point 1).sub boundary).sub (a.mul (quadSucc a N k))).divNat (k+1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def quadBox (n N : ℕ) (a : RI) := quadSucc a N (n-1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_quadBox {a : RI} {y : ℝ} (ha : a.Mem y) (hy : 0 < y)
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (hm : y ≤ 16 * N) (he : y ≤ 128) :
    (quadBox n N a).Mem (∫ u in (0:ℝ)..1, Real.exp (-y*u) / (1+u)^n) := by
  cases n with
  | zero => omega
  | succ k =>
    change (quadSucc a N k).Mem (shortIntegral (k+1) y)
    clear hn
    induction k with
    | zero => exact mem_baseQuad ha hN (by rwa [abs_of_pos hy])
    | succ k ih =>
      rw [shortIntegral_recurrence k hy]
      have hb := RI.mem_divNat (mem_expBox (RI.mem_neg ha) 10
        (by rw [abs_neg, abs_of_pos hy]; norm_num; exact he)) (by positivity : 0 < 2^(k+1))
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
      exact RI.mem_divNat (RI.mem_sub (RI.mem_sub (by simpa only [Int.cast_one] using RI.mem_point 1)
        hb) (RI.mem_mul ha ih)) (Nat.succ_pos k)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def scaledPositive (n : ℕ) : ℕ → RI → RI
  | 0, a => asymBox (a.imax (RI.point 100)) n 94
  | k+1, a =>
    (quadBox n 8 a).add (((expBox a.neg).mul
      (scaledPositive n k (a.add a))).divNat (2^(n-1)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_scaledPositive {n : ℕ} (hn : 0 < n) (steps : ℕ) {a : RI} {x : ℝ}
    (ha : a.Mem x) (hx : 0 < x) (hl : 100 ≤ 2^steps*x)
    (hu : steps = 0 ∨ 2^steps*x ≤ 200) :
    (scaledPositive n steps a).Mem (scaledExpInt n x) := by
  induction steps generalizing a x with
  | zero =>
    simp only [pow_zero, one_mul] at hl
    have hm := RI.mem_max ha (RI.mem_point 100)
    rw [Int.cast_ofNat, max_eq_left hl] at hm
    exact mem_asymBox hm (lt_of_lt_of_le (by decide +kernel : 0 < (RI.point 100).lo)
      (by simp only [RI.imax,RI.lo_ofI]; exact le_max_right _ _)) _ _
  | succ k ih =>
    have hu' := hu.resolve_left (Nat.succ_ne_zero k)
    rw [pow_succ, mul_assoc] at hu' hl
    have h₀ : x ≤ 100 := by
      have : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      nlinarith
    have hh := RI.mem_add ha ha
    rw [← two_mul] at hh
    have htail := ih hh (by positivity) hl (.inr hu')
    have hq := mem_quadBox ha hx hn (by decide : 0 < 8) (by norm_num; linarith) (by linarith)
    have he := mem_expBox (RI.mem_neg ha) 10 (by rw [abs_neg, abs_of_pos hx]; norm_num; linarith)
    rw [scaledExpInt_doubling n hx]
    apply RI.mem_add hq
    convert RI.mem_divNat (RI.mem_mul he htail) (by positivity : 0 < 2^(n-1)) using 1
    rw [show (1:ℤ) - n = -((n-1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast, Nat.cast_pow,
      Nat.cast_ofNat, div_eq_inv_mul, mul_assoc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def scaledExpIntBox (n steps : ℕ) (a : RI) : RI :=
  if a.hi = 0 then RI.rat 1 (n-1) else scaledPositive n steps a
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_scaledExpIntBox {n : ℕ} (hn : 0 < n) (steps : ℕ) {a : RI} {x : ℝ}
    (ha : a.Mem x) (hx : 0 < x) (hl : 100 ≤ 2^steps*x)
    (hu : steps = 0 ∨ 2^steps*x ≤ 200) :
    (scaledExpIntBox n steps a).Mem (scaledExpInt n x) := by
  have hp : (0:ℝ) < a.hi := (mul_pos scale_pos hx).trans_le ha.2
  have h : a.hi ≠ 0 := by exact_mod_cast hp.ne'
  rw [scaledExpIntBox, if_neg h]
  exact mem_scaledPositive hn steps ha hx hl hu
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma mem_scaledExpIntBox_zero {n : ℕ} (hn : 2 ≤ n) (steps : ℕ) :
    (scaledExpIntBox n steps (RI.point 0)).Mem (scaledExpInt n 0) := by
  rw [scaledExpInt_zero hn, scaledExpIntBox, if_pos (by simp [RI.point])]
  simpa only [Int.cast_one, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using
    RI.mem_rat 1 (n-1) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma exists_scaledExpIntBox {a : RI} {x : ℝ} (ha : a.Mem x) (hx : 0 < x) :
    ∃ k : ℕ, 100 ≤ 2^k*x ∧ (∀ j < k, 2^j*x < 100) ∧
      ∀ n : ℕ, 0 < n → (scaledExpIntBox n k a).Mem (scaledExpInt n x) := by
  have h : ∃ k : ℕ, 100 ≤ 2^k*x := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (100/x) (by norm_num : (1:ℝ) < 2)
    exact ⟨k, ((div_lt_iff₀ hx).mp hk).le⟩
  have hm : ∀ j < Nat.find h, 2^j*x < 100 :=
    fun j hj => lt_of_not_ge (Nat.find_min h hj)
  refine ⟨Nat.find h, Nat.find_spec h, hm, fun n hn =>
    mem_scaledExpIntBox hn _ ha hx (Nat.find_spec h) ?_⟩
  by_cases hk : Nat.find h = 0
  · exact .inl hk
  · right
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hk, pow_succ]
    linarith [hm k (by omega)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
lemma scaledExpInt_endpoint_bound {n : ℕ} {a l r : RI} {x : ℝ} (ha : a.Mem x)
    (hlo : 0 < a.lo)
    (hl : l.Mem (scaledExpInt n ((a.lo:ℝ) / scale)))
    (hr : r.Mem (scaledExpInt n ((a.hi:ℝ) / scale))) :
    (RI.ofI r.lo l.hi).Mem (scaledExpInt n x) := by
  have h₁ : 0 < (a.lo:ℝ) / scale := div_pos (by exact_mod_cast hlo) scale_pos
  have h₂ := RI.pos_of_lo_pos ha hlo
  have h₃ := h₂.trans_le (RI.le_upper ha)
  simp only [RI.Mem, RI.lo_ofI, RI.hi_ofI]
  exact ⟨hr.1.trans (mul_le_mul_of_nonneg_left
    (scaledExpInt_antitone n h₂ h₃ (RI.le_upper ha)) scale_pos.le),
    (mul_le_mul_of_nonneg_left (scaledExpInt_antitone n h₁ h₂ (RI.lower_le ha))
      scale_pos.le).trans hl.2⟩
end LJKernelIV
end
section
open LJKernelIV
open Complex (I)
namespace LJBoxCerts
noncomputable section
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def bGeom := Real.sqrt 3 / 2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def tStar := 2 / Real.sqrt 3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def cScale := Real.pi * tStar
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem cScale_pos : 0 < cScale := by unfold cScale tStar; positivity
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def hDamp : ℝ := 17 / 50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def HDamp : ℝ := 27 / 50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def waveDen (k t : ℝ) : ℝ := k^2+t^2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def Xwave (k t : ℝ) : ℝ := (4/3)/waveDen k t
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def lambda (k t : ℝ) : ℂ := ((k:ℂ)+I*t)/(bGeom*waveDen k t : ℝ)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def zeta (k v t : ℝ) : ℂ := -(t:ℂ)*(Xwave k t:ℂ)+I*(k*Xwave k t-v:ℝ)
end
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def sqrt3Box := sqrtBox 2531395091202226821444082793948437699496376808652
  2531395091202226821444082793948437699496376808653
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem sqrt3Box_val : sqrt3Box =
    (RI.ofI (2531395091202226821444082793948437699496376808652) (2531395091202226821444082793948437699496376808653)) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem sqrt3Box_mem : sqrt3Box.Mem (Real.sqrt 3) := by
  simpa only [Int.cast_ofNat, sqrt3Box, sqrtBox, RI.lo_ofI, RI.hi_ofI] using
    (mem_sqrtBox_int (x := 3) (lo := sqrt3Box.lo) (hi := sqrt3Box.hi)
      (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem two_mem : (RI.point 2).Mem 2 := by
  simpa only [Int.cast_ofNat] using RI.mem_point 2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def bGeomBox : RI :=
  (RI.ofI (1265697545601113410722041396974218849748188404326) (1265697545601113410722041396974218849748188404327))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem bGeomBox_val : bGeomBox = sqrt3Box.divNat 2 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem bGeomBox_mem : bGeomBox.Mem bGeom := by
  rw [bGeomBox_val, bGeom]
  simpa only [Nat.cast_ofNat] using RI.mem_divNat sqrt3Box_mem (by decide : 0 < 2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def tStarBox : RI :=
  (RI.ofI (1687596727468151214296055195965625132997584539100) (1687596727468151214296055195965625132997584539103))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem tStarBox_val : tStarBox = (RI.point 2).mul sqrt3Box.invPos := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem tStarBox_mem : tStarBox.Mem tStar := by
  rw [tStarBox_val, tStar, div_eq_mul_inv]
  exact RI.mem_mul two_mem (RI.mem_invPos sqrt3Box_mem (by decide +kernel))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def cScaleBox : RI :=
  (RI.ofI (5301741481236120285437915476688668098259187692940) (5301741481236120285437915476688668098259187694567))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem cScaleBox_val : cScaleBox = piBox.mul tStarBox := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem cScaleBox_mem : cScaleBox.Mem cScale := by
  rw [cScaleBox_val]
  exact RI.mem_mul mem_piBox tStarBox_mem
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CposBox : RI :=
  (RI.ofI (31238626838861523805555102801251049438172526866967) (31238626838861523805555102801251049438174368144987))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def CnegBox : RI :=
  (RI.ofI (74017812131647235042854436300796001844688047934309) (74017812131647235042854436300796001844690229325543))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
structure Params where
  p : ℝ
  q : ℝ
  hp : CposBox.Mem p
  hq : CnegBox.Mem q
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
abbrev FiniteSpace := (Fin 16 → ℂ) × (Fin 16 → ℂ)
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def tFreq (j : Fin 16) : ℝ := j.val / 18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def rate (k : ℝ) (out : Bool) (t : ℝ) : ℂ :=
  if out then Complex.I * Real.pi * zeta k hDamp t
  else ((Real.pi * (hDamp - k) : ℝ) : ℂ) + Complex.I * Real.pi * t
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def factor (k : ℝ) (out : Bool) (t : ℝ) : ℂ := if out then lambda k t else 1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def carrier (k : ℝ) (out : Bool) (s t : ℝ) : ℂ :=
  factor k out t * Complex.exp (rate k out t * s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def modeJet (v : Fin 16 → ℂ) (k : ℝ) (out : Bool) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j, (v j * rate k out (tFreq j) ^ n * carrier k out s (tFreq j)).re
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def atomicJet (a b : FiniteSpace) (n : ℕ) (s : ℝ) : ℝ :=
  modeJet a.1 HDamp false n s + modeJet b.1 HDamp true n s +
    (modeJet a.2 hDamp false n s + modeJet b.2 hDamp true n s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def atomicR (a b : FiniteSpace) := atomicJet a b
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def atomicH (a b : FiniteSpace) := atomicJet b a
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem modeJet_hasDerivAt (v : Fin 16 → ℂ) (k : ℝ) (out : Bool) (n : ℕ) (s : ℝ) :
    HasDerivAt (modeJet v k out n) (modeJet v k out (n+1) s) s := by
  unfold modeJet
  apply HasDerivAt.fun_sum
  intro j _
  let z := rate k out (tFreq j)
  let l := factor k out (tFreq j)
  have h := ((((hasDerivAt_id' (s:ℂ)).const_mul z).cexp).const_mul l).const_mul
    (v j * z^n)
  convert h.real_of_complex using 1 <;> try rfl
  all_goals simp only [carrier, z, l, pow_succ, mul_one, mul_comm, mul_assoc, mul_left_comm]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem atomicJet_hasDerivAt (a b : FiniteSpace) (n : ℕ) (s : ℝ) :
    HasDerivAt (atomicJet a b n) (atomicJet a b (n+1) s) s :=
  ((modeJet_hasDerivAt _ _ _ _ _).add (modeJet_hasDerivAt _ _ _ _ _)).add
    ((modeJet_hasDerivAt _ _ _ _ _).add (modeJet_hasDerivAt _ _ _ _ _))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def vs : ℕ → ℝ → ℝ
  | 0, x => x⁻¹
  | n+1, x => (1 + ((n+1:ℕ):ℝ) * vs n x) / x
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def vMix (par : Params) (i : ℕ) (x : ℝ) := par.p * vs (5+i) x - par.q * vs (2+i) x
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def wMix (par : Params) (i : ℕ) (x : ℝ) :=
  par.p * scaledExpInt (6-i) x - par.q * scaledExpInt (3-i) x
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
abbrev Moments := ℕ → ℝ → ℝ
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def ph := Real.pi * hDamp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def rawShort (m : Moments) (i : ℕ) (s : ℝ) :=
  Real.exp (-(cScale*s)) * m i (cScale*s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def short (m : Moments) (i : ℕ) (s : ℝ) :=
  Real.exp ((ph-cScale)*s) * m i (cScale*s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def shortD (m : Moments) (i : ℕ) (s : ℝ) :=
  ph * short m i s - cScale * short m (i+1) s
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def shortDD (m : Moments) (s : ℝ) :=
  ph * shortD m 0 s - cScale * shortD m 1 s
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def shellWeight (s : ℝ) := Real.exp (Real.pi*(17/50)*s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem weighted_short (m : Moments) (i : ℕ) (s : ℝ) :
    shellWeight s * rawShort m i s = short m i s := by
  change Real.exp (ph*s) * _ = _
  rw [rawShort, ← mul_assoc, ← Real.exp_add, short, sub_mul, sub_eq_add_neg]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def JR_ref (par : Params) (a b : FiniteSpace) := fun s => short (vMix par) 0 s - atomicR a b 0 s
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def JH_ref (par : Params) (a b : FiniteSpace) := fun s => short (wMix par) 0 s + atomicH a b 0 s
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JR_ref_eq (par : Params) (a b : FiniteSpace) :
    (JR_ref par) a b = fun s => short (vMix par) 0 s - atomicR a b 0 s := by
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JH_ref_eq (par : Params) (a b : FiniteSpace) :
    (JH_ref par) a b = fun s => short (wMix par) 0 s + atomicH a b 0 s := by
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem vs_hasDerivAt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.exp (-t) * vs n t) (-(Real.exp (-x) * vs (n+1) x)) x := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (hasDerivAt_id' x).neg.exp
  induction n with
  | zero =>
    simp only [vs, ← div_eq_mul_inv]
    convert h.div (hasDerivAt_id' x) hx.ne' using 1 <;> try rfl
    push_cast
    field_simp
    ring
  | succ n ih =>
    have he (t : ℝ) : Real.exp (-t) * vs (n+1) t =
        (Real.exp (-t) + ((n+1:ℕ):ℝ) * (Real.exp (-t) * vs n t)) / t := by
      rw [vs]; ring
    simp_rw [he]
    convert (h.add (ih.const_mul ((n+1:ℕ):ℝ))).div (hasDerivAt_id' x) hx.ne' using 1 <;> try rfl
    simp only [vs, Pi.add_apply]
    push_cast
    field_simp
    ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def Step (m : Moments) (i : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt (fun t => Real.exp (-t) * m i t)
    (-(Real.exp (-x) * m (i+1) x)) x
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem vStep (par : Params) (i : ℕ) : Step (vMix par) i := by
  intro x hx
  convert ((vs_hasDerivAt (5+i) hx).const_mul par.p).sub
    ((vs_hasDerivAt (2+i) hx).const_mul par.q) using 1 <;> try rfl
  · ext; simp only [vMix, Pi.sub_apply]; ring
  · simp only [vMix, ← Nat.add_assoc]; ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem wStep (par : Params) (i : ℕ) (hi : i ≤ 1) : Step (wMix par) i := by
  intro x hx
  convert ((hasDerivAt_unscaled (n := 6-i) (by omega) hx).const_mul par.p).sub
    ((hasDerivAt_unscaled (n := 3-i) (by omega) hx).const_mul par.q) using 1 <;> try rfl
  · ext; simp only [wMix, Pi.sub_apply]; ring
  · simp only [wMix, Nat.sub_sub]; ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem rawShort_hasDerivAt {m : Moments} {i : ℕ} (h : Step m i)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (rawShort m i) (-cScale * rawShort m (i+1) s) s := by
  convert (h _ (mul_pos cScale_pos hs)).comp s ((hasDerivAt_id' s).const_mul cScale) using 1 <;> try rfl
  unfold rawShort; ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem short_hasDerivAt {m : Moments} {i : ℕ} (h : Step m i)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (short m i) (shortD m i s) s := by
  rw [show short m i = fun t => shellWeight t * rawShort m i t from
      funext fun t => (weighted_short _ _ t).symm]
  have hw : HasDerivAt shellWeight (shellWeight s * (ph * 1)) s :=
    ((hasDerivAt_id' s).const_mul ph).exp
  convert hw.mul (rawShort_hasDerivAt h hs) using 1 <;> try rfl
  rw [shortD, ← weighted_short, ← weighted_short]
  ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem shortD_hasDerivAt {m : Moments} (h : Step m 0) (h' : Step m 1)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (shortD m 0) (shortDD m s) s :=
  ((short_hasDerivAt h hs).const_mul ph).sub ((short_hasDerivAt h' hs).const_mul cScale)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JR_ref_hasDerivAt (par : Params) (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    HasDerivAt ((JR_ref par) a b) (shortD (vMix par) 0 s - atomicR a b 1 s) s := by
  rw [(JR_ref_eq par)]
  exact (short_hasDerivAt ((vStep par) 0) hs).sub (atomicJet_hasDerivAt _ _ _ _)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JH_ref_hasDerivAt (par : Params) (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    HasDerivAt ((JH_ref par) a b) (shortD (wMix par) 0 s + atomicH a b 1 s) s := by
  rw [(JH_ref_eq par)]
  exact (short_hasDerivAt ((wStep par) 0 (by decide)) hs).add (atomicJet_hasDerivAt _ _ _ _)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JR_ref_deriv (par : Params) (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    deriv ((JR_ref par) a b) s = shortD (vMix par) 0 s - atomicR a b 1 s :=
  ((JR_ref_hasDerivAt par) a b hs).deriv
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JH_ref_deriv (par : Params) (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    deriv ((JH_ref par) a b) s = shortD (wMix par) 0 s + atomicH a b 1 s :=
  ((JH_ref_hasDerivAt par) a b hs).deriv
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JR_ref_deriv_hasDerivAt (par : Params) (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv ((JR_ref par) a b)) (shortDD (vMix par) s - atomicR a b 2 s) s := by
  apply ((shortD_hasDerivAt ((vStep par) 0) ((vStep par) 1) hs).sub
    (atomicJet_hasDerivAt a b 1 s)).congr_of_eventuallyEq
  exact (lt_mem_nhds hs).mono fun _ ht => (JR_ref_deriv par) a b ht
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JH_ref_deriv_hasDerivAt (par : Params) (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv ((JH_ref par) a b)) (shortDD (wMix par) s + atomicH a b 2 s) s := by
  apply ((shortD_hasDerivAt ((wStep par) 0 (by decide)) ((wStep par) 1 (by decide)) hs).add
    (atomicJet_hasDerivAt b a 1 s)).congr_of_eventuallyEq
  exact (lt_mem_nhds hs).mono fun _ ht => (JH_ref_deriv par) a b ht
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JR_ref_deriv2 (par : Params) (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    deriv (deriv ((JR_ref par) a b)) s = shortDD (vMix par) s - atomicR a b 2 s :=
  ((JR_ref_deriv_hasDerivAt par) a b hs).deriv
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem JH_ref_deriv2 (par : Params) (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    deriv (deriv ((JH_ref par) a b)) s = shortDD (wMix par) s + atomicH a b 2 s :=
  ((JH_ref_deriv_hasDerivAt par) a b hs).deriv
end
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
structure CollapsedCoeffsBox where
  c1Box : Fin 16 → CI
  c2Box : Fin 16 → CI
  d1Box : Fin 16 → CI
  d2Box : Fin 16 → CI
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
structure CollapsedCoeffsBox.Valid (B : CollapsedCoeffsBox) (a b : FiniteSpace) : Prop where
  c1 : ∀ j, (B.c1Box j).Mem (a.1 j)
  c2 : ∀ j, (B.c2Box j).Mem (b.1 j)
  d1 : ∀ j, (B.d1Box j).Mem (a.2 j)
  d2 : ∀ j, (B.d2Box j).Mem (b.2 j)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem abs_limit {a : RI} {x : ℝ} {n : ℕ} (hx : a.Mem x)
    (h : a.abs.hi ≤ n * scale) : |x| ≤ n := by
  apply (RI.abs_bound hx).trans
  rw [div_le_iff₀ scale_pos]
  exact_mod_cast h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem zero_mem : (RI.point 0).Mem 0 := by simpa using RI.mem_point 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem one_mem : (RI.point 1).Mem 1 := by simpa using RI.mem_point 1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def hBox := RI.rat 17 50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def bigHBox := RI.rat 27 50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def phBox := piBox.mul hBox
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem h_mem : hBox.Mem hDamp := by simpa [hBox, hDamp] using RI.mem_rat 17 50 (by decide)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem bigH_mem : bigHBox.Mem HDamp := by simpa [bigHBox, HDamp] using RI.mem_rat 27 50 (by decide)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem ph_mem : phBox.Mem ph := RI.mem_mul mem_piBox h_mem
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def searchSteps (z : ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if 100 * scale ≤ z then 0 else searchSteps (2*z) k + 1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
abbrev Six := Fin 6 → RI
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def quadCount (a : RI) : ℕ :=
  if a.hi ≤ 16*scale then 1 else if a.hi ≤ 32*scale then 2
  else if a.hi ≤ 64*scale then 4 else 8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem quadCount_bound {a : RI} {x : ℝ} (ha : a.Mem x) (hx : x ≤ 128) :
    0 < quadCount a ∧ x ≤ 16 * (quadCount a : ℝ) := by
  have lim (n : ℕ) (h : a.hi ≤ n * scale) : x ≤ n :=
    (RI.le_upper ha).trans ((div_le_iff₀ scale_pos).mpr (by exact_mod_cast h))
  unfold quadCount
  split
  · rename_i h
    simpa using lim 16 h
  split
  · rename_i h
    norm_num
    exact_mod_cast lim 32 h
  split
  · rename_i h
    norm_num
    exact_mod_cast lim 64 h
  · norm_num
    exact hx
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def quadNext (a e : RI) (n : ℕ) (q : RI) : RI :=
  (((RI.point 1).sub (e.divNat (2^n))).sub (a.mul q)).divNat n
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def quadAll6 (a e : RI) : Six :=
  let q0 := baseQuad (quadCount a) a
  let q1 := quadNext a e 1 q0
  let q2 := quadNext a e 2 q1
  let q3 := quadNext a e 3 q2
  let q4 := quadNext a e 4 q3
  let q5 := quadNext a e 5 q4
  ![q0, q1, q2, q3, q4, q5]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem quadAll6_eq (a : RI) (j : Fin 6) :
    quadAll6 a (expBox a.neg) j = quadBox (j.val+1) (quadCount a) a := by
  fin_cases j <;> rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def scaledPositiveAll6 : ℕ → RI → Six
  | 0, a => fun j => asymBox (a.imax (RI.point 100)) (j.val+1) 94
  | k+1, a =>
    let e := expBox a.neg
    let q := quadAll6 a e
    let f := scaledPositiveAll6 k (a.add a)
    fun j => (q j).add ((e.mul (f j)).divNat (2^j.val))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem scaledPositiveAll6_mem (steps : ℕ) {a : RI} {x : ℝ}
    (ha : a.Mem x) (hx : 0 < x) (hl : 100 ≤ 2^steps*x)
    (hu : steps = 0 ∨ 2^steps*x ≤ 200) (j : Fin 6) :
    (scaledPositiveAll6 steps a j).Mem (scaledExpInt (j.val+1) x) := by
  induction steps generalizing a x with
  | zero =>
    simp only [pow_zero, one_mul] at hl
    have hm := RI.mem_max ha (RI.mem_point 100)
    rw [Int.cast_ofNat, max_eq_left hl] at hm
    exact mem_asymBox hm (lt_of_lt_of_le (by decide +kernel : 0 < (RI.point 100).lo)
      (by simp only [RI.imax,RI.lo_ofI]; exact le_max_right _ _)) _ _
  | succ k ih =>
    have hu' := hu.resolve_left (Nat.succ_ne_zero k)
    rw [pow_succ, mul_assoc] at hu' hl
    have h₀ : x ≤ 128 := by
      have : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      nlinarith
    have hh := RI.mem_add ha ha
    rw [← two_mul] at hh
    have htail := ih hh (by positivity) hl (.inr hu')
    obtain ⟨hN,hm⟩ := quadCount_bound ha h₀
    have hq := mem_quadBox ha hx (Nat.succ_pos j.val) hN hm h₀
    have he := mem_expBox (RI.mem_neg ha) 10 (by rw [abs_neg, abs_of_pos hx]; norm_num; exact h₀)
    rw [scaledExpInt_doubling _ hx, scaledPositiveAll6]
    dsimp only
    rw [quadAll6_eq]
    apply RI.mem_add hq
    convert RI.mem_divNat (RI.mem_mul he htail) (by positivity : 0 < 2^j.val) using 1
    rw [show (1:ℤ) - ((j.val+1:ℕ):ℤ) = -(j.val:ℤ) by omega, zpow_neg,
      zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, mul_assoc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def scaledEndpointAll6 (steps : ℕ) (a : RI) : Six :=
  let k := searchSteps a.lo steps
  if a.hi = 0 then fun j => RI.rat 1 j.val
  else if 100 * scale ≤ 2^k * a.lo ∧ (k = 0 ∨ 2^k * a.hi ≤ 200 * scale) then
    scaledPositiveAll6 k a
  else fun _ => (RI.ofI (0) ( a.invPos.hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem scaledEndpointAll6_mem (steps : ℕ) {a : RI} {x : ℝ} (ha : a.Mem x)
    (hp : 0 < a.lo ∨ a = RI.point 0) (j : Fin 6) (hj : a = RI.point 0 → 0 < j.val) :
    (scaledEndpointAll6 steps a j).Mem (scaledExpInt (j.val+1) x) := by
  rcases hp with hp | rfl
  · have hx := RI.pos_of_lo_pos ha hp
    have hh : 0 < a.hi := hp.trans_le (by exact_mod_cast ha.1.trans ha.2)
    unfold scaledEndpointAll6
    rw [if_neg hh.ne']
    split
    · rename_i h
      apply scaledPositiveAll6_mem _ ha hx _ _ j
      · apply (mul_le_mul_iff_left₀ scale_pos).mp
        rw [mul_assoc, mul_comm x]
        exact (show 100 * (scale:ℝ) ≤ (2:ℝ)^(searchSteps a.lo steps) * a.lo by
          exact_mod_cast h.1).trans (mul_le_mul_of_nonneg_left ha.1 (by positivity))
      · rcases h.2 with h | h
        · exact .inl h
        right
        apply (mul_le_mul_iff_left₀ scale_pos).mp
        rw [mul_assoc, mul_comm x]
        exact (mul_le_mul_of_nonneg_left ha.2 (by positivity)).trans
          (show (2:ℝ)^(searchSteps a.lo steps) * a.hi ≤ 200 * (scale:ℝ) by exact_mod_cast h)
    · simp only [RI.Mem, RI.lo_ofI, RI.hi_ofI]
      refine ⟨?_, ?_⟩
      · simpa using mul_nonneg scale_pos.le (scaledExpInt_nonneg (j.val+1) x)
      · have hu := scaledExpInt_le (j.val+1) hx
        rw [one_div] at hu
        exact (mul_le_mul_of_nonneg_left hu scale_pos.le).trans (RI.mem_invPos ha hp).2
  · have hx : x = 0 := by
      have h := ha.1.antisymm ha.2
      simpa [RI.point, scale_pos.ne'] using h.symm
    rw [hx]
    have hn : 2 ≤ j.val+1 := Nat.succ_le_succ (hj rfl)
    exact mem_scaledExpIntBox_zero hn 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def singleEndpoint (n steps : ℕ) (z : ℤ) : RI :=
  let k := searchSteps z steps
  if z = 0 then scaledExpIntBox n 0 (RI.point 0)
  else if 100 * scale ≤ 2^k * z ∧ (k = 0 ∨ 2^k * z ≤ 200 * scale) then
    scaledExpIntBox n k (RI.singleton z)
  else (RI.ofI (0) ( (RI.singleton z).invPos.hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem singleEndpoint_mem {n : ℕ} (hn : 0 < n) (steps : ℕ) {z : ℤ}
    (hz : 0 ≤ z) (hz' : z = 0 → 2 ≤ n) :
    (singleEndpoint n steps z).Mem (scaledExpInt n (z / (scale:ℝ))) := by
  unfold singleEndpoint
  dsimp only
  split
  · rename_i h
    simpa [h] using mem_scaledExpIntBox_zero (hz' h) 0
  · rename_i h
    have hp : 0 < z := by omega
    have hzpos : 0 < (RI.singleton z).lo := by simpa [RI.singleton] using hp
    have hx := RI.pos_of_lo_pos (RI.mem_singleton z) hzpos
    split
    · rename_i h'
      apply mem_scaledExpIntBox hn _ (RI.mem_singleton z) hx
      · rw [← mul_div_assoc, le_div_iff₀ scale_pos]
        exact_mod_cast h'.1
      · rcases h'.2 with h₀ | h₀
        · exact Or.inl h₀
        right
        rw [← mul_div_assoc, div_le_iff₀ scale_pos]
        exact_mod_cast h₀
    · simp only [RI.Mem, RI.lo_ofI, RI.hi_ofI]
      refine ⟨?_, ?_⟩
      · simpa using mul_nonneg scale_pos.le (scaledExpInt_nonneg n (z / (scale:ℝ)))
      · have hu := scaledExpInt_le n hx
        rw [one_div] at hu
        exact (mul_le_mul_of_nonneg_left hu scale_pos.le).trans
          (RI.mem_invPos (RI.mem_singleton z) hzpos).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def scaledEndpoint (n steps : ℕ) (z : ℤ) : RI :=
  if h : 0 < n ∧ n ≤ 6 then
    scaledEndpointAll6 steps (RI.singleton z) ⟨n-1, by omega⟩
  else singleEndpoint n steps z
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem endpoint_mem {n : ℕ} (hn : 0 < n) (steps : ℕ) {z : ℤ}
    (hz : 0 ≤ z) (hz' : z = 0 → 2 ≤ n) :
    (scaledEndpoint n steps z).Mem (scaledExpInt n (z / (scale:ℝ))) := by
  unfold scaledEndpoint
  split
  · rename_i h
    have hp : 0 < (RI.singleton z).lo ∨ RI.singleton z = RI.point 0 := by
      rcases hz.eq_or_lt with he | he
      · subst z; right; rfl
      · exact .inl (by simpa [RI.singleton] using he)
    have hm := scaledEndpointAll6_mem steps (RI.mem_singleton z) hp
      ⟨n-1, by omega⟩ (fun he => by
        have he' := congrArg RI.lo he
        simp [RI.singleton, RI.point] at he'
        dsimp only
        exact Nat.sub_pos_of_lt (hz' he'))
    simpa only [Nat.sub_add_cancel hn] using hm
  · exact singleEndpoint_mem hn steps hz hz'
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def scaledRange (n steps : ℕ) (x : RI) : RI :=
  (RI.ofI ((scaledEndpoint n steps x.hi).lo) ( (scaledEndpoint n steps x.lo).hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem scaledRange_mem {n : ℕ} (hn : 0 < n) (steps : ℕ) {x : RI} {t : ℝ}
    (ht : x.Mem t) (hx : 0 ≤ x.lo) (hx' : x.lo = 0 → 2 ≤ n) :
    (scaledRange n steps x).Mem (scaledExpInt n t) := by
  have hle : x.lo ≤ x.hi := by exact_mod_cast ht.1.trans ht.2
  have hl := endpoint_mem hn steps hx hx'
  have hr := endpoint_mem hn steps (hx.trans hle) (fun h => hx' (by omega))
  rcases hx.eq_or_lt with h | h
  · have hp : 0 ≤ (x.lo:ℝ)/scale := div_nonneg (by exact_mod_cast hx) scale_pos.le
    have hq := hp.trans (RI.lower_le ht)
    have ha := scaledExpInt_antitone_zero (hx' h.symm)
    simp only [scaledRange, RI.Mem, RI.lo_ofI, RI.hi_ofI]
    exact ⟨hr.1.trans (mul_le_mul_of_nonneg_left
      (ha hq (hq.trans (RI.le_upper ht)) (RI.le_upper ht)) scale_pos.le),
      (mul_le_mul_of_nonneg_left (ha hp hq (RI.lower_le ht)) scale_pos.le).trans hl.2⟩
  · exact scaledExpInt_endpoint_bound ht h hl hr
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def vsBox (x : RI) : ℕ → RI
  | 0 => x.invPos
  | n+1 => ((RI.point 1).add ((RI.point (n+1)).mul (vsBox x n))).mul x.invPos
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem vsBox_mem {x : RI} {t : ℝ} (ht : x.Mem t) (hx : 0 < x.lo) (n : ℕ) :
    (vsBox x n).Mem (vs n t) := by
  induction n with
  | zero => exact RI.mem_invPos ht hx
  | succ n ih =>
    rw [vs, div_eq_mul_inv]
    have hk : (RI.point (n+1)).Mem ((n+1:ℕ):ℝ) := by
      simpa using RI.mem_point ((n:ℤ)+1)
    exact RI.mem_mul (RI.mem_add one_mem (RI.mem_mul hk ih)) (RI.mem_invPos ht hx)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def mixBox (p q : RI) := (CposBox.mul p).sub (CnegBox.mul q)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem mix_mem (par : Params) {p q : RI} {x y : ℝ} (hp : p.Mem x) (hq : q.Mem y) :
    (mixBox p q).Mem (par.p*x - par.q*y) :=
  RI.mem_sub (RI.mem_mul par.hp hp) (RI.mem_mul par.hq hq)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def vMixBox (s : RI) (i : ℕ) :=
  let x := cScaleBox.mul s
  mixBox (vsBox x (5+i)) (vsBox x (2+i))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def wMixBox (steps : ℕ) (s : RI) (i : ℕ) :=
  let x := cScaleBox.mul s
  mixBox (scaledRange (6-i) steps x) (scaledRange (3-i) steps x)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def shortBox (s : RI) (u : ℕ → RI) (i : ℕ) :=
  (expBox ((phBox.sub cScaleBox).mul s)).mul (u i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def shortDBox (s : RI) (u : ℕ → RI) (i : ℕ) :=
  (phBox.mul (shortBox s u i)).sub (cScaleBox.mul (shortBox s u (i+1)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
abbrev JetBox := RI × RI × RI
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def shortJetBox (s : RI) (u : ℕ → RI) : JetBox :=
  let e := expBox ((phBox.sub cScaleBox).mul s)
  let s0 := e.mul (u 0)
  let s1 := e.mul (u 1)
  let s2 := e.mul (u 2)
  let d0 := (phBox.mul s0).sub (cScaleBox.mul s1)
  let d1 := (phBox.mul s1).sub (cScaleBox.mul s2)
  (s0, d0, (phBox.mul d0).sub (cScaleBox.mul d1))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def evalVShortJetBox (s : RI) : JetBox := shortJetBox s (vMixBox s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def evalWShortJetBox (steps : ℕ) (s : RI) : JetBox := shortJetBox s (wMixBox steps s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def evalWShortDerivBox (steps : ℕ) (s : RI) : RI := shortDBox s (wMixBox steps s) 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def ShortJetMem (v : JetBox) (m : Moments) (s : ℝ) : Prop :=
  v.1.Mem (short m 0 s) ∧ v.2.1.Mem (shortD m 0 s) ∧ v.2.2.Mem (shortDD m s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem shortBox_mem {r : RI} {s : ℝ} {m : Moments} {u : ℕ → RI}
    (hs : r.Mem s) (hb : |s| ≤ 16) {i : ℕ} (hu : (u i).Mem (m i (cScale*s))) :
    (shortBox r u i).Mem (short m i s) := by
  apply RI.mem_mul _ hu
  apply mem_expBox (RI.mem_mul (RI.mem_sub ph_mem cScaleBox_mem) hs)
  rw [abs_mul]
  have h : |ph - cScale| ≤ (8:ℕ) :=
    abs_limit (RI.mem_sub ph_mem cScaleBox_mem) (by decide +kernel)
  exact (mul_le_mul h hb (abs_nonneg _) (by positivity)).trans (by norm_num)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem shortJet_mem {r : RI} {s : ℝ} {m : Moments} {u : ℕ → RI}
    (hs : r.Mem s) (hb : |s| ≤ 16) (hu : ∀ i ≤ 2, (u i).Mem (m i (cScale*s))) :
    ShortJetMem (shortJetBox r u) m s := by
  have h (i : ℕ) (hi : i ≤ 2) := shortBox_mem (m := m) (u := u) hs hb (hu i hi)
  have hd (i : ℕ) (hi : i ≤ 1) : (shortDBox r u i).Mem (shortD m i s) :=
    RI.mem_sub (RI.mem_mul ph_mem (h i (by omega)))
      (RI.mem_mul cScaleBox_mem (h (i+1) (by omega)))
  exact ⟨h 0 (by decide), hd 0 (by decide),
    RI.mem_sub (RI.mem_mul ph_mem (hd 0 (by decide)))
      (RI.mem_mul cScaleBox_mem (hd 1 (by decide)))⟩
end LJBoxCerts
end
section
open Filter Set MeasureTheory LJKernelIV
open scoped Topology ComplexConjugate
namespace LJBoxCerts
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem evalVShortJetBox_mem (par : Params) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : |s| ≤ 16) (hx : 0 < (cScaleBox.mul r).lo) :
    ShortJetMem (evalVShortJetBox r) (vMix par) s := by
  apply shortJet_mem hs hb
  intro i _
  have h := vsBox_mem (RI.mem_mul cScaleBox_mem hs) hx
  exact (mix_mem par) (h (5+i)) (h (2+i))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem evalWShortJetBox_mem (par : Params) (steps : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : |s| ≤ 16) (hx : 0 < (cScaleBox.mul r).lo) :
    ShortJetMem (evalWShortJetBox steps r) (wMix par) s := by
  apply shortJet_mem hs hb
  intro i hi
  have h (n : ℕ) (hn : 0 < n) := scaledRange_mem hn steps
    (RI.mem_mul cScaleBox_mem hs) hx.le (fun _ => by omega)
  exact (mix_mem par) (h (6-i) (by omega)) (h (3-i) (by omega))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def dampK (high : Bool) : ℝ := if high then HDamp else hDamp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def dampBox (high : Bool) := if high then bigHBox else hBox
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def tBox (j : Fin 16) := RI.rat j.val 18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def denBox (high : Bool) (j : Fin 16) := ((dampBox high).pow 2).add ((tBox j).pow 2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def xBox (high : Bool) (j : Fin 16) := (RI.rat 4 3).mul (denBox high j).invPos
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def rateBox (high out : Bool) (j : Fin 16) : CI :=
  let k := dampBox high
  let t := tBox j
  let ip := CI.imag.mul (.ofReal piBox)
  if out then
    let x := xBox high j
    ip.mul (((CI.ofReal t).neg.mul (.ofReal x)).add
      (CI.imag.mul (.ofReal ((k.mul x).sub hBox))))
  else (CI.ofReal (piBox.mul (hBox.sub k))).add (ip.mul (.ofReal t))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def factorBox (high out : Bool) (j : Fin 16) : CI :=
  if out then
    ((CI.ofReal (dampBox high)).add (CI.imag.mul (.ofReal (tBox j)))).mul
      (.ofReal (bGeomBox.mul (denBox high j)).invPos)
  else CI.point 1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem k_mem (high : Bool) : (dampBox high).Mem (dampK high) := by
  cases high
  · exact h_mem
  · exact bigH_mem
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem t_mem (j : Fin 16) : (tBox j).Mem (tFreq j) := by
  simpa [tBox, tFreq] using RI.mem_rat (j.val:ℤ) 18 (by decide)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem den_mem (high : Bool) (j : Fin 16) :
    (denBox high j).Mem (waveDen (dampK high) (tFreq j)) :=
  RI.mem_add (RI.mem_pow (k_mem high) 2) (RI.mem_pow (t_mem j) 2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem den_pos : ∀ high j, 0 < (denBox high j).lo ∧
    0 < (bGeomBox.mul (denBox high j)).lo := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem rateBox_mem (high out : Bool) (j : Fin 16) :
    (rateBox high out j).Mem (rate (dampK high) out (tFreq j)) := by
  have hx : (xBox high j).Mem (Xwave (dampK high) (tFreq j)) := by
    rw [Xwave, div_eq_mul_inv (4/3:ℝ)]
    exact RI.mem_mul (by simpa using RI.mem_rat 4 3 (by decide))
      (RI.mem_invPos (den_mem _ _) (den_pos high j).1)
  have hip := CI.mem_mul CI.mem_imag (CI.mem_ofReal mem_piBox)
  cases out
  · exact CI.mem_add (CI.mem_ofReal (RI.mem_mul mem_piBox (RI.mem_sub h_mem (k_mem high))))
      (CI.mem_mul hip (CI.mem_ofReal (t_mem j)))
  · exact CI.mem_mul hip (CI.mem_add
      (CI.mem_mul (CI.mem_neg (CI.mem_ofReal (t_mem j))) (CI.mem_ofReal hx))
      (CI.mem_mul CI.mem_imag (CI.mem_ofReal (RI.mem_sub (RI.mem_mul (k_mem high) hx) h_mem))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem factorBox_mem (high out : Bool) (j : Fin 16) :
    (factorBox high out j).Mem (factor (dampK high) out (tFreq j)) := by
  cases out
  · simpa [factorBox, factor] using CI.mem_point 1
  · simp only [factor, ite_true, lambda, div_eq_mul_inv, ← Complex.ofReal_inv]
    exact CI.mem_mul (CI.mem_add (CI.mem_ofReal (k_mem high))
      (CI.mem_mul CI.mem_imag (CI.mem_ofReal (t_mem j))))
      (CI.mem_ofReal (RI.mem_invPos (RI.mem_mul bGeomBox_mem (den_mem high j))
        (den_pos high j).2))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def cisReduced (x : RI) : CI :=
  let q := (x.lo + x.hi + 2*piBox.lo) / (4*piBox.lo)
  if (reduced x q).abs.hi ≤ 4 * scale then cisBox x q
  else ⟨(RI.ofI (-scale) ( scale)), (RI.ofI (-scale) ( scale))⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem cisReduced_mem {x : RI} {t : ℝ} (ht : x.Mem t) :
    (cisReduced x).Mem (Complex.exp (Complex.I * t)) := by
  unfold cisReduced
  dsimp only
  split
  · rename_i h
    apply mem_cisBox ht
    have hh (q : ℤ) : (reduced x q).Mem (t - 2*q*Real.pi) := by
      simpa [reduced] using RI.mem_sub ht (RI.mem_mul (RI.mem_point (2*q)) mem_piBox)
    exact_mod_cast abs_limit (n := 4) (hh _) h
  · have hu {z : ℝ} (hz : |z| ≤ 1) : (RI.ofI (-scale) scale).Mem z := by
      have ha := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 scale_pos.le
      have hb := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 scale_pos.le
      simpa [RI.Mem] using And.intro ha hb
    rw [mul_comm Complex.I]
    exact ⟨hu (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.abs_cos_le_one _),
      hu (by rw [Complex.exp_ofReal_mul_I_im]; exact Real.abs_sin_le_one _)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem rate_limit : ∀ high out j, (rateBox high out j).re.abs.hi ≤ 16 * scale := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def carrierBox (high out : Bool) (r : RI) (j : Fin 16) : CI :=
  let z := rateBox high out j
  (factorBox high out j).mul
    ((CI.ofReal (expBox (z.re.mul r) 11)).mul (cisReduced (z.im.mul r)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem carrierBox_mem (high out : Bool) (j : Fin 16) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (carrierBox high out r j).Mem (carrier (dampK high) out s (tFreq j)) := by
  let z := rate (dampK high) out (tFreq j)
  have hz := rateBox_mem high out j
  have hr : |z.re| ≤ (16:ℕ) := abs_limit hz.1 (rate_limit high out j)
  have he : Complex.exp (z*s) =
      (Real.exp (z.re*s) : ℂ) * Complex.exp (Complex.I * ((z.im*s:ℝ):ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_mul,
      ← Complex.re_add_im z]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
    ring_nf
  unfold carrier
  rw [he]
  refine CI.mem_mul (factorBox_mem _ _ _) (CI.mem_mul
    (CI.mem_ofReal (mem_expBox (RI.mem_mul hz.1 hs) 11 ?_)) (cisReduced_mem (RI.mem_mul hz.2 hs)))
  rw [abs_mul]
  exact (mul_le_mul hr hb (abs_nonneg _) (by positivity)).trans (by norm_num)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
abbrev WaveTable := Bool → Bool → Fin 16 → CI
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def table16 (f : Fin 16 → CI) : Fin 16 → CI :=
  ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem table16_eq (f : Fin 16 → CI) : table16 f = f := by
  funext j
  fin_cases j <;> rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def carriers (r : RI) : WaveTable :=
  let a := table16 (carrierBox true false r)
  let b := table16 (carrierBox true true r)
  let c := table16 (carrierBox false false r)
  let d := table16 (carrierBox false true r)
  fun high out => if high then (if out then b else a) else (if out then d else c)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem carriers_eq (r : RI) (high out : Bool) :
    carriers r high out = carrierBox high out r := by
  cases high <;> cases out <;> exact table16_eq _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def ratePowers : ℕ → WaveTable
  | 0 => fun _ _ _ => CI.point 1
  | n+1 =>
    let prev := ratePowers n
    fun high out j => (prev high out j).mul (rateBox high out j)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem ratePowers_eq (n : ℕ) (high out : Bool) (j : Fin 16) :
    ratePowers n high out j = (rateBox high out j).pow n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ratePowers, CI.pow, ih]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def modeFrom (v : Fin 16 → CI) (high out : Bool) (p w : WaveTable) : RI :=
  RI.sum fun j => (((v j).mul (p high out j)).mul (w high out j)).re
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def modeBox (v : Fin 16 → CI) (high out : Bool) (n : ℕ) (r : RI) : RI :=
  modeFrom v high out (ratePowers n) (carriers r)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem modeBox_mem {v : Fin 16 → CI} {w : Fin 16 → ℂ}
    (hv : ∀ j, (v j).Mem (w j)) (high out : Bool) (n : ℕ) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (modeBox v high out n r).Mem (modeJet w (dampK high) out n s) := by
  simp only [modeBox, modeFrom, ratePowers_eq, carriers_eq]
  exact RI.mem_sum fun j => (CI.mem_mul
    (CI.mem_mul (hv j) (CI.mem_pow (rateBox_mem high out j) n))
    (carrierBox_mem high out j hs hb)).1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def atomicFrom (B : CollapsedCoeffsBox) (dual : Bool) (p w : WaveTable) :=
  let a := if dual then B.c2Box else B.c1Box
  let b := if dual then B.c1Box else B.c2Box
  let c := if dual then B.d2Box else B.d1Box
  let d := if dual then B.d1Box else B.d2Box
  ((modeFrom a true false p w).add (modeFrom b true true p w)).add
    ((modeFrom c false false p w).add (modeFrom d false true p w))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def atomicBox (B : CollapsedCoeffsBox) (dual : Bool) (n : ℕ) (r : RI) :=
  atomicFrom B dual (ratePowers n) (carriers r)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def atomic (a b : FiniteSpace) (dual : Bool) :=
  if dual then atomicH a b else atomicR a b
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem atomicBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (dual : Bool) (n : ℕ) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (atomicBox B dual n r).Mem (atomic a b dual n s) := by
  cases dual
  · exact RI.mem_add (RI.mem_add (modeBox_mem h.c1 true false n hs hb)
      (modeBox_mem h.c2 true true n hs hb))
      (RI.mem_add (modeBox_mem h.d1 false false n hs hb) (modeBox_mem h.d2 false true n hs hb))
  · exact RI.mem_add (RI.mem_add (modeBox_mem h.c2 true false n hs hb)
      (modeBox_mem h.c1 true true n hs hb))
      (RI.mem_add (modeBox_mem h.d2 false false n hs hb) (modeBox_mem h.d1 false true n hs hb))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def midpointInt (r : RI) := (r.lo + r.hi) / 2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def midpointBox (r : RI) := RI.singleton (midpointInt r)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
noncomputable def mid (r : RI) : ℝ := (midpointInt r : ℝ) / scale
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem mid_mem (r : RI) : (midpointBox r).Mem (mid r) := RI.mem_singleton _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem mid_in {r : RI} {s : ℝ} (hs : r.Mem s) : r.Mem (mid r) := by
  have hle : r.lo ≤ r.hi := by exact_mod_cast hs.1.trans hs.2
  apply RI.mem_of_subset (mid_mem r)
  · simp only [midpointBox, RI.singleton, RI.lo_ofI, midpointInt]
    omega
  · simp only [midpointBox, RI.singleton, RI.hi_ofI, midpointInt]
    omega
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem mem_segment {r : RI} {a b t : ℝ} (ha : r.Mem a) (hb : r.Mem b)
    (ht : t ∈ uIcc a b) : r.Mem t := by
  have h := uIcc_subset_Icc
    (show a ∈ Icc ((r.lo:ℝ)/scale) ((r.hi:ℝ)/scale) from ⟨RI.lower_le ha, RI.le_upper ha⟩)
    (show b ∈ Icc _ _ from ⟨RI.lower_le hb, RI.le_upper hb⟩) ht
  constructor
  · simpa [mul_comm] using (div_le_iff₀ scale_pos).mp h.1
  · simpa [mul_comm] using (le_div_iff₀ scale_pos).mp h.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem atomic_deriv (a b : FiniteSpace) (dual : Bool) (n : ℕ) (s : ℝ) :
    HasDerivAt (atomic a b dual n) (atomic a b dual (n+1) s) s := by
  cases dual
  · exact atomicJet_hasDerivAt a b n s
  · exact atomicJet_hasDerivAt b a n s
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem atomic_iter (a b : FiniteSpace) (dual : Bool) (n k : ℕ) :
    iteratedDeriv k (atomic a b dual n) = atomic a b dual (n+k) := by
  induction k with
  | zero => rw [iteratedDeriv_zero, Nat.add_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, ← Nat.add_assoc]
    exact funext fun s => (atomic_deriv a b dual (n+k) s).deriv
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem atomic_smooth (a b : FiniteSpace) (dual : Bool) (n k : ℕ) :
    ContDiff ℝ k (atomic a b dual n) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (atomic_deriv a b dual n s).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (atomic_deriv a b dual n s).differentiableAt, by simp, ?_⟩
    rw [show deriv (atomic a b dual n) = atomic a b dual (n+1) from
      funext fun s => (atomic_deriv a b dual n s).deriv]
    exact ih _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def taylorFrom (B : CollapsedCoeffsBox) (dual : Bool) (n degree : ℕ)
    (delta : RI) (center whole : WaveTable) : RI :=
  let term := fun i w =>
    ((atomicFrom B dual (ratePowers (n+i)) w).mul (delta.pow i)).divNat i.factorial
  (RI.rangeSum (fun i => term i center) (degree+1)).add (term (degree+1) whole)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def taylorBox (B : CollapsedCoeffsBox) (dual : Bool) (n degree : ℕ) (r : RI) : RI :=
  let m := midpointBox r
  taylorFrom B dual n degree (r.sub m) (carriers m) (carriers r)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem taylor_identity (a b : FiniteSpace) (dual : Bool) (n degree : ℕ)
    (s c : ℝ) : ∃ t ∈ uIcc c s, atomic a b dual n s =
      (∑ i ∈ Finset.range (degree+1), atomic a b dual (n+i) c * (s-c)^i / i.factorial) +
        atomic a b dual (n+(degree+1)) t * (s-c)^(degree+1) / (degree+1).factorial := by
  by_cases h : c = s
  · subst s
    refine ⟨c, left_mem_uIcc, ?_⟩
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
  have hc : ContDiffOn ℝ ((degree : WithTop ℕ∞)+1) (atomic a b dual n) (uIcc c s) := by
    simpa only [Nat.cast_succ] using (atomic_smooth a b dual n (degree+1)).contDiffOn
      (s := uIcc c s)
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h hc
  rw [atomic_iter, taylor_within_apply] at he
  refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
  rw [sub_eq_iff_eq_add.mp he, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
    (atomic_smooth a b dual n i).contDiffAt left_mem_uIcc, atomic_iter, smul_eq_mul]
  ring
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem taylorBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace} (h : B.Valid a b)
    (dual : Bool) (n degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : r.abs.hi ≤ 16*scale) :
    (taylorBox B dual n degree r).Mem (atomic a b dual n s) := by
  obtain ⟨t,ht,he⟩ := taylor_identity a b dual n degree s (mid r)
  have hlim (y : ℝ) (hy : r.Mem y) : |y| ≤ 16 := by
    exact_mod_cast abs_limit (n := 16) hy hb
  have hm := mid_in hs
  have hδ := RI.mem_sub hs (mid_mem r)
  have ht' := mem_segment hm hs ht
  rw [he]
  exact RI.mem_add (RI.mem_rangeSum (fun i => RI.mem_divNat
      (RI.mem_mul (atomicBox_mem h dual (n+i) (mid_mem r) (hlim _ hm))
        (RI.mem_pow hδ i)) (Nat.factorial_pos i)) (degree+1))
    (RI.mem_divNat (RI.mem_mul (atomicBox_mem h dual (n+(degree+1)) ht' (hlim _ ht'))
      (RI.mem_pow hδ (degree+1))) (Nat.factorial_pos _))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def evalAtomicJetBox (B : CollapsedCoeffsBox) (r : RI) (degree : ℕ := 6) : JetBox × JetBox :=
  let m := midpointBox r
  let center := carriers m
  let whole := carriers r
  let t := fun dual n => taylorFrom B dual n degree (r.sub m) center whole
  let jet := fun dual => (t dual 0, t dual 1, t dual 2)
  (jet false, jet true)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def AtomicJetMem (jet : JetBox) (f : ℕ → ℝ → ℝ) (s : ℝ) :=
  jet.1.Mem (f 0 s) ∧ jet.2.1.Mem (f 1 s) ∧ jet.2.2.Mem (f 2 s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem evalAtomicJetBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace} (h : B.Valid a b)
    {r : RI} {s : ℝ} (hs : r.Mem s) (hb : r.abs.hi ≤ 16*scale) (degree : ℕ := 6) :
    AtomicJetMem (evalAtomicJetBox B r degree).1 (atomicR a b) s ∧
    AtomicJetMem (evalAtomicJetBox B r degree).2 (atomicH a b) s :=
  ⟨⟨taylorBox_mem h false 0 degree hs hb, taylorBox_mem h false 1 degree hs hb,
      taylorBox_mem h false 2 degree hs hb⟩,
    ⟨taylorBox_mem h true 0 degree hs hb, taylorBox_mem h true 1 degree hs hb,
      taylorBox_mem h true 2 degree hs hb⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def ratBox (q : ℚ) := RI.rat q.num q.den
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def intervalBox (l u : ℚ) : RI := (RI.ofI ((ratBox l).lo) ( (ratBox u).hi))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem ratBox_mem (q : ℚ) : (ratBox q).Mem (q : ℝ) := by
  rw [Rat.cast_def]
  exact RI.mem_rat _ _ q.den_pos
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem intervalBox_mem {l u : ℚ} {s : ℝ} (h : s ∈ Icc (l:ℝ) (u:ℝ)) :
    (intervalBox l u).Mem s := by
  simp only [intervalBox, RI.Mem, RI.lo_ofI, RI.hi_ofI]
  exact ⟨(ratBox_mem l).1.trans (mul_le_mul_of_nonneg_left h.1 scale_pos.le),
    (mul_le_mul_of_nonneg_left h.2 scale_pos.le).trans (ratBox_mem u).2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem secant {f g : ℝ → ℝ} {x y : ℝ} (hne : x ≠ y)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt f (g t) t) :
    ∃ t ∈ uIoo x y, f y - f x = g t * (y-x) := by
  rcases hne.lt_or_gt with h | h
  · rw [uIcc_of_le h.le] at hd
    rw [uIoo_of_le h.le]
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    exact ⟨t, ht, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  · rw [uIcc_of_ge h.le] at hd
    rw [uIoo_comm, uIoo_of_le h.le]
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    refine ⟨t, ht, ?_⟩
    linear_combination (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem rolle {f g : ℝ → ℝ} {x y : ℝ} (hne : x ≠ y)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt f (g t) t) (he : f y = f x) :
    ∃ t ∈ uIcc x y, x ≠ t ∧ g t = 0 := by
  obtain ⟨t,ht,hh⟩ := secant hne hd
  refine ⟨t, Ioo_subset_Icc_self ht, ?_, ?_⟩
  · rintro rfl
    rcases hne.lt_or_gt with h | h
    · rw [uIoo_of_le h.le] at ht
      exact lt_irrefl _ ht.1
    · rw [uIoo_comm, uIoo_of_le h.le] at ht
      exact lt_irrefl _ ht.2
  · rw [he, sub_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (sub_ne_zero.mpr hne.symm)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem double_zero_taylor {f : ℝ → ℝ} {m s : ℝ} (hne : s ≠ m)
    (h0 : f m = 0) (h1 : deriv f m = 0)
    (hd : ∀ t ∈ uIcc m s, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t) :
    ∃ t ∈ uIcc m s, f s = deriv (deriv f) t * (s-m)^2 / 2 := by
  let g := fun x => (s-m)^2 * f x - f s * (x-m)^2
  let g' := fun x => (s-m)^2 * deriv f x - f s * (2*(x-m))
  let g'' := fun x => (s-m)^2 * deriv (deriv f) x - f s * 2
  have hg (t) (ht : t ∈ uIcc m s) : HasDerivAt g (g' t) t := by
    convert (((hd t ht).1.hasDerivAt.const_mul ((s-m)^2)).sub
      ((((hasDerivAt_id' t).sub_const m).pow 2).const_mul (f s))) using 1 <;> try rfl
    simp [g']
  have hg' (t) (ht : t ∈ uIcc m s) : HasDerivAt g' (g'' t) t := by
    convert (((hd t ht).2.hasDerivAt.const_mul ((s-m)^2)).sub
      ((((hasDerivAt_id' t).sub_const m).const_mul 2).const_mul (f s))) using 1 <;> try rfl
    simp [g'']
  obtain ⟨x,hx,hne',hz⟩ := rolle hne.symm hg (by simp [g, h0, mul_comm])
  obtain ⟨t,ht,_,he⟩ := rolle hne' (fun t ht => hg' t (uIcc_subset_uIcc_left hx ht))
    (by rw [hz]; simp [g', h1])
  refine ⟨t, uIcc_subset_uIcc_left hx ht, ?_⟩
  unfold g'' at he
  linarith only [he]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
abbrev ZeroJet (f : ℝ → ℝ) (m : ℝ) := f m = 0 ∧ deriv f m = 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def JetMem (v : JetBox) (f : ℝ → ℝ) (s : ℝ) :=
  v.1.Mem (f s) ∧ v.2.1.Mem (deriv f s) ∧ v.2.2.Mem (deriv (deriv f) s)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def slackFrom (B : CollapsedCoeffsBox) (degree : ℕ) (r : RI) (w : JetBox) :
    JetBox × JetBox :=
  let z := evalAtomicJetBox B r degree
  let v := evalVShortJetBox r
  ((v.1.sub z.1.1, v.2.1.sub z.1.2.1, v.2.2.sub z.1.2.2),
    (w.1.add z.2.1, w.2.1.add z.2.2.1, w.2.2.add z.2.2.2))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem slackFrom_mem (par : Params) {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hp : 0 < (cScaleBox.mul r).lo) (hb : r.abs.hi ≤ 16*scale)
    {w : JetBox} (hw : ShortJetMem w (wMix par) s) :
    JetMem (slackFrom B degree r w).1 ((JR_ref par) a b) s ∧
    JetMem (slackFrom B degree r w).2 ((JH_ref par) a b) s := by
  have ht : |s| ≤ 16 := by exact_mod_cast abs_limit (n := 16) hs hb
  have hs' := pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem hs) hp)
    cScale_pos.le
  obtain ⟨v0,v1,v2⟩ := (evalVShortJetBox_mem par) hs ht hp
  obtain ⟨w0,w1,w2⟩ := hw
  obtain ⟨⟨r0,r1,r2⟩,⟨d0,d1,d2⟩⟩ := evalAtomicJetBox_mem h hs hb degree
  unfold JetMem
  rw [(JR_ref_deriv2 par) a b hs', (JH_ref_deriv2 par) a b hs', (JR_ref_deriv par) a b hs',
    (JH_ref_deriv par) a b hs', (JR_ref_eq par), (JH_ref_eq par)]
  exact ⟨⟨RI.mem_sub v0 r0, RI.mem_sub v1 r1, RI.mem_sub v2 r2⟩,
    ⟨RI.mem_add w0 d0, RI.mem_add w1 d1, RI.mem_add w2 d2⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def evalSlackJetBox (B : CollapsedCoeffsBox) (steps degree : ℕ) (r : RI) : JetBox × JetBox :=
  slackFrom B degree r (evalWShortJetBox steps r)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem evalSlackJetBox_mem (par : Params) {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (steps degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hp : 0 < (cScaleBox.mul r).lo) (hb : r.abs.hi ≤ 16*scale) :
    JetMem (evalSlackJetBox B steps degree r).1 ((JR_ref par) a b) s ∧
    JetMem (evalSlackJetBox B steps degree r).2 ((JH_ref par) a b) s :=
  (slackFrom_mem par) h degree hs hp hb ((evalWShortJetBox_mem par) steps hs
    (by exact_mod_cast abs_limit (n := 16) hs hb) hp)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def nodeInside (m : ℕ) (r : RI) :=
  decide (r.lo ≤ scale * m ∧ scale * m ≤ r.hi)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem node_mem {m : ℕ} {r : RI} (h : nodeInside m r = true) : r.Mem m := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true h
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def farBox (r : RI) (v : JetBox) (center : RI) :=
  v.1.imax (center.add (v.2.1.mul (r.sub (midpointBox r))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem farBox_mem {r : RI} {v : JetBox} {center : RI} {s : ℝ} {f : ℝ → ℝ}
    (hs : r.Mem s) (hc : center.Mem (f (mid r)))
    (hv : ∀ t, r.Mem t → JetMem v f t) (hd : ∀ t, r.Mem t → DifferentiableAt ℝ f t) :
    (farBox r v center).Mem (f s) := by
  have hm := mid_in hs
  have hex : ∃ t, r.Mem t ∧ f s = f (mid r) + deriv f t * (s-mid r) := by
    by_cases he : mid r = s
    · exact ⟨s, hs, by simp [he]⟩
    obtain ⟨t,ht,hh⟩ := secant he (fun t ht => (hd t (mem_segment hm hs ht)).hasDerivAt)
    exact ⟨t, mem_segment hm hs (Ioo_subset_Icc_self ht), by linarith only [hh]⟩
  obtain ⟨t,ht,he⟩ := hex
  have h := RI.mem_add hc (RI.mem_mul (hv t ht).2.1 (RI.mem_sub hs (mid_mem r)))
  rw [← he] at h
  simpa only [farBox, max_self] using RI.mem_max (hv s hs).1 h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def checkSide (m : ℕ) (err : ℚ) (r : RI) (v : JetBox) (center : RI) : Bool :=
  if nodeInside m r then
    decide ((ratBox err).hi + (ratBox err).hi < v.2.2.lo)
  else
    decide (((ratBox err).mul ((r.sub (RI.point m)).pow 2)).hi < (farBox r v center).lo)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem checkSide_sound {m : ℕ} {err : ℚ} {r : RI} {v : JetBox} {center : RI}
    {f : ℝ → ℝ} (hc : checkSide m err r v center = true)
    (h0 : ZeroJet f m) (hm : center.Mem (f (mid r)))
    (hv : ∀ t, r.Mem t → JetMem v f t)
    (hd : ∀ t, r.Mem t → DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (err:ℝ) * (s-m)^2 < f s := by
  unfold checkSide at hc
  split at hc
  · rename_i hi
    have seg := fun t (ht : t ∈ uIcc (m:ℝ) s) => mem_segment (node_mem hi) hs ht
    obtain ⟨t,ht,he⟩ := double_zero_taylor hne h0.1 h0.2 (fun x hx => hd x (seg x hx))
    have hlt := RI.lt_of_hi_lt_lo (RI.mem_add (ratBox_mem err) (ratBox_mem err))
      (hv _ (seg t ht)).2.2 (by rw [RI.add_hi]; exact of_decide_eq_true hc)
    rw [he]
    linarith only [mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  · have hn : (RI.point m).Mem (m:ℝ) := by simpa using RI.mem_point (m:ℤ)
    exact RI.lt_of_hi_lt_lo (RI.mem_mul (ratBox_mem err) (RI.mem_pow (RI.mem_sub hs hn) 2))
      (farBox_mem hs hm hv (fun t ht => (hd t ht).1)) (of_decide_eq_true hc)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def admissible (r : RI) := decide (0 < (cScaleBox.mul r).lo ∧ r.abs.hi ≤ 16*scale)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def checkHalfCellOnce (B : CollapsedCoeffsBox) (steps m : ℕ) (errRat : ℚ) (r : RI)
    (degree : ℕ := 6) : Bool :=
  let v := evalSlackJetBox B steps degree r
  let c := evalSlackJetBox B steps 0 (midpointBox r)
  admissible r && admissible (midpointBox r) &&
    checkSide m errRat r v.1 c.1.1 && checkSide m errRat r v.2 c.2.1
end LJBoxCerts
end
section
open Filter Set MeasureTheory LJKernelIV
open scoped Topology ComplexConjugate
namespace LJBoxCerts
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem checkHalfCellOnce_sound (par : Params) {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellOnce B steps m errRat r degree = true)
    (hz : ZeroJet ((JR_ref par) a b) m ∧ ZeroJet ((JH_ref par) a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (errRat:ℝ) * (s-m)^2 < (JR_ref par) a b s ∧ (errRat:ℝ) * (s-m)^2 < (JH_ref par) a b s := by
  simp only [checkHalfCellOnce, Bool.and_eq_true, admissible, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hp,hb⟩,⟨hp',hb'⟩⟩,hr⟩,hh⟩ := hc
  have hpos (t : ℝ) (ht : r.Mem t) : 0 < t :=
    pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem ht) hp) cScale_pos.le
  have v (t : ℝ) (ht : r.Mem t) := (evalSlackJetBox_mem par) h steps degree ht hp hb
  have c := (evalSlackJetBox_mem par) h steps 0 (mid_mem r) hp' hb'
  exact ⟨checkSide_sound hr hz.1 c.1.1 (fun t ht => (v t ht).1)
      (fun t ht => ⟨((JR_ref_hasDerivAt par) a b (hpos t ht)).differentiableAt,
        ((JR_ref_deriv_hasDerivAt par) a b (hpos t ht)).differentiableAt⟩) hs hne,
    checkSide_sound hh hz.2 c.2.1 (fun t ht => (v t ht).2)
      (fun t ht => ⟨((JH_ref_hasDerivAt par) a b (hpos t ht)).differentiableAt,
        ((JH_ref_deriv_hasDerivAt par) a b (hpos t ht)).differentiableAt⟩) hs hne⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def checkHalfCellBox (B : CollapsedCoeffsBox) (steps m : ℕ) (errRat : ℚ) (r : RI)
    (degree : ℕ := 6) : Bool :=
  let check := fun x => checkHalfCellOnce B steps m errRat x degree
  admissible r && (check r || (!nodeInside m r &&
    check (RI.ofI (r.lo) ( midpointInt r)) && check (RI.ofI (midpointInt r) ( r.hi))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem checkHalfCellBox_sound (par : Params) {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellBox B steps m errRat r degree = true)
    (hz : ZeroJet ((JR_ref par) a b) m ∧ ZeroJet ((JH_ref par) a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (errRat:ℝ) * (s-m)^2 < (JR_ref par) a b s ∧ (errRat:ℝ) * (s-m)^2 < (JH_ref par) a b s := by
  simp only [checkHalfCellBox, Bool.and_eq_true, Bool.or_eq_true] at hc
  rcases hc.2 with hc | ⟨⟨_,hl⟩,hu⟩
  · exact (checkHalfCellOnce_sound par) h hc hz hs hne
  · rcases le_total ((scale:ℝ)*s) (midpointInt r : ℝ) with hs' | hs'
    · exact (checkHalfCellOnce_sound par) h hl hz (by simp only [RI.Mem, RI.lo_ofI, RI.hi_ofI]; exact ⟨hs.1,hs'⟩) hne
    · exact (checkHalfCellOnce_sound par) h hu hz (by simp only [RI.Mem, RI.lo_ofI, RI.hi_ofI]; exact ⟨hs',hs.2⟩) hne
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def collapsedBox : CollapsedCoeffsBox where
  c1Box := ![
   ⟨(RI.ofI (10649354550844968430033760220321558710652017731975) (10649354550844968430033760220321558838626362415977)),
    (RI.ofI (-46279801389636) (46279801390466))⟩,
   ⟨(RI.ofI (19923033678512832068299640597158856376546801273333) (19923033678512832068299640597158856605876080986936)),
    (RI.ofI (8355761499683753100230275974704615348535185021032) (8355761499683753100230275974704615562283211490883))⟩,
   ⟨(RI.ofI (15690030729067144209495227381119434431645626458744) (15690030729067144209495227381119434613893392501494)),
    (RI.ofI (14101828174264529641866688747558242045236642432019) (14101828174264529641866688747558242244669175611484))⟩,
   ⟨(RI.ofI (9525618383793751308317138149548180315261285292551) (9525618383793751308317138149548180461355165733147)),
    (RI.ofI (16719159910028720143986825279550105809665233701423) (16719159910028720143986825279550105975824047296878))⟩,
   ⟨(RI.ofI (2673460459245614180357430351605423487012445344667) (2673460459245614180357430351605423607589092240864)),
    (RI.ofI (16920776645391649552300723204029792369152720819217) (16920776645391649552300723204029792481160946600882))⟩,
   ⟨(RI.ofI (-2585967145273780138550481194880122710596490277605) (-2585967145273780138550481194880122625488644115452)),
    (RI.ofI (14559425256280610853487948535939695383782046977009) (14559425256280610853487948535939695464687071880867))⟩,
   ⟨(RI.ofI (-6645460473630221381367661924251337131893135918513) (-6645460473630221381367661924251337076838599851219)),
    (RI.ofI (10852994687925931888625547930230060396525473259872) (10852994687925931888625547930230060453723462733979))⟩,
   ⟨(RI.ofI (-8323993224027136418467530837448660290440803776109) (-8323993224027136418467530837448660247945773141622)),
    (RI.ofI (7303002621182162484921240381186734055432834048113) (7303002621182162484921240381186734089382652765353))⟩,
   ⟨(RI.ofI (-7716020564393665333070644902929295092520413195364) (-7716020564393665333070644902929295058929282185722)),
    (RI.ofI (3280902826398705820142924352800927508687023817592) (3280902826398705820142924352800927535040379318100))⟩,
   ⟨(RI.ofI (-5784079908996429949194233289767391141152838740934) (-5784079908996429949194233289767391120240797946492)),
    (RI.ofI (203895750043588026717490336946601219471595292812) (203895750043588026717490336946601244360893325925))⟩,
   ⟨(RI.ofI (-3871375806158513700805746197638118465624067593463) (-3871375806158513700805746197638118454367593121867)),
    (RI.ofI (-1503302252043492961737940838112765044296704423512) (-1503302252043492961737940838112765021823334232144))⟩,
   ⟨(RI.ofI (-1844625569584492831886008331355589131602085806964) (-1844625569584492831886008331355589114654301950727)),
    (RI.ofI (-1875288563211709894386004658159416015335369778423) (-1875288563211709894386004658159416000847557366801))⟩,
   ⟨(RI.ofI (-784392534313975325346008877033227655174569320588) (-784392534313975325346008877033227641810799957751)),
    (RI.ofI (-1228582599006581196669192581740397324557495385641) (-1228582599006581196669192581740397314305281121032))⟩,
   ⟨(RI.ofI (-473541017241542170519566207917092412214050002789) (-473541017241542170519566207917092402281245749150)),
    (RI.ofI (-575618209230886598821810447479595512141996155499) (-575618209230886598821810447479595504708056593046))⟩,
   ⟨(RI.ofI (-444268805293190086826317672498922007299601451261) (-444268805293190086826317672498922002986255909498)),
    (RI.ofI (152593701410958117221182327995395909244272070447) (152593701410958117221182327995395916178808302222))⟩,
   ⟨(RI.ofI (-24045028476) (24045029413)),
    (RI.ofI (490066596175615558570878602767295288644163934210) (490066596175615558570878602767295292419034591882))⟩]
  c2Box := ![
   ⟨(RI.ofI (-46628633285769963751409908167874686753183036920267) (-46628633285769963751409908167874686629669216352849)),
    (RI.ofI (-44049531027316) (44049531026583))⟩,
   ⟨(RI.ofI (-67394169628757598907957283441639569718966479980731) (-67394169628757598907957283441639569498095434501874)),
    (RI.ofI (-51929532975557555493616384357305199779671221476383) (-51929532975557555493616384357305199574381460099460))⟩,
   ⟨(RI.ofI (-38013899492267420521558212786486975783048433509217) (-38013899492267420521558212786486975608005052895771)),
    (RI.ofI (-61896364963213558829232008354663668677162571128628) (-61896364963213558829232008354663668484934436171867))⟩,
   ⟨(RI.ofI (-8114205943906686234140546770006493900928971799986) (-8114205943906686234140546770006493760337234254435)),
    (RI.ofI (-79385251124500130730630216885438490670747591387641) (-79385251124500130730630216885438490510090914726140))⟩,
   ⟨(RI.ofI (38663895885272448213451441784564938719764410711630) (38663895885272448213451441784564938836585680268944)),
    (RI.ofI (-63820651322199163863854320753043927834176736234202) (-63820651322199163863854320753043927725923887424082))⟩,
   ⟨(RI.ofI (48204614560451737033582523665125698198355576560784) (48204614560451737033582523665125698281183694351964)),
    (RI.ofI (-31091318588508899430439647766188820749668092971698) (-31091318588508899430439647766188820671042792954347))⟩,
   ⟨(RI.ofI (53484809484489787766824215260282690554230502931243) (53484809484489787766824215260282690608062052191023)),
    (RI.ofI (-16272032096555798402386348880699049380824281303372) (-16272032096555798402386348880699049324849281038798))⟩,
   ⟨(RI.ofI (58420294395207545352091391989589816436970732336790) (58420294395207545352091391989589816478890673112894)),
    (RI.ofI (13521625127089469788522759174043758867308606403307) (13521625127089469788522759174043758900683326260685))⟩,
   ⟨(RI.ofI (33073326003012835830468817503620821650946201847627) (33073326003012835830468817503620821684302472949911)),
    (RI.ofI (34949383309724721078567104997380781479284018264146) (34949383309724721078567104997380781505402512858266))⟩,
   ⟨(RI.ofI (14604784347689337406212020166691355021586398484142) (14604784347689337406212020166691355042415699617916)),
    (RI.ofI (36247165193740550102636672453243507913683460143902) (36247165193740550102636672453243507938490019760899))⟩,
   ⟨(RI.ofI (-1755929298438337210149113498834515218703864914616) (-1755929298438337210149113498834515207472897352337)),
    (RI.ofI (40158024741866712387890182048474406323040936376512) (40158024741866712387890182048474406345488805251052))⟩,
   ⟨(RI.ofI (-23164414299574313566343075416541179187914227067250) (-23164414299574313566343075416541179170974152953727)),
    (RI.ofI (24346366732119090488284303475044761212973119198795) (24346366732119090488284303475044761227453223472562))⟩,
   ⟨(RI.ofI (-19737229647978454227245689954318966812527828113003) (-19737229647978454227245689954318966799167317983745)),
    (RI.ofI (5374277975139518113486816198706905590544612515213) (5374277975139518113486816198706905600793566172051))⟩,
   ⟨(RI.ofI (-13409075210927926690350943774475511023283129064625) (-13409075210927926690350943774475511013352724696909)),
    (RI.ofI (-584472104033925815412867241743671677899142473231) (-584472104033925815412867241743671670467605391030))⟩,
   ⟨(RI.ofI (-8246395115951627633006639295663724883789119164629) (-8246395115951627633006639295663724879478053663213)),
    (RI.ofI (-6593901924532617977143952315767302360424781815639) (-6593901924532617977143952315767302353492526336585))⟩,
   ⟨(RI.ofI (-22909711296) (22909699401)),
    (RI.ofI (-5938125832363796519854661188949581493526486042869) (-5938125832363796519854661188949581489753885661545))⟩]
  d1Box := ![
   ⟨(RI.ofI (-2045003243031991246490669594808593583746043200271) (-2045003243031991246490669594808593581629005389995)),
    (RI.ofI (-1058520437780) (1058520438380))⟩,
   ⟨(RI.ofI (-511250810757997811622667398702148397677843391940) (-511250810757997811622667398702148393665918755922)),
    (RI.ofI (-2066195552501811194013660810738945408590493249705) (-2066195552501811194013660810738945404578564044330))⟩,
   ⟨(RI.ofI (-1022501621515995623245334797404296793049223953117) (-1022501621515995623245334797404296789638300340278)),
    (RI.ofI (-590341586429088912575331660211127260729614615639) (-590341586429088912575331660211127257318687464770))⟩,
   ⟨(RI.ofI (-681667747677330415496889864936197862194477099225) (-681667747677330415496889864936197859597205768915)),
    (RI.ofI (-2361366345716355650301326640844509037395241144076) (-2361366345716355650301326640844509034797967188624))⟩,
   ⟨(RI.ofI (1704169369193326038742224662340494651356735317816) (1704169369193326038742224662340494653122471838985)),
    (RI.ofI (-1771024759287266737725994980633381777955321517377) (-1771024759287266737725994980633381776189584736025))⟩,
   ⟨(RI.ofI (852084684596663019371112331170247325586346900508) (852084684596663019371112331170247326653256678841)),
    (RI.ofI (295170793214544456287665830105563628978620875097) (295170793214544456287665830105563630045530164535))⟩,
   ⟨(RI.ofI (681667747677330415496889864936197860611087573277) (681667747677330415496889864936197861180595290111)),
    (RI.ofI (-1180683172858177825150663320422254518333055785805) (-1180683172858177825150663320422254517763548386327))⟩,
   ⟨(RI.ofI (2045003243031991246490669594808593582554253594870) (2045003243031991246490669594808593582820795003553)),
    (RI.ofI (590341586429088912575331660211127258890880464413) (590341586429088912575331660211127259157421618356))⟩,
   ⟨(RI.ofI (-54230231034) (54230230127)),
    (RI.ofI (1180683172858177825150663320422254517994071922281) (1180683172858177825150663320422254518102532248624))⟩,
   ⟨(RI.ofI (511250810757997811622667398702148395652799249919) (511250810757997811622667398702148395690962900059)),
    (RI.ofI (295170793214544456287665830105563629492993726276) (295170793214544456287665830105563629531157314002))⟩,
   ⟨(RI.ofI (-5900935658) (5900937950)),
    (RI.ofI (1180683172858177825150663320422254518042401165308) (1180683172858177825150663320422254518054203005599))⟩,
   ⟨(RI.ofI (-1022501621515995623245334797404296791345563646545) (-1022501621515995623245334797404296791341960651061)),
    (RI.ofI (590341586429088912575331660211127259022349552355) (590341586429088912575331660211127259025952534872))⟩,
   ⟨(RI.ofI (-340833873838665207748444932468098930448690824087) (-340833873838665207748444932468098930447150609822)),
    (RI.ofI (-590341586429088912575331660211127259024921147746) (-590341586429088912575331660211127259023380937481))⟩,
   ⟨(RI.ofI (-170416936919332603874222466234049465224528331390) (-170416936919332603874222466234049465223392384398)),
    (RI.ofI (295170793214544456287665830105563629511507548779) (295170793214544456287665830105563629512643494865))⟩,
   ⟨(RI.ofI (-340833873838665207748444932468098930448459658631) (-340833873838665207748444932468098930447381775944)),
    (RI.ofI (-590341586429088912575331660211127259024689983972) (-590341586429088912575331660211127259023612101367))⟩,
   ⟨(RI.ofI (340833873838665207748444932468098930447384507479) (340833873838665207748444932468098930448456925788)),
    (RI.ofI (-536209515) (536208838))⟩]
  d2Box := ![
   ⟨(RI.ofI (2045003243031991246490669594808593581629005389994) (2045003243031991246490669594808593583746043200270)),
    (RI.ofI (-1058520438379) (1058520437781))⟩,
   ⟨(RI.ofI (511250810757997811622667398702148393665918755921) (511250810757997811622667398702148397677843391939)),
    (RI.ofI (2066195552501811194013660810738945404578564044331) (2066195552501811194013660810738945408590493249706))⟩,
   ⟨(RI.ofI (1022501621515995623245334797404296789638300340277) (1022501621515995623245334797404296793049223953116)),
    (RI.ofI (590341586429088912575331660211127257318687464771) (590341586429088912575331660211127260729614615640))⟩,
   ⟨(RI.ofI (681667747677330415496889864936197859597205768914) (681667747677330415496889864936197862194477099224)),
    (RI.ofI (2361366345716355650301326640844509034797967188625) (2361366345716355650301326640844509037395241144077))⟩,
   ⟨(RI.ofI (-1704169369193326038742224662340494653122471838986) (-1704169369193326038742224662340494651356735317817)),
    (RI.ofI (1771024759287266737725994980633381776189584736026) (1771024759287266737725994980633381777955321517378))⟩,
   ⟨(RI.ofI (-852084684596663019371112331170247326653256678842) (-852084684596663019371112331170247325586346900509)),
    (RI.ofI (-295170793214544456287665830105563630045530164534) (-295170793214544456287665830105563628978620875096))⟩,
   ⟨(RI.ofI (-681667747677330415496889864936197861180595290112) (-681667747677330415496889864936197860611087573278)),
    (RI.ofI (1180683172858177825150663320422254517763548386328) (1180683172858177825150663320422254518333055785806))⟩,
   ⟨(RI.ofI (-2045003243031991246490669594808593582820795003554) (-2045003243031991246490669594808593582554253594871)),
    (RI.ofI (-590341586429088912575331660211127259157421618355) (-590341586429088912575331660211127258890880464412))⟩,
   ⟨(RI.ofI (-54230230128) (54230231033)),
    (RI.ofI (-1180683172858177825150663320422254518102532248623) (-1180683172858177825150663320422254517994071922280))⟩,
   ⟨(RI.ofI (-511250810757997811622667398702148395690962900060) (-511250810757997811622667398702148395652799249920)),
    (RI.ofI (-295170793214544456287665830105563629531157314001) (-295170793214544456287665830105563629492993726275))⟩,
   ⟨(RI.ofI (-5900937951) (5900935657)),
    (RI.ofI (-1180683172858177825150663320422254518054203005598) (-1180683172858177825150663320422254518042401165307))⟩,
   ⟨(RI.ofI (1022501621515995623245334797404296791341960651060) (1022501621515995623245334797404296791345563646544)),
    (RI.ofI (-590341586429088912575331660211127259025952534871) (-590341586429088912575331660211127259022349552354))⟩,
   ⟨(RI.ofI (340833873838665207748444932468098930447150609821) (340833873838665207748444932468098930448690824086)),
    (RI.ofI (590341586429088912575331660211127259023380937482) (590341586429088912575331660211127259024921147747))⟩,
   ⟨(RI.ofI (170416936919332603874222466234049465223392384397) (170416936919332603874222466234049465224528331389)),
    (RI.ofI (-295170793214544456287665830105563629512643494864) (-295170793214544456287665830105563629511507548778))⟩,
   ⟨(RI.ofI (340833873838665207748444932468098930447381775943) (340833873838665207748444932468098930448459658630)),
    (RI.ofI (590341586429088912575331660211127259023612101368) (590341586429088912575331660211127259024689983973))⟩,
   ⟨(RI.ofI (-340833873838665207748444932468098930448456925789) (-340833873838665207748444932468098930447384507480)),
    (RI.ofI (-536208837) (536209516))⟩]
end LJBoxCerts
end
open LJKernelIV Set
namespace LJBoxCerts
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
def Covers (m : ℕ) (e l r : ℚ) : Prop := ∀ s ∈ Icc (l:ℝ) (r:ℝ),
  ∃ v : RI, checkHalfCellBox collapsedBox 16 m e v 6 = true ∧ v.Mem s
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem oneCover {m : ℕ} {e l r : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 m e (intervalBox l r) 6 = true) :
    Covers m e l r :=
  fun _ hs => ⟨_, hc, intervalBox_mem hs⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem joinCover {m : ℕ} {e l t r : ℚ}
    (ha : Covers m e l t) (hb : Covers m e t r) : Covers m e l r := by
  intro s hs
  rcases le_total s (t:ℝ) with h | h
  · exact ha s ⟨hs.1,h⟩
  · exact hb s ⟨h,hs.2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem covered_bound {m : ℕ} {e l r : ℚ} (hc : Covers m e l r)
    {s : ℝ} (hs : s ∈ Icc (l:ℝ) (r:ℝ))
    (he : (let t := min (m:ℝ) s; if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000) ≤ (e:ℝ)) :
    let t := min (m:ℝ) s
    let e : ℝ := if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000
    ∀ J ∈ Classical.choose OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family,
      ((J.1 m = 0 ∧ deriv J.1 m = 0) ∧ (J.2 m = 0 ∧ deriv J.2 m = 0)) →
      s ≠ m → e * (s-m)^2 < J.1 s ∧ e * (s-m)^2 < J.2 s := by
  intro t err J hJ hz hn
  obtain ⟨v,hv,hm⟩ := hc s hs
  obtain ⟨p,q,a,b,c,d,hp,hq,ha,hb,hc,hd,rfl⟩ :=
    (Classical.choose_spec OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family J).mp hJ
  have h : collapsedBox.Valid (a,c) (b,d) := by
    constructor
    · intro j; have hj := ha j; fin_cases j <;> exact hj
    · intro j; have hj := hb j; fin_cases j <;> exact hj
    · intro j; have hj := hc j; fin_cases j <;> exact hj
    · intro j; have hj := hd j; fin_cases j <;> exact hj
  let w : Params := ⟨p,q,hp,hq⟩
  have H := checkHalfCellBox_sound w h hv hz hm hn
  have hle := mul_le_mul_of_nonneg_right he (sq_nonneg (s-m))
  exact ⟨hle.trans_lt H.1, hle.trans_lt H.2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test202 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (913/80) (1721/150)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c202 : Covers 12 (14/10000) (913/80) (1721/150) := oneCover test202
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test203 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (1721/150) (13841/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c203 : Covers 12 (14/10000) (1721/150) (13841/1200) := oneCover test203
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test204 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13841/1200) (2319/200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c204 : Covers 12 (14/10000) (13841/1200) (2319/200) := oneCover test204
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test205 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (2319/200) (13987/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c205 : Covers 12 (14/10000) (2319/200) (13987/1200) := oneCover test205
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test206 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13987/1200) (703/60)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c206 : Covers 12 (14/10000) (13987/1200) (703/60) := oneCover test206
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test207 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (703/60) (4711/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c207 : Covers 12 (14/10000) (703/60) (4711/400) := oneCover test207
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test208 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (4711/400) (7103/600)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c208 : Covers 12 (14/10000) (4711/400) (7103/600) := oneCover test208
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test209 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (7103/600) (14279/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c209 : Covers 12 (14/10000) (7103/600) (14279/1200) := oneCover test209
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test210 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (14279/1200) (28631/2400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c210 : Covers 12 (14/10000) (14279/1200) (28631/2400) := oneCover test210
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test211 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (28631/2400) (299/25)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c211 : Covers 12 (14/10000) (28631/2400) (299/25) := oneCover test211
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test212 : checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (299/25) 12) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c212 : Covers 12 (14/10000) (299/25) 12 := oneCover test212
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test213 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox 12 (301/25)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c213 : Covers 12 (18/1000000) 12 (301/25) := oneCover test213
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test214 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (301/25) (4839/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c214 : Covers 12 (18/1000000) (301/25) (4839/400) := oneCover test214
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test215 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4839/400) (2431/200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c215 : Covers 12 (18/1000000) (4839/400) (2431/200) := oneCover test215
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test216 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (2431/200) (977/80)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c216 : Covers 12 (18/1000000) (2431/200) (977/80) := oneCover test216
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test217 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (977/80) (1227/100)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c217 : Covers 12 (18/1000000) (977/80) (1227/100) := oneCover test217
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test218 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (1227/100) (4931/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c218 : Covers 12 (18/1000000) (1227/100) (4931/400) := oneCover test218
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test219 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4931/400) (2477/200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c219 : Covers 12 (18/1000000) (4931/400) (2477/200) := oneCover test219
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test220 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (2477/200) (4977/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c220 : Covers 12 (18/1000000) (2477/200) (4977/400) := oneCover test220
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test221 : checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4977/400) (25/2)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c221 : Covers 12 (18/1000000) (4977/400) (25/2) := oneCover test221
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test222 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (25/2) (5023/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c222 : Covers 13 (18/1000000) (25/2) (5023/400) := oneCover test222
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test223 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5023/400) (2523/200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c223 : Covers 13 (18/1000000) (5023/400) (2523/200) := oneCover test223
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test224 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2523/200) (5069/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c224 : Covers 13 (18/1000000) (2523/200) (5069/400) := oneCover test224
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test225 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5069/400) (1273/100)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c225 : Covers 13 (18/1000000) (5069/400) (1273/100) := oneCover test225
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test226 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1273/100) (1023/80)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c226 : Covers 13 (18/1000000) (1273/100) (1023/80) := oneCover test226
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test227 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1023/80) (2569/200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c227 : Covers 13 (18/1000000) (1023/80) (2569/200) := oneCover test227
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test228 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2569/200) (5161/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c228 : Covers 13 (18/1000000) (2569/200) (5161/400) := oneCover test228
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test229 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5161/400) (324/25)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c229 : Covers 13 (18/1000000) (5161/400) (324/25) := oneCover test229
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test230 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (324/25) 13) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c230 : Covers 13 (18/1000000) (324/25) 13 := oneCover test230
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test231 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox 13 (326/25)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c231 : Covers 13 (18/1000000) 13 (326/25) := oneCover test231
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test232 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (326/25) (31369/2400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c232 : Covers 13 (18/1000000) (326/25) (31369/2400) := oneCover test232
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test233 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (31369/2400) (15721/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c233 : Covers 13 (18/1000000) (31369/2400) (15721/1200) := oneCover test233
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test234 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (15721/1200) (7897/600)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c234 : Covers 13 (18/1000000) (15721/1200) (7897/600) := oneCover test234
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test235 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (7897/600) (5289/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c235 : Covers 13 (18/1000000) (7897/600) (5289/400) := oneCover test235
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test236 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5289/400) (797/60)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c236 : Covers 13 (18/1000000) (5289/400) (797/60) := oneCover test236
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test237 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (797/60) (16013/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c237 : Covers 13 (18/1000000) (797/60) (16013/1200) := oneCover test237
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test238 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16013/1200) (2681/200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c238 : Covers 13 (18/1000000) (16013/1200) (2681/200) := oneCover test238
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test239 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2681/200) (16159/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c239 : Covers 13 (18/1000000) (2681/200) (16159/1200) := oneCover test239
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test240 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16159/1200) (2029/150)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c240 : Covers 13 (18/1000000) (16159/1200) (2029/150) := oneCover test240
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test241 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2029/150) (1087/80)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c241 : Covers 13 (18/1000000) (2029/150) (1087/80) := oneCover test241
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test242 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1087/80) (8189/600)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c242 : Covers 13 (18/1000000) (1087/80) (8189/600) := oneCover test242
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test243 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (8189/600) (16451/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c243 : Covers 13 (18/1000000) (8189/600) (16451/1200) := oneCover test243
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test244 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16451/1200) (1377/100)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c244 : Covers 13 (18/1000000) (16451/1200) (1377/100) := oneCover test244
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test245 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1377/100) (16597/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c245 : Covers 13 (18/1000000) (1377/100) (16597/1200) := oneCover test245
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test246 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16597/1200) (1667/120)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c246 : Covers 13 (18/1000000) (16597/1200) (1667/120) := oneCover test246
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test247 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1667/120) (5581/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c247 : Covers 13 (18/1000000) (1667/120) (5581/400) := oneCover test247
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test248 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5581/400) (1051/75)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c248 : Covers 13 (18/1000000) (5581/400) (1051/75) := oneCover test248
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test249 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1051/75) (16889/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c249 : Covers 13 (18/1000000) (1051/75) (16889/1200) := oneCover test249
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test250 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16889/1200) (2827/200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c250 : Covers 13 (18/1000000) (16889/1200) (2827/200) := oneCover test250
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test251 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2827/200) (3407/240)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c251 : Covers 13 (18/1000000) (2827/200) (3407/240) := oneCover test251
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test252 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (3407/240) (4277/300)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c252 : Covers 13 (18/1000000) (3407/240) (4277/300) := oneCover test252
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test253 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (4277/300) (5727/400)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c253 : Covers 13 (18/1000000) (4277/300) (5727/400) := oneCover test253
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test254 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5727/400) (8627/600)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c254 : Covers 13 (18/1000000) (5727/400) (8627/600) := oneCover test254
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test255 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (8627/600) (17327/1200)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c255 : Covers 13 (18/1000000) (8627/600) (17327/1200) := oneCover test255
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem test256 : checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (17327/1200) (29/2)) 6 = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem c256 : Covers 13 (18/1000000) (17327/1200) (29/2) := oneCover test256
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem segment0 : ∀ s ∈ Set.Icc ((913/80) : ℝ) 12, ∃ i : Fin 10,
    let m : ℝ := ((![1,3,4,7,9,12,13,16,19,21] : Fin 10 → ℕ) i : ℕ)
    let t := min (m:ℝ) s
    let e : ℝ := if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000
    ∀ J ∈ Classical.choose OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family,
      ((J.1 m = 0 ∧ deriv J.1 m = 0) ∧ (J.2 m = 0 ∧ deriv J.2 m = 0)) →
      s ≠ m → e * (s-m)^2 < J.1 s ∧ e * (s-m)^2 < J.2 s := by
  intro s hs
  have h : Covers 12 (14/10000) (913/80) 12 := (joinCover (joinCover (joinCover c202 c203) (joinCover c204 (joinCover c205 c206))) (joinCover (joinCover c207 (joinCover c208 c209)) (joinCover c210 (joinCover c211 c212))))
  refine ⟨5, covered_bound h (s := s) ?_ ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using hs
  · have hlo : ((913/80):ℝ) ≤ s := hs.1
    have hmin : (2:ℝ) ≤ min (12:ℝ) s := le_min (by norm_num) (by linarith)
    clear h hs
    simp only [Nat.cast_ofNat, Nat.cast_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    split_ifs <;> norm_num <;> linarith
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem segment1 : ∀ s ∈ Set.Icc (12 : ℝ) (25/2), ∃ i : Fin 10,
    let m : ℝ := ((![1,3,4,7,9,12,13,16,19,21] : Fin 10 → ℕ) i : ℕ)
    let t := min (m:ℝ) s
    let e : ℝ := if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000
    ∀ J ∈ Classical.choose OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family,
      ((J.1 m = 0 ∧ deriv J.1 m = 0) ∧ (J.2 m = 0 ∧ deriv J.2 m = 0)) →
      s ≠ m → e * (s-m)^2 < J.1 s ∧ e * (s-m)^2 < J.2 s := by
  intro s hs
  have h : Covers 12 (18/1000000) 12 (25/2) := (joinCover (joinCover (joinCover c213 c214) (joinCover c215 c216)) (joinCover (joinCover c217 c218) (joinCover c219 (joinCover c220 c221))))
  refine ⟨5, covered_bound h (s := s) ?_ ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using hs
  · have hlo : (12:ℝ) ≤ s := hs.1
    have hmin : (12:ℝ) ≤ min (12:ℝ) s := le_min (by norm_num) (by linarith)
    clear h hs
    simp only [Nat.cast_ofNat, Nat.cast_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    split_ifs <;> norm_num <;> linarith
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem segment2 : ∀ s ∈ Set.Icc ((25/2) : ℝ) (29/2), ∃ i : Fin 10,
    let m : ℝ := ((![1,3,4,7,9,12,13,16,19,21] : Fin 10 → ℕ) i : ℕ)
    let t := min (m:ℝ) s
    let e : ℝ := if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000
    ∀ J ∈ Classical.choose OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family,
      ((J.1 m = 0 ∧ deriv J.1 m = 0) ∧ (J.2 m = 0 ∧ deriv J.2 m = 0)) →
      s ≠ m → e * (s-m)^2 < J.1 s ∧ e * (s-m)^2 < J.2 s := by
  intro s hs
  have h : Covers 13 (18/1000000) (25/2) (29/2) := (joinCover (joinCover (joinCover (joinCover (joinCover c222 c223) (joinCover c224 c225)) (joinCover (joinCover c226 c227) (joinCover c228 c229))) (joinCover (joinCover (joinCover c230 c231) (joinCover c232 c233)) (joinCover (joinCover c234 c235) (joinCover c236 (joinCover c237 c238))))) (joinCover (joinCover (joinCover (joinCover c239 c240) (joinCover c241 c242)) (joinCover (joinCover c243 c244) (joinCover c245 (joinCover c246 c247)))) (joinCover (joinCover (joinCover c248 c249) (joinCover c250 c251)) (joinCover (joinCover c252 c253) (joinCover c254 (joinCover c255 c256))))))
  refine ⟨6, covered_bound h (s := s) ?_ ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using hs
  · have hlo : ((25/2):ℝ) ≤ s := hs.1
    have hmin : (12:ℝ) ≤ min (13:ℝ) s := le_min (by norm_num) (by linarith)
    clear h hs
    simp only [Nat.cast_ofNat, Nat.cast_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    split_ifs <;> norm_num <;> linarith
end LJBoxCerts
open LJBoxCerts
set_option maxRecDepth 65536 in
set_option maxHeartbeats 512000000 in
theorem OMA.solution : OMA.R_lennard_jones_plane_ground_state_triangular_R2_H4_R1.H3 := by
    intro s hs
    rcases le_total s 12 with h0 | h0
    · exact segment0 s ⟨hs.1,h0⟩
    rcases le_total s (25/2) with h1 | h1
    · exact segment1 s ⟨h0,h1⟩
    exact segment2 s ⟨h1,hs.2⟩

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
