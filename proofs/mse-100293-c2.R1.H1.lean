import OMAReductions.R_mse_100293_c2_R1

-- Step mse-100293-c2.R1.H1
-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6033ae6a187ed782217bde2043619c60083a1b9b/reductions/mse-100293-c2.R1.lean
-- Parent reduction by @minimumnz, original formalization credited to @Genbox.
-- Apache-2.0.

/-!
# A full period lattice for a translational tile in the integer plane

This is a known theorem of Bhattacharya, https://arxiv.org/abs/1602.05738.
The proof uses the dilation, directional averaging and finite difference
methods of Greenfeld and Tao, https://arxiv.org/abs/2010.03254.

Here we minimize the number of occupied residues. Van der Waerden's theorem
in its homothetic form supplies a grid of zeroes for each directional
summand on each occupied residue. This gives periodicity modulo one by
finite differences. If a summand attains one, all the transverse ones vanish
on the residue. Otherwise periodicity lifts from the circle to the reals.

Finally, a second use of dilation shows that any two potential contributors
to a given cell modulo a fine lattice must be aligned along their respective
periods. Choose representatives modulo these lines to retain exact coverage.
The theorem applies also to disconnected finite tiles. It concerns translations
alone and leaves the remaining hypothesis of the parent reduction open.
-/

open OMA.S_mse_100293_c2 Finset Function
namespace LatticeCover

/-! Translation tilings and dilation. -/

abbrev G := ℤ × ℤ

def count (F : Finset G) (a : G → Bool) (n : ℕ) (x : G) : ℕ :=
  ∑ f ∈ F, if a (x - n • f) then 1 else 0

def Covers (F : Finset G) (a : G → Bool) (n : ℕ) : Prop :=
  ∀ x, count F a n x = 1

lemma count_iff {F : Finset G} {a : G → Bool} {n : ℕ} {x : G} :
    count F a n x = 1 ↔ ∃! f, f ∈ F ∧ a (x - n • f) = true := by
  rw [count, sum_boole, Nat.cast_id, card_eq_one]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,mem_filter.mp (hf.symm ▸ mem_singleton_self f),?_⟩
    intro g hg
    exact mem_singleton.mp (hf ▸ mem_filter.mpr hg)
  · rintro ⟨f,hf,hg⟩
    exact ⟨f,Finset.ext fun g => by
      rw [mem_filter,mem_singleton]
      exact ⟨hg g,fun he => he.symm ▸ hf⟩⟩

lemma Covers.one {F : Finset G} {a : G → Bool} :
    Covers F a 1 ↔ ∀ x, ∃! f, f ∈ F ∧ a (x - f) = true := by
  simp only [Covers, count_iff, one_smul]

section Prime

variable {p : ℕ} [Fact p.Prime]

abbrev Ops (p : ℕ) := Module.End (ZMod p) (G → ZMod p)

def shiftOp (p : ℕ) (v : G) : Ops p where
  toFun f x := f (x - v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fact p.Prime] in
lemma shift_pow (v : G) (n : ℕ) :
    (shiftOp p v)^n = shiftOp p (n • v) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    ext f x
    exact congrArg f (sub_zero x).symm
  | succ n ih =>
    rw [pow_succ,ih,succ_nsmul]
    ext f x
    exact congrArg f (sub_sub x (n • v) v)

lemma sum_pow_shift (F : Finset G) (n : ℕ) :
    (∑ f ∈ F, shiftOp p (n • f)) ^ p = ∑ f ∈ F, shiftOp p ((p*n) • f) := by
  have hp : p.Prime := Fact.out
  have vanish : (p : Ops p) = 0 := by
    rw [← nsmul_one]
    ext f x
    simp [nsmul_eq_mul]
  induction F using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert v F hv ih =>
    have com : Commute (shiftOp p (n • v)) (∑ f ∈ F, shiftOp p (n • f)) := by
      refine Commute.sum_right _ _ _ fun f _ => ?_
      unfold Commute SemiconjBy
      ext g x
      exact congrArg g (sub_right_comm x (n • v) (n • f))
    rw [sum_insert hv, sum_insert hv, Commute.add_pow_prime_eq hp com, vanish, ih,
        shift_pow, mul_smul]
    simp

lemma const_pow (F : Finset G) (n k : ℕ) :
    ((∑ f ∈ F, shiftOp p (n • f)) ^ k) (fun _ => 1) =
      (fun _ => (F.card : ZMod p)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    funext x
    simp [LinearMap.sum_apply, Finset.sum_apply, shiftOp, pow_succ', nsmul_eq_mul]

lemma Covers.prime {F : Finset G} {a : G → Bool} {n : ℕ} (h : Covers F a n)
    (hF : F.Nonempty) (big : F.card < p) : Covers F a (p*n) := by
  have hp : p.Prime := Fact.out
  have nz : (F.card : ZMod p) ≠ 0 := by
    intro he
    have eq := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt big, ZMod.val_zero] at eq
    exact hF.card_pos.ne' eq
  let b : G → ZMod p := fun x => if a x then 1 else 0
  let S := ∑ f ∈ F, shiftOp p (n • f)
  have he : S b = (fun _ => 1) := by
    funext x
    have hx := congrArg (fun m : ℕ => (m : ZMod p)) (h x)
    simpa only [S, LinearMap.sum_apply, Finset.sum_apply, shiftOp, LinearMap.coe_mk,
      AddHom.coe_mk, b, count, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one] using hx
  have he' : (S^p) b = (fun _ => 1) := by
    rw [show S^p = S^(p-1) * S by rw [← pow_succ,Nat.sub_add_cancel hp.pos],
        Module.End.mul_apply, he]
    unfold S
    rw [const_pow, ZMod.pow_card_sub_one_eq_one nz]
  unfold S at he'
  rw [sum_pow_shift] at he'
  intro x
  have eq : (count F a (p*n) x : ZMod p) = 1 := by
    simpa only [LinearMap.sum_apply, Finset.sum_apply, shiftOp, LinearMap.coe_mk,
      AddHom.coe_mk, b, count, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      using congrFun he' x
  have lt : count F a (p*n) x < p := by
    rw [count, sum_boole, Nat.cast_id]
    exact lt_of_le_of_lt (card_filter_le _ _) big
  simpa only [ZMod.val_natCast_of_lt lt, ZMod.val_one] using congrArg ZMod.val eq

end Prime

def scale (F : Finset G) : ℕ := (F.card+2).factorial

lemma scale_pos (F : Finset G) : 0 < scale F := Nat.factorial_pos _

lemma Covers.factor {F : Finset G} {a : G → Bool} (hF : F.Nonempty)
    (m : ℕ) (good : ∀ p : ℕ, p.Prime → p ∣ m → F.card+2 < p) :
    ∀ n, Covers F a n → Covers F a (m*n) := by
  induction m using Nat.recOnMul with
  | zero =>
    have := good 2 Nat.prime_two (dvd_zero _)
    omega
  | one => simp
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    intro n hn
    exact hn.prime hF (by have := good p hp dvd_rfl; omega)
  | mul i j hi hj =>
    intro n hn
    rw [mul_assoc]
    exact hi (fun p hp h => good p hp (dvd_mul_of_dvd_left h j)) _
      (hj (fun p hp h => good p hp (dvd_mul_of_dvd_right h i)) _ hn)

lemma Covers.dilate_abs {F : Finset G} {a : G → Bool} (h : Covers F a 1) (hF : F.Nonempty)
    (k : ℤ) : Covers F a (1 + k * (scale F : ℤ)).natAbs := by
  rw [← mul_one (1 + k * (scale F : ℤ)).natAbs]
  apply Covers.factor hF _ _ _ h
  intro p hp hd
  by_contra! bad
  have hm : (p : ℤ) ∣ (scale F : ℤ) := Int.natCast_dvd_natCast.mpr
    (Nat.dvd_factorial hp.pos bad)
  have ht := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  have : (p : ℤ) ∣ 1 := (dvd_add_left (dvd_mul_of_dvd_right hm k)).mp ht
  have hd1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using this)
  exact hp.ne_one (Nat.dvd_one.mp hd1)

lemma Covers.dilate {F : Finset G} {a : G → Bool} (h : Covers F a 1) (hF : F.Nonempty)
    (k : ℕ) : Covers F a (1 + k * scale F) := by
  have eq : 1 + (k : ℤ) * scale F = ((1 + k * scale F : ℕ) : ℤ) := by simp
  simpa only [eq, Int.natAbs_natCast] using h.dilate_abs hF k

lemma Covers.conflict {F : Finset G} {a : G → Bool} (h : Covers F a 1) (hF : F.Nonempty)
    {f g x : G} (hf : f ∈ F) (hg : g ∈ F) (hx : a x = true) (k : ℤ)
    (hy : a (x + (1 + k * (scale F : ℤ)) • (f-g)) = true) : f = g := by
  let n := (1 + k * (scale F : ℤ)).natAbs
  have sep : ∀ i ∈ F, ∀ j ∈ F, a (x+n • (i-j)) = true → i = j := by
    intro i hi j hj hz
    have zz : x + n • (i-j) = x + n • i - n • j := by rw [smul_sub, add_sub_assoc]
    exact (count_iff.mp (h.dilate_abs hF k (x+n • i))).unique
      (show i ∈ F ∧ a (x+n • i - n • i) = true from ⟨hi,by simpa using hx⟩)
      (show j ∈ F ∧ a (x+n • i - n • j) = true from ⟨hj,zz ▸ hz⟩)
  rcases Int.natAbs_eq (1 + k * (scale F : ℤ)) with eq|eq
  · rw [eq, Nat.cast_smul_eq_nsmul] at hy
    exact sep f hf g hg hy
  · rw [eq, neg_smul, Nat.cast_smul_eq_nsmul, ← smul_neg, neg_sub] at hy
    exact (sep g hg f hf hy).symm

/-! Finite differences on a lattice. Vanishing on a large enough homothetic
grid implies periodicity for a polynomial of bounded degree. -/

def east : G := (1,0)
def north : G := (0,1)

def grid : ℕ → Finset G
  | 0 => {0}
  | n+1 => grid n ∪ (grid n).image (· + east) ∪ (grid n).image (· + north)

section Difference

variable {A : Type} [AddCommGroup A]

def diff (f : G → A) (v : G) : G → A := fun x => f (x + v) - f x

def Low : ℕ → (G → A) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ v, Low k (diff f v)

def Uniform (f : G → A) (m : ℕ) : Prop := ∀ v, Periodic f (m • v)

lemma fixed_diff {f : G → A} {v : G} {x : G} (p : Periodic (diff f v) v)
    (j : ℕ) : f (x+j • v) - f x = j • diff f v x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := p.nsmul j x
    unfold diff at *
    rw [succ_nsmul, ← add_assoc, succ_nsmul]
    rw [← ih]
    exact sub_eq_iff_eq_add.mp hh ▸ by abel

lemma Low.torsion {k m : ℕ} {f : G → A} (h : Low k f) (u : Uniform f m) (x y : G) :
    (m^k) • (f x - f y) = 0 := by
  induction k generalizing f x y with
  | zero => rw [show f x = f y from h x y,sub_self,smul_zero]
  | succ k ih =>
    let v := x-y
    let g : G → A := fun z => (m^k) • f z
    have const : ∀ z, diff g v z = diff g v y := by
      intro z
      have t : Uniform (diff f v) m := by
        intro w t
        unfold diff
        rw [add_right_comm t (m • w) v,u w _,u w _]
      have eq := ih (h v) t z y
      rw [smul_sub, sub_eq_zero] at eq
      simpa only [diff,smul_sub,g] using eq
    have hp : Periodic (diff g v) v := fun z => (const _).trans (const z).symm
    have hm := fixed_diff (x:=y) hp m
    rw [show g (y+m • v) = g y by unfold g; rw [u v y], sub_self] at hm
    rw [pow_succ',mul_smul]
    simpa only [g,diff,v,add_sub_cancel,add_sub_cancel_left,smul_sub] using hm.symm

lemma lift_period {k m : ℕ} {f : G → A} {v z : G} (h : Low k (diff f v))
    (u : Uniform (diff f v) m) (hz : diff f v z = 0) : Periodic f ((m^k*m) • v) := by
  let g : G → A := fun t => (m^k) • f t
  have per : Periodic g v := by
    intro t
    have e := h.torsion u t z
    rw [hz, sub_zero] at e
    unfold diff at e
    exact sub_eq_zero.mp ((smul_sub _ _ _).symm.trans e)
  have jump : Periodic (diff f (m • v)) v := by
    intro t
    have e := u v t
    unfold diff at *
    rw [add_right_comm t v (m • v)]
    rw [sub_eq_iff_eq_add.mp e]
    abel
  intro t
  rw [mul_smul, ← sub_eq_zero, fixed_diff (jump.nsmul m)]
  unfold diff
  rw [smul_sub]
  exact sub_eq_zero.mpr (per.nsmul m t)

lemma grid_period {k n : ℕ} {f : G → A} (h : Low k f) (hn : 0 < n) (b : G)
    (zeros : ∀ x ∈ grid k, f (n • x + b) = 0) : ∃ m : ℕ, 0 < m ∧ Uniform f m := by
  induction k generalizing f with
  | zero => exact ⟨1, by decide, fun _ x => h _ x⟩
  | succ k ih =>
    have step (d : G) (hd : d = east ∨ d = north) :
        ∃ i : ℕ, 0 < i ∧ Periodic f (i • d) := by
      have z : ∀ x ∈ grid k, diff f (n • d) (n • x + b) = 0 := by
        intro x hx
        have hx0 : x ∈ grid (k+1) := by simp [grid,hx]
        have hx1 : x+d ∈ grid (k+1) := by
          rcases hd with rfl|rfl
          · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx))
          · exact mem_union_right _ (mem_image_of_mem _ hx)
        rw [diff, add_right_comm, ← smul_add, zeros _ hx1, zeros _ hx0,sub_zero]
      obtain ⟨m,hm,u⟩ := ih (h (n • d)) z
      have e : (grid k).Nonempty := by
        clear z h zeros ih
        induction k with
        | zero => simp [grid]
        | succ j hj =>
          obtain ⟨q,hq⟩ := hj
          exact ⟨q,by simp [grid,hq]⟩
      obtain ⟨w,hw⟩ := e
      refine ⟨(m^k*m)*n, by positivity,?_⟩
      rw [mul_smul]
      exact lift_period (h (n • d)) u (z w hw)
    obtain ⟨i,hi,he⟩ := step east (.inl rfl)
    obtain ⟨j,hj,hv⟩ := step north (.inr rfl)
    refine ⟨i*j, by positivity, ?_⟩
    intro v
    have ve : v = v.1 • east + v.2 • north := by ext <;> simp [east,north]
    conv => rhs; rw [ve]
    rw [smul_add, smul_comm (i*j) v.1, smul_comm (i*j) v.2]
    have u : Periodic f ((i*j) • east) := by rw [mul_comm,mul_smul]; exact he.nsmul j
    have w : Periodic f ((i*j) • north) := by rw [mul_smul]; exact hv.nsmul i
    intro x
    rw [← add_assoc,(w.zsmul v.2) _,(u.zsmul v.1) x]

end Difference

/-! Determinants and a few common lattice multiples. -/

def wedge (a b : G) : ℤ := a.1*b.2 - a.2*b.1

lemma rev_wedge (a b : G) : wedge b a = -wedge a b := by unfold wedge; ring

lemma wedge_self (a : G) : wedge a a = 0 := by unfold wedge; ring

lemma wedge_trans {a b c : G} (hb : b ≠ 0) (ab : wedge a b = 0) (bc : wedge b c = 0) :
    wedge a c = 0 := by
  have eq1 : b.1 * wedge a c = a.1 * wedge b c + c.1 * wedge a b := by unfold wedge; ring
  have eq2 : b.2 * wedge a c = a.2 * wedge b c + c.2 * wedge a b := by unfold wedge; ring
  by_contra ne
  rw [ab,bc] at eq1 eq2
  simp only [mul_zero,add_zero,mul_eq_zero,ne,or_false] at eq1 eq2
  exact hb (Prod.ext eq1 eq2)

lemma along {a b : G} (h : wedge a b = 0) (i : ℕ) :
    wedge a (i • b) = 0 := by
  have eq : wedge a (i • b) = (i : ℤ) * wedge a b := by
    simp only [wedge, Prod.smul_fst, Prod.smul_snd]
    simp only [nsmul_eq_mul]
    ring
  rw [eq,h,mul_zero]

lemma nonzero_scale {n : ℕ} (hn : 0 < n) {v : G} (hv : v ≠ 0) : n • v ≠ 0 := by
  intro eq
  have nz : (n : ℤ) ≠ 0 := by omega
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg Prod.snd eq
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h1 h2
  simp only [nsmul_eq_mul, mul_eq_zero,nz,false_or] at h1 h2
  exact hv (Prod.ext h1 h2)

lemma multiples (S : Finset ℤ) :
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ S, z ≠ 0 → z ∣ (k : ℤ) := by
  let k := (S.sup Int.natAbs).factorial
  refine ⟨k,Nat.factorial_pos _,?_⟩
  intro z hz nz
  have h : z.natAbs ∣ k := Nat.dvd_factorial (Int.natAbs_pos.mpr nz) (le_sup hz)
  exact dvd_trans Int.dvd_natAbs_self (Int.natCast_dvd_natCast.mpr h)

/-- Pick a common multiple of the coordinate contents of the vectors. -/
lemma line_multiples (D : Finset G) :
    ∃ n : ℕ, 0 < n ∧ ∀ v ∈ D, v ≠ 0 → ∀ z, wedge v z = 0 → ∃ t : ℤ, n • z = t • v := by
  obtain ⟨n,hn,h⟩ := multiples (D.image Prod.fst ∪ D.image Prod.snd)
  refine ⟨n,hn,?_⟩
  intro v hv nz z par
  rw [← Nat.cast_smul_eq_nsmul ℤ n]
  unfold wedge at par
  by_cases vx : v.1 = 0
  · have vy : v.2 ≠ 0 := fun hy => nz (Prod.ext vx hy)
    obtain ⟨r,hr⟩ := h _ (mem_union_right _ (mem_image_of_mem Prod.snd hv)) vy
    refine ⟨r * z.2,?_⟩
    rw [hr]
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · linear_combination -r * par
    · ring
  · obtain ⟨r,hr⟩ := h _ (mem_union_left _ (mem_image_of_mem Prod.fst hv)) vx
    refine ⟨r * z.1,?_⟩
    rw [hr]
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · ring
    · linear_combination r * par

def Spans (n : ℕ) (v w : G) : Prop := ∀ z : G, ∃ i j : ℤ, n • z = i • v + j • w

lemma cross_multiples (D E : Finset G) (r : ℕ) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ r ∣ n ∧ ∀ v ∈ D, ∀ w ∈ E, wedge v w ≠ 0 → Spans n v w := by
  obtain ⟨k,hk,h⟩ := multiples ((D ×ˢ E).image (fun p => wedge p.1 p.2))
  refine ⟨r*k,Nat.mul_pos hr hk,dvd_mul_right _ _,?_⟩
  intro v hv w hw nz z
  obtain ⟨t,ht⟩ := h _ (mem_image_of_mem (fun p : G × G => wedge p.1 p.2)
    (show (v,w) ∈ D ×ˢ E from mem_product.mpr ⟨hv,hw⟩)) nz
  refine ⟨r*t*wedge z w,r*t*wedge v z,?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ (r*k),Nat.cast_mul,ht]
  ext <;> simp only [wedge, Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul] <;> ring

/-- A residue class, without choosing representatives. -/
def InClass (n : ℕ) (r x : G) := ∃ z : G, x = r+n • z

lemma by_class {n : ℕ} {r x y : G} (hr : InClass n r x) (hy : InClass n r y) :
    ∃ z : G, y = x + n • z := by
  obtain ⟨u,rfl⟩ := hr
  obtain ⟨v,rfl⟩ := hy
  exact ⟨v-u,by rw [smul_sub]; abel⟩

lemma class_add {n : ℕ} {r x : G} (h : InClass n r x) (z : G) : InClass n r (x+n • z) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t+z,by rw [smul_add,add_assoc]⟩

lemma class_self (n : ℕ) (x : G) : InClass n x x := ⟨0,by simp⟩

/-! Directional averages in a translation tiling. -/

open Filter Topology

def bit (a : G → Bool) (x : G) : ℝ := if a x then 1 else 0

def sample (F : Finset G) (a : G → Bool) (f x : G) (k : ℕ) : ℝ :=
  bit a (x - (1+k*scale F) • f)

lemma sample_le (F : Finset G) (a : G → Bool) (f x : G) (k : ℕ) :
    sample F a f x k ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [sample,bit,Set.mem_Icc]
  split <;> simp

noncomputable def avg (F : Finset G) (a : G → Bool) (n : ℕ) (f x : G) : ℝ :=
  (∑ k ∈ range (n+1), sample F a f x k) / ((n : ℝ)+1)

lemma avg_bounds (F : Finset G) (a : G → Bool) (n : ℕ) (f x : G) :
    avg F a n f x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (sample_le F a f x i).1) (by positivity)
  · have le := sum_le_sum (s:=range (n+1))
      (fun i _ => (sample_le F a f x i).2)
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    simpa using le

lemma avg_sum {F : Finset G} {a : G → Bool} (h : Covers F a 1) (hF : 0 ∈ F) (x : G)
    (n : ℕ) : ∑ f ∈ F.erase 0, avg F a n f x = 1 - bit a x := by
  have hsum (k : ℕ) : ∑ f ∈ F.erase 0, sample F a f x k = 1 - bit a x := by
    have equal : ∑ f ∈ F, sample F a f x k = 1 := by
      simpa only [count, Nat.cast_sum, sample, bit, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
        using congrArg (fun u : ℕ => (u : ℝ)) (h.dilate ⟨0,hF⟩ k x)
    rw [sum_erase_eq_sub hF,equal]
    simp only [sample,smul_zero,sub_zero]
  unfold avg
  rw [← sum_div, sum_comm]
  simp only [hsum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma avg_gap (F : Finset G) (a : G → Bool) (f x : G) (n : ℕ) :
    |avg F a n f x - avg F a n f (x - scale F • f)| ≤ 1 / ((n : ℝ)+1) := by
  have id (k : ℕ) : sample F a f (x - scale F • f) k = sample F a f x (k+1) := by
    unfold sample
    congr 1
    rw [sub_sub,←add_smul]
    congr 2
    ring
  unfold avg
  simp only [id]
  rw [← sub_div, ← sum_sub_distrib, sum_range_sub', abs_div,
    abs_of_pos (by positivity : 0 < (n : ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨x0,x1⟩ := sample_le F a f x 0
  obtain ⟨y0,y1⟩ := sample_le F a f x (n+1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma decomposition {F : Finset G} {a : G → Bool} (h : Covers F a 1) (hF : 0 ∈ F) :
    ∃ φ : G → G → ℝ, (∀ f x, 0 ≤ φ f x) ∧ (∀ f, Periodic (φ f) (scale F • f)) ∧
      ∀ x, ∑ f ∈ F.erase 0, φ f x = 1 - bit a x := by
  let seq : ℕ → G → G → Set.Icc (0 : ℝ) 1 :=
    fun n f x => ⟨avg F a n f x,avg_bounds F a n f x⟩
  obtain ⟨c,t,ht,lim⟩ := CompactSpace.tendsto_subseq seq
  let φ : G → G → ℝ := fun f x => c f x
  have hl (f x : G) : Tendsto (fun j => avg F a (t j) f x) atTop (𝓝 (φ f x)) := by
    exact continuous_subtype_val.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim f) x)
  refine ⟨φ,fun f x => (c f x).property.1,?_,?_⟩
  · intro f x
    let y := x + scale F • f
    have diff0 : Tendsto (fun j => avg F a (t j) f y - avg F a (t j) f x) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht.tendsto_atTop)
        (fun _ => abs_nonneg _) ?_
      intro j
      simpa only [Function.comp_apply,show y - scale F • f = x by simp [y]] using
        avg_gap F a f y (t j)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hl f y).sub (hl f x)) diff0)
  · intro x
    have hh := tendsto_finsetSum (f:=fun f j => avg F a (t j) f x)
      (F.erase 0) (fun f _ => hl f x)
    simp only [avg_sum h hF] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds

/-! Make the support on a finite family of residues minimal. -/

noncomputable def reps (n : ℕ) : Finset G := Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n

lemma representative {n : ℕ} (hn : 0 < n) (x : G) :
    ∃ r ∈ reps n, InClass n r x := by
  have pos : 0 < (n : ℤ) := by omega
  refine ⟨(x.1 % n, x.2 % n),mem_product.mpr
    ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩,
      mem_Ico.mpr ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩⟩,
    (x.1 / n, x.2 / n),?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  · exact (Int.emod_add_mul_ediv _ _).symm
  · exact (Int.emod_add_mul_ediv _ _).symm

noncomputable def active (n : ℕ) (a : G → Bool) : Finset G := by
  classical
  exact (reps n).filter (fun r => ∃ z : G, a (r+n • z) = true)

lemma active_iff {n : ℕ} {a : G → Bool} {r : G} :
    r ∈ active n a ↔ r ∈ reps n ∧ ∃ z : G, a (r+n • z) = true := by
  classical
  exact mem_filter

lemma shifts {F : Finset G} {a : G → Bool} (h : Covers F a 1) (v : G) :
    Covers F (fun x => a (x+v)) 1 := by
  intro x
  have cx := h (x+v)
  simp only [count,one_smul] at cx ⊢
  simp_rw [add_sub_right_comm x v] at cx
  exact cx

def space (F : Finset G) (n : ℕ) (a : G → Bool) : Set (G → Bool) :=
  {b | Covers F b 1} ∩ {b | ∀ r ∈ reps n, r ∉ active n a → ∀ z : G, b (r+n • z) = false}

lemma space_compact (F : Finset G) (n : ℕ) (a : G → Bool) : IsCompact (space F n a) := by
  have c : IsClosed {b | Covers F b 1} := by
    unfold Covers
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_eq _ continuous_const
    apply continuous_finsetSum
    intro i _
    exact (continuous_of_discreteTopology (f:=fun t : Bool => if t then (1 : ℕ) else 0)).comp
      (continuous_apply (x-1 • i))
  refine (c.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun r => isClosed_iInter (fun _ =>
    isClosed_iInter (fun _ => isClosed_iInter (fun z => ?_))))
  exact isClosed_eq (continuous_apply _) continuous_const

def Recurs (n : ℕ) (a : G → Bool) : Prop :=
  ∀ r ∈ active n a, ∀ D : Finset G, ∃ m : ℕ, 0 < m ∧ ∃ b : G,
    ∀ x ∈ D, a (r+n • (m • x+b)) = true

lemma recurrent_cover {F : Finset G} (h : ∃ a, Covers F a 1) (n : ℕ) :
    ∃ a, Covers F a 1 ∧ Recurs n a := by
  classical
  have ex : ∃ m : ℕ, ∃ a, Covers F a 1 ∧ (active n a).card = m := by
    obtain ⟨a,ha⟩ := h
    exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,ca⟩ := Nat.find_spec ex
  have same : ∀ b ∈ space F n a, active n b = active n a := by
    rintro b ⟨hb,other⟩
    refine eq_of_subset_of_card_le ?_ (by rw [ca]; exact Nat.find_min' ex ⟨b,hb,rfl⟩)
    intro s hs
    obtain ⟨hs,z,hz⟩ := active_iff.mp hs
    by_contra inact
    exact Bool.false_ne_true ((other s hs inact z).symm.trans hz)
  refine ⟨a,ha,?_⟩
  intro r hr D
  let U := fun z : G => {b : G → Bool | b (r+n • z) = true}
  have cover : space F n a ⊆ ⋃ z, U z := by
    intro b hb
    obtain ⟨z,hz⟩ := (active_iff.mp (show r ∈ active n b by rw [same b hb]; exact hr)).2
    exact Set.mem_iUnion.mpr ⟨z,hz⟩
  have op (z : G) : IsOpen (U z) :=
    (isOpen_discrete ({true} : Set Bool)).preimage (show Continuous (fun b : G → Bool => b (r+n • z)) from continuous_apply _)
  obtain ⟨L,hL⟩ := (space_compact F n a).elim_finite_subcover U op cover
  have hits (x : G) : ∃ z : ↥L, a (r+n • (x+z.val)) = true := by
    have sx : (fun y => a (y+n • x)) ∈ space F n a := by
      refine ⟨shifts ha _,?_⟩
      intro s hs inact t
      by_contra! hx1
      exact inact (active_iff.mpr ⟨hs,t+x,by simpa [smul_add,add_assoc] using hx1⟩)
    obtain ⟨z,hz,hb⟩ := Set.mem_iUnion₂.mp (hL sx)
    exact ⟨⟨z,hz⟩,by
      change a (r + n • (x+z)) = true
      rw [add_comm x z, smul_add, ← add_assoc]
      exact hb⟩
  choose color hc using hits
  obtain ⟨m,hm,b,c,mono⟩ := Combinatorics.exists_mono_homothetic_copy D color
  refine ⟨m,hm,b+c.val,?_⟩
  intro x hx
  have hz := hc (m • x+b)
  rw [mono x hx,add_assoc] at hz
  exact hz

/-! Collect parallel summands. On a fixed coset their sums are
polynomials modulo 1 in the sense of finite differences. -/

lemma diff_per {A : Type} [AddCommGroup A] {f : G → A} {h : G}
    (p : Periodic f h) (u : G) : Periodic (diff f u) h := by
  intro x
  unfold diff
  rw [add_right_comm x h u, p _,p x]

lemma low_sum {A : Type} [AddCommGroup A] {u r : G} {n : ℕ} {S : Finset G}
    {v : G → G} {f : G → A} {g : G → G → A}
    (sp : ∀ i ∈ S, Spans n u (v i)) (p : Periodic f u)
    (pg : ∀ i ∈ S, Periodic (g i) (v i))
    (eq : ∀ x, f x + ∑ i ∈ S, g i x = 0) :
    Low S.card (fun t => f (r+n • t)) := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    simp only [sum_empty,add_zero] at eq
    rw [card_empty,Low]
    exact fun _ _ => (eq _).trans (eq _).symm
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Low]
    intro z
    obtain ⟨a,b,hab⟩ := sp i (mem_insert_self i S) z
    let w := b • v i
    have hg := (pg i (mem_insert_self i S)).zsmul b
    have d : diff (fun t => f (r+n • t)) z = (fun t => diff f w (r+n • t)) := by
      funext t
      simp only [diff,w]
      rw [smul_add,hab,add_comm (a • u),← add_assoc,← add_assoc,(p.zsmul a) _]
    rw [d]
    apply ih (g:=fun j => diff (g j) w) (fun j hj => sp j (mem_insert_of_mem hj))
      (diff_per p _) (fun j hj => diff_per (pg j (mem_insert_of_mem hj)) _)
    intro y
    have e := eq (y+w)
    have e' := eq y
    rw [sum_insert hi,hg y] at e
    rw [sum_insert hi] at e'
    simp only [diff,sum_sub_distrib]
    rw [eq_neg_of_add_eq_zero_left e,eq_neg_of_add_eq_zero_left e']
    abel

noncomputable def circle : ℝ →+ AddCircle (1 : ℝ) where
  toFun x := x
  map_zero' := rfl
  map_add' := AddCircle.coe_add _

lemma circle_one : circle 1 = 0 := AddCircle.coe_period _

lemma circle_inj {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1)
    (eq : circle x = circle y) : x = y := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0)
    ⟨hx,by simpa using hx'⟩ ⟨hy,by simpa using hy'⟩).mp eq

def off (S : Finset G) (h : G) := S.filter (fun i => ¬wedge h i = 0)

noncomputable def lump (S : Finset G) (φ : G → G → ℝ) (h x : G) : ℝ :=
  ∑ i ∈ S with wedge h i = 0, φ i x

lemma lump_plus (S : Finset G) (φ : G → G → ℝ) (h x : G) :
    lump S φ h x + ∑ i ∈ off S h, φ i x = ∑ i ∈ S, φ i x :=
  sum_filter_add_sum_filter_not S (fun i => wedge h i = 0) _

lemma lump_per {S : Finset G} {φ : G → G → ℝ} {m b : ℕ}
    (p : ∀ i, Periodic (φ i) (m • i))
    (mul : ∀ v ∈ S, ∀ z, wedge v z = 0 → ∃ t : ℤ, b • z = t • v)
    (h : G) : Periodic (lump S φ h) ((m*b) • h) := by
  intro x
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hS,zero⟩ := mem_filter.mp hi
  obtain ⟨t,ht⟩ := mul i hS h (by rw [rev_wedge,zero,neg_zero])
  rw [mul_smul, ht, smul_comm]
  exact (p i).zsmul t x

lemma make_spans (S : Finset G) (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    ∃ n, 0 < n ∧ m*b ∣ n ∧ ∀ h ∈ S, ∀ i ∈ off S h,
      Spans n ((m*b) • h) (m • i) := by
  obtain ⟨q,hq,_,s⟩ := cross_multiples S S 1 (by decide)
  refine ⟨m*b*q, by positivity, dvd_mul_right _ _,?_⟩
  intro h hh i hi z
  obtain ⟨is,nz⟩ := mem_filter.mp hi
  obtain ⟨x,y,eq⟩ := s h hh i is nz z
  refine ⟨x,(b : ℤ)*y,?_⟩
  rw [mul_smul,eq,smul_add,smul_comm (m*b) x,mul_smul m b (y • i),mul_smul (b:ℤ) y,
    Nat.cast_smul_eq_nsmul,smul_comm m b,smul_comm m y]

lemma lump_low {S : Finset G} {φ : G → G → ℝ} {a : G → Bool} {m b n : ℕ} {h : G}
    (p : ∀ i, Periodic (φ i) (m • i))
    (sumφ : ∀ x, ∑ i ∈ S, φ i x = 1 - bit a x)
    (q : Periodic (lump S φ h) ((m*b) • h))
    (sp : ∀ i ∈ off S h, Spans n ((m*b) • h) (m • i)) (r : G) :
    Low (off S h).card (fun t => circle (lump S φ h (r+n • t))) := by
  refine low_sum (v:=fun i => m • i) (u:=(m*b) • h)
    (f:=fun x => circle (lump S φ h x)) (g:=fun i x => circle (φ i x))
    sp (fun x => congrArg circle (q x)) (fun i _ x => congrArg circle (p i x)) ?_
  intro x
  rw [← map_sum, ← map_add, lump_plus, sumφ, map_sub, circle_one]
  unfold bit
  split <;> simp [circle_one]

/-! Periods on each residue class. -/

lemma lump_lower {S : Finset G} {φ : G → G → ℝ} (pos : ∀ i x, 0 ≤ φ i x)
    (h x : G) : 0 ≤ lump S φ h x := sum_nonneg fun i _ => pos i x

lemma lump_upper {S : Finset G} {φ : G → G → ℝ} {a : G → Bool} (pos : ∀ i x, 0 ≤ φ i x)
    (sumφ : ∀ x, ∑ i ∈ S, φ i x = 1 - bit a x) (h x : G) : lump S φ h x ≤ 1 - bit a x := by
  rw [← sumφ x, ← lump_plus S φ h x]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => pos i x)

lemma marked {S : Finset G} {φ : G → G → ℝ} {a : G → Bool} (pos : ∀ i x, 0 ≤ φ i x)
    (sumφ : ∀ x, ∑ i ∈ S, φ i x = 1 - bit a x) (x : G) :
    a x = true ↔ ∀ h ∈ S, lump S φ h x = 0 := by
  constructor
  · intro ha h _
    have le := lump_upper pos sumφ h x
    simpa [bit,ha] using le.antisymm
      (show 1 - bit a x ≤ lump S φ h x by simpa [bit,ha] using lump_lower pos h x)
  · intro all
    have zero : ∑ i ∈ S, φ i x = 0 := by
      apply sum_eq_zero
      intro i hi
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => pos j x)).mp (all i hi) i
        (mem_filter.mpr ⟨hi,wedge_self i⟩)
    rw [sumφ,bit] at zero
    split at zero
    · assumption
    · norm_num at zero

lemma full_lump {S : Finset G} {φ : G → G → ℝ} {a : G → Bool} {m b n : ℕ} {h r : G}
    (pos : ∀ i x, 0 ≤ φ i x) (p : ∀ i, Periodic (φ i) (m • i))
    (sumφ : ∀ x, ∑ i ∈ S, φ i x = 1 - bit a x)
    (q : Periodic (lump S φ h) ((m*b) • h))
    (sp : ∀ i ∈ off S h, Spans n ((m*b) • h) (m • i))
    (t₀ : G) (full : lump S φ h (r+n • t₀) = 1) :
    Periodic (fun t => a (r+n • t)) ((m*b) • h) := by
  have line (t : G) : lump S φ h (r+n • t) = 1 - bit a (r+n • t) := by
    rw [← sumφ, ← lump_plus S φ h]
    apply (add_zero _).symm.trans
    congr 1
    symm
    apply sum_eq_zero
    intro i hi
    obtain ⟨j,k,eq⟩ := sp i hi (t-t₀)
    let x := r+n • t₀+j • ((m*b) • h)
    have fx : lump S φ h x = 1 := ((q.zsmul j) _).trans full
    have e := lump_plus S φ h x
    rw [sumφ,fx] at e
    have lt : 0 ≤ bit a x := by unfold bit; split <;> simp
    have total : ∑ u ∈ off S h, φ u x = 0 := le_antisymm (by linarith)
      (sum_nonneg fun u _ => pos u x)
    have z := (sum_eq_zero_iff_of_nonneg (fun u _ => pos u x)).mp total i hi
    have rep : r+n • t = x+k • (m • i) := by
      unfold x
      rw [add_assoc _ (j • _),← eq,smul_sub]
      abel
    rw [rep,(p i).zsmul k x,z]
  intro t
  have e := q.nsmul n (r+n • t)
  have same : lump S φ h (r+n • (t + (m*b) • h)) = lump S φ h (r+n • t) := by
    rw [smul_add, ← add_assoc]
    exact e
  rw [line,line] at same
  simp only [bit] at same
  split at same <;> split at same <;> simp_all only [sub_self,sub_zero,one_ne_zero,
    zero_ne_one,Bool.not_eq_true]

lemma coset_period {n m b : ℕ} {a : G → Bool} {S : Finset G} {φ : G → G → ℝ}
    (hm : 0 < m) (hb : 0 < b) (nz : ∀ h ∈ S, h ≠ 0)
    (pos : ∀ i x, 0 ≤ φ i x) (p : ∀ i, Periodic (φ i) (m • i))
    (sumφ : ∀ x, ∑ i ∈ S, φ i x = 1 - bit a x)
    (per : ∀ h, Periodic (lump S φ h) ((m*b) • h))
    (sp : ∀ h ∈ S, ∀ i ∈ off S h, Spans n ((m*b) • h) (m • i))
    (recurs : Recurs n a) {r : G} (hr : r ∈ reps n) :
    ∃ w : G, w ≠ 0 ∧ Periodic (fun t => a (r+n • t)) w := by
  have unit : east ≠ 0 := by simp [east]
  by_cases act : r ∈ active n a
  · by_cases full : ∃ h ∈ S, ∃ t, lump S φ h (r+n • t) = 1
    · obtain ⟨h,hh,t,ht⟩ := full
      exact ⟨_,nonzero_scale (Nat.mul_pos hm hb) (nz h hh),
        full_lump pos p sumφ (per h) (sp h hh) t ht⟩
    push Not at full
    have less (h : G) (hh : h ∈ S) (t : G) : lump S φ h (r+n • t) < 1 := by
      have le := lump_upper pos sumφ h (r+n • t)
      exact lt_of_le_of_ne (le.trans (sub_le_self _ (by unfold bit; split <;> simp))) (full h hh t)
    have one (h : G) (hh : h ∈ S) :
        ∃ d : ℕ, 0 < d ∧ Uniform (fun t => lump S φ h (r+n • t)) d := by
      have low := lump_low p sumφ (per h) (sp h hh) r
      obtain ⟨s,hs,c,hc⟩ := recurs r act (grid (off S h).card)
      obtain ⟨d,hd,u⟩ := grid_period low hs c (fun x hx =>
        (congrArg circle ((marked pos sumφ _).mp (hc x hx) h hh)).trans (map_zero circle))
      refine ⟨d,hd,?_⟩
      intro w t
      exact circle_inj (lump_lower pos h _) (less h hh _) (lump_lower pos h _)
        (less h hh _) (u w t)
    choose d hd u using one
    let N := ∏ h : ↥S, d h h.property
    have hN : 0 < N := prod_pos fun h _ => hd h h.property
    refine ⟨N • east, nonzero_scale hN unit,?_⟩
    intro t
    have e (h : G) (hh : h ∈ S) :
        lump S φ h (r+n • (t + N • east)) = lump S φ h (r+n • t) := by
      have dv : d h hh ∣ N := dvd_prod_of_mem (fun k : ↥S => d k k.property)
        (mem_univ (⟨h,hh⟩ : ↥S))
      obtain ⟨k,hk⟩ := dv
      rw [hk,mul_smul]
      exact u h hh (k • east) t
    apply Bool.eq_iff_iff.mpr
    rw [marked pos sumφ,marked pos sumφ]
    exact forall_congr' fun h => forall_congr' fun hh => by rw [e h hh]
  · have na (t : G) : a (r+n • t) = false := Bool.not_eq_true _ |>.mp
      (fun onbit => act (active_iff.mpr ⟨hr,t,onbit⟩))
    exact ⟨east,unit,fun t => (na _).trans (na t).symm⟩

def Weakly (a : G → Bool) (n : ℕ) (D : Finset G) : Prop :=
  ∀ x : G, ∃ w ∈ D, w ≠ 0 ∧ ∀ y, InClass n x y → ∀ z : ℤ, a (y+z • w) = a y

lemma weakly_of_residues {a : G → Bool} {n : ℕ} (hn : 0 < n)
    (per : ∀ r ∈ reps n, ∃ w : G, w ≠ 0 ∧ Periodic (fun t => a (r+n • t)) w) :
    ∃ D, Weakly a n D := by
  choose w nz pw using per
  let D := univ.image (fun r : ↥(reps n) => n • w r r.property)
  refine ⟨D,?_⟩
  intro x
  obtain ⟨r,hr,s,hx⟩ := representative hn x
  have inc : n • w r hr ∈ D := mem_image.mpr ⟨⟨r,hr⟩,mem_univ _,rfl⟩
  refine ⟨_,inc,nonzero_scale hn (nz r hr),?_⟩
  rintro y ⟨t,rfl⟩ z
  rw [hx,add_assoc r,← smul_add,smul_comm z n,add_assoc r,← smul_add]
  exact (pw r hr).zsmul z (s+t)

/-- A translation tiling gives one with a directional period on each residue class. -/
lemma weakly_periodic {F : Finset G} (hF : 0 ∈ F) (h : ∃ a, Covers F a 1) :
    ∃ a n D, Covers F a 1 ∧ 0 < n ∧ Weakly a n D := by
  let S := F.erase 0
  have nz : ∀ v ∈ S, v ≠ 0 := fun _ hv => (mem_erase.mp hv).1
  obtain ⟨b,hb,lines⟩ := line_multiples S
  obtain ⟨n,hn,_,sp⟩ := make_spans S (scale F) b (scale_pos F) hb
  obtain ⟨a,ha,recur⟩ := recurrent_cover h n
  obtain ⟨φ,pos,p,eq⟩ := decomposition ha hF
  have per := lump_per (S:=S) (b:=b) p (fun v hv => lines v hv (nz v hv))
  obtain ⟨D,hD⟩ := weakly_of_residues hn (fun _ hr =>
    coset_period (scale_pos F) hb nz pos p eq per sp recur hr)
  exact ⟨a,n,D,ha,hn,hD⟩

/-! Choose compatible representatives modulo a period lattice. -/

noncomputable def pick (s : Set G) : G := by
  classical
  exact if h : s.Nonempty then h.choose else 0

lemma picked {s : Set G} (hs : s.Nonempty) : pick s ∈ s := by
  classical
  rw [pick, dif_pos hs]
  exact hs.choose_spec

def FiberPer (a : G → Bool) (K : ℕ) (x v : G) : Prop :=
  ∀ z : G, ∀ k : ℤ, a (x+K • z+k • v) = a (x+K • z)

lemma choose_lines {a : G → Bool} {n K : ℕ} {D : Finset G}
    (weak : Weakly a n D) (div : n ∣ K) :
    ∃ w : G → G, (∀ x, w x ∈ D) ∧ (∀ x, w x ≠ 0) ∧
    (∀ x, FiberPer a K x (w x)) ∧ ∀ x t : G, w (x+K • t) = w x := by
  let S := fun x => {v | v ∈ D ∧ v ≠ 0 ∧ FiberPer a K x v}
  have good (x : G) : pick (S x) ∈ S x := by
    apply picked
    obtain ⟨v,hv,nz,per⟩ := weak x
    refine ⟨v,hv,nz,fun z k => per _ ?_ k⟩
    obtain ⟨m,rfl⟩ := div
    exact ⟨m • z,by rw [mul_smul]⟩
  refine ⟨fun x => pick (S x),fun x => (good x).1,fun x => (good x).2.1,
    fun x => (good x).2.2,?_⟩
  intro x t
  apply congrArg pick
  ext v
  simp only [S,Set.mem_ofPred_eq,and_congr_right_iff]
  intro _ _
  constructor
  · intro p z k
    have e := p (z-t) k
    simpa only [smul_sub,add_assoc,add_sub_cancel,add_sub_cancel_left] using e
  · intro p z k
    simpa only [smul_add,←add_assoc] using p (t+z) k

/-- Modulo K and a parallel line. This set is the same at all mutually
possible contributors to any one cell. -/
def tube (K : ℕ) (x h : G) : Set G := {r | ∃ z : G, wedge h (x+K • z-r) = 0}

lemma tube_shift (K : ℕ) (x h t : G) : tube K (x+K • t) h = tube K x h := by
  ext r
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨t+z,by simpa only [smul_add,←add_assoc] using hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z-t,by simpa only [smul_sub,add_assoc,add_sub_cancel,add_sub_cancel_left] using hz⟩

lemma tube_subset {K : ℕ} {x y h k : G} (hn : h ≠ 0)
    (hk' : wedge h k = 0) (dir : wedge h (y-x) = 0) : tube K x h ⊆ tube K y k := by
  rintro r ⟨z,hz⟩
  refine ⟨z,?_⟩
  have wee : wedge h (y+K • z-r) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at hz dir ⊢
    linear_combination dir + hz
  exact wedge_trans hn (by rw [rev_wedge,hk',neg_zero]) wee

lemma wedge_flip {h x y : G} (d : wedge h (x-y) = 0) : wedge h (y-x) = 0 := by
  simp only [wedge, Prod.fst_sub,Prod.snd_sub] at d ⊢
  linear_combination -d

lemma tubes_eq {K : ℕ} {x y h k : G} (hne : h ≠ 0) (kne : k ≠ 0)
    (xy : x ≠ y) (dx : wedge h (y-x) = 0) (dy : wedge k (x-y) = 0) :
    tube K x h = tube K y k := by
  have wk : wedge h k = 0 :=
    wedge_trans (sub_ne_zero.mpr (Ne.symm xy)) dx (by rw [rev_wedge,wedge_flip dy,neg_zero])
  exact Set.Subset.antisymm (tube_subset hne wk dx)
    (tube_subset kne (by rw [rev_wedge,wk,neg_zero]) dy)

lemma tube_nonempty (K : ℕ) (x h : G) : (tube K x h).Nonempty :=
  ⟨x,0,by simp [wedge]⟩

noncomputable def offAt (K : ℕ) (x h : G) : G :=
  pick {z | wedge h (x+K • z-pick (tube K x h)) = 0}

lemma offAt_spec (K : ℕ) (x h : G) :
    wedge h (x+K • offAt K x h-pick (tube K x h)) = 0 := by
  have ex : ∃ z : G, wedge h (x+K • z-pick (tube K x h)) = 0 :=
    picked (tube_nonempty K x h)
  exact picked (s:={z | wedge h (x+K • z-pick (tube K x h)) = 0}) ex

lemma along_offset {K : ℕ} {x y h k : G} (e : tube K x h = tube K y k)
    (par : wedge h k = 0) (kn : k ≠ 0) (d : wedge h (y-x) = 0) :
    wedge h (K • (offAt K y k-offAt K x h)) = 0 := by
  have p := offAt_spec K x h
  have q := wedge_trans kn par (offAt_spec K y k)
  rw [e] at p
  rw [smul_sub]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at p q d ⊢
  linear_combination q - p - d

lemma unscale {K : ℕ} (pos : 0 < K) {h v : G} (zero : wedge h (K • v) = 0) :
    wedge h v = 0 := by
  apply (mul_eq_zero.mp (show (K : ℤ) * wedge h v = 0 from ?_)).resolve_left (by omega)
  rw [← zero]
  simp only [wedge, Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul]
  ring

def Accommodates (D : Finset G) (K : ℕ) : Prop :=
  ∀ v ∈ D, v ≠ 0 → ∀ z, wedge v z = 0 → ∃ i : ℤ, K • z = i • v

lemma can_enlarge {D : Finset G} {K n : ℕ} (c : Accommodates D n) (d : n ∣ K) :
    Accommodates D K := by
  intro v hv nz z hz
  obtain ⟨t,ht⟩ := c v hv nz z hz
  obtain ⟨k,rfl⟩ := d
  refine ⟨k*t,?_⟩
  rw [mul_comm n k,mul_smul,ht,mul_smul,Nat.cast_smul_eq_nsmul]

lemma indifference {D : Finset G} {K : ℕ} {a : G → Bool} {x h : G}
    (c : Accommodates D K) (pos : 0 < K) (mem : h ∈ D) (nz : h ≠ 0)
    (p : FiberPer a K x h) {z t : G} (par : wedge h (K • (t-z)) = 0) :
    a (x+K • z) = a (x+K • t) := by
  obtain ⟨k,hk⟩ := c h mem nz (t-z) (unscale pos par)
  have ha := p z k
  rw [← hk, smul_sub,add_assoc,add_sub_cancel] at ha
  exact ha.symm

lemma chosen_uniform {D : Finset G} {K : ℕ} {a : G → Bool} {w : G → G}
    (c : Accommodates D K) (pos : 0 < K) (mem : ∀ x, w x ∈ D)
    (nz : ∀ x, w x ≠ 0) (p : ∀ x, FiberPer a K x (w x))
    (st : ∀ x t, w (x+K • t) = w x) :
    Uniform (fun x => a (x+K • offAt K x (w x))) K := by
  intro t x
  change a (x+K • t + K • offAt K (x+K • t) (w (x+K • t))) = _
  rw [st,add_assoc, ← smul_add]
  symm
  apply indifference c pos (mem x) (nz x) (p x)
  have e := offAt_spec K (x+K • t) (w x)
  rw [tube_shift] at e
  have f := offAt_spec K x (w x)
  rw [smul_sub,smul_add]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at f e ⊢
  linear_combination e - f

/-! Force alignment of competing contributions by using the dilation lemma again.
This lets us select translates of the arrays without changing the cover. -/

def Possible (a : G → Bool) (K : ℕ) (x : G) : Prop := ∃ z : G, a (x+K • z) = true

noncomputable def tests (F : Finset G) : Finset G :=
  (F ×ˢ F).image (fun v => scale F • (v.1-v.2))

lemma alignment {F D : Finset G} {a : G → Bool} {K : ℕ} {f g x h : G}
    (cover : Covers F a 1) (hf : f ∈ F) (hg : g ∈ F) (vh : h ∈ D)
    (sp : ∀ v ∈ D, ∀ s ∈ tests F, wedge v s ≠ 0 → Spans K v s)
    (p : FiberPer a K (x-g) h) (u : Possible a K (x-f)) (v : Possible a K (x-g)) :
    wedge h ((x-f)-(x-g)) = 0 := by
  by_contra ne
  have nz : wedge h (scale F • (f-g)) ≠ 0 := by
    intro zero
    have e : x-f-(x-g) = g-f := by abel
    rw [e] at ne
    exact ne (wedge_flip (unscale (scale_pos F) zero))
  have st : scale F • (f-g) ∈ tests F :=
    mem_image.mpr ⟨(f,g),mem_product.mpr ⟨hf,hg⟩,rfl⟩
  obtain ⟨s,hs⟩ := u
  obtain ⟨t,ht⟩ := v
  obtain ⟨j,k,id⟩ := sp h vh _ st nz (t-s)
  have at' : a (x-g+K • t+(-j) • h) = true := (p t (-j)).trans ht
  have eq : x-f+K • s + (1+k*(scale F : ℤ)) • (f-g) =
      x-g+K • t+(-j) • h := by
    rw [add_smul,one_smul,mul_smul,Nat.cast_smul_eq_nsmul,neg_smul]
    have he := eq_sub_of_add_eq' id.symm
    rw [he,smul_sub]
    abel
  have same := cover.conflict ⟨f,hf⟩ hf hg hs k (eq.symm ▸ at')
  exact ne (by simp [same,wedge])

lemma offset_match {F D : Finset G} {a : G → Bool} {K : ℕ} {w : G → G}
    (cover : Covers F a 1) (pos : 0 < K) (c : Accommodates D K)
    (mem : ∀ x, w x ∈ D) (nz : ∀ x, w x ≠ 0) (p : ∀ x, FiberPer a K x (w x))
    (sp : ∀ v ∈ D, ∀ s ∈ tests F, wedge v s ≠ 0 → Spans K v s)
    {x f : G} (hf : f ∈ F) (u : Possible a K (x-f)) (g : G) (hg : g ∈ F) :
    a (x-g+K • offAt K (x-g) (w (x-g))) = a (x-g+K • offAt K (x-f) (w (x-f))) := by
  by_cases e : x-g = x-f
  · rw [e]
  by_cases v : Possible a K (x-g)
  · have d := alignment cover hf hg (mem _) sp (p _) u v
    have d' := alignment cover hg hf (mem _) sp (p _) v u
    have t := tubes_eq (K:=K) (nz _) (nz _) e d d'
    have par := wedge_trans (sub_ne_zero.mpr (Ne.symm e)) d
      (show wedge (x-f-(x-g)) (w (x-f)) = 0 by rw [rev_wedge,wedge_flip d',neg_zero])
    exact indifference c pos (mem _) (nz _) (p _) (along_offset t par (nz _) d)
  · have quiet (t : G) : a (x-g+K • t) = false :=
      (Bool.not_eq_true _).mp (fun b => v ⟨t,b⟩)
    exact (quiet _).trans (quiet _).symm

lemma collapse {F D : Finset G} {a : G → Bool} {n : ℕ}
    (cover : Covers F a 1) (hn : 0 < n) (weak : Weakly a n D) :
    ∃ b K, Covers F b 1 ∧ 0 < K ∧ Uniform b K := by
  obtain ⟨j,hj,lines⟩ := line_multiples D
  obtain ⟨K,pos,div,sp⟩ := cross_multiples D (tests F) (n*j) (Nat.mul_pos hn hj)
  have c := can_enlarge (D:=D) (n:=j) lines (dvd_trans (dvd_mul_left j n) div)
  obtain ⟨w,mem,nz,p,st⟩ := choose_lines weak (dvd_trans (dvd_mul_right n j) div)
  refine ⟨_,K,?_,pos,chosen_uniform c pos mem nz p st⟩
  intro x
  obtain ⟨f,⟨hf,used⟩,_⟩ := Covers.one.mp cover x
  have u : Possible a K (x-f) := ⟨0,by simpa using used⟩
  let v := K • offAt K (x-f) (w (x-f))
  apply Eq.trans _ (cover (x+v))
  simp only [count,one_smul]
  apply sum_congr rfl
  intro g hg
  rw [offset_match cover pos c mem nz p sp hf u g hg,add_sub_right_comm x v]

theorem periodic_anchors {F : Finset G} (hF : 0 ∈ F) (h : ∃ a, Covers F a 1) :
    ∃ b K, Covers F b 1 ∧ 0 < K ∧ Uniform b K := by
  obtain ⟨_,_,_,cover,hn,weak⟩ := weakly_periodic hF h
  exact collapse cover hn weak

/-! Passage between families of tiles and translation indicators. -/

lemma to_anchors {P : Finset G} {T : Set (Finset G)}
    (tr : ∀ A ∈ T, ∃ w : G, A = P.image (· + w))
    (one : ∀ c, ∃! A, A ∈ T ∧ c ∈ A) : ∃ a, Covers P a 1 := by
  classical
  choose w hw using tr
  let a := fun x => decide (∃ A : ↥T, w A A.property = x)
  refine ⟨a,Covers.one.mpr ?_⟩
  intro c
  obtain ⟨A,⟨ha,hc⟩,uniq⟩ := one c
  rw [hw A ha] at hc
  obtain ⟨f,hf,eq⟩ := mem_image.mp hc
  refine ⟨f,⟨hf,decide_eq_true ?_⟩,?_⟩
  · exact ⟨⟨A,ha⟩,by change w A ha = _; rw [← eq, add_sub_cancel_left]⟩
  · rintro g ⟨hg,hval⟩
    obtain ⟨⟨B,hb⟩,hb'⟩ := of_decide_eq_true hval
    change w B hb = c-g at hb'
    have beq : B = A := by
      apply uniq
      refine ⟨hb,?_⟩
      rw [hw B hb,hb']
      exact mem_image.mpr ⟨g,hg,by abel⟩
    subst B
    rw [hb'] at eq
    exact sub_eq_zero.mp (by calc
      g - f = c - (f + (c - g)) := by abel
      _ = 0 := by rw [eq,sub_self])

lemma from_anchors {F : Finset G} {a : G → Bool} {K : ℕ}
    (cover : Covers F a 1) (per : Uniform a K) :
    ∃ T : Set (Finset G), (∀ A ∈ T, ∃ w : G, A = F.image (· + w)) ∧
      (∀ c, ∃! A, A ∈ T ∧ c ∈ A) ∧
      ∀ v : G, ∀ A ∈ T, A.image (· + K • v) ∈ T := by
  let T := {A | ∃ w : G, a w = true ∧ A = F.image (· + w)}
  refine ⟨T,?_,?_,?_⟩
  · rintro A ⟨w,_,eq⟩
    exact ⟨w,eq⟩
  · intro c
    obtain ⟨f,⟨hf,ha⟩,uniq⟩ := Covers.one.mp cover c
    refine ⟨F.image (· + (c-f)), ⟨⟨_,ha,rfl⟩,mem_image.mpr ⟨f,hf,by abel⟩⟩,?_⟩
    rintro _ ⟨⟨w,hw,rfl⟩,hc⟩
    obtain ⟨g,hg,eq⟩ := mem_image.mp hc
    have wc : c-g = w := by rw [←eq, add_sub_cancel_left]
    have gf := uniq g ⟨hg, by rwa [wc]⟩
    rw [← gf,wc]
  · rintro v A ⟨w,hw,rfl⟩
    exact ⟨w+K • v,(per v w).trans hw,by simp only [image_image,Function.comp_def,add_assoc]⟩

/-- A finite nonempty subset of the integer plane which tiles by translations
has a translation tiling with a full lattice of periods. -/
theorem translation_periodicity {P : Finset G} (poly : P.Nonempty)
    (tiled : ∃ T : Set (Finset G), (∀ A ∈ T, ∃ w : G, A = P.image (· + w)) ∧
      ∀ c, ∃! A, A ∈ T ∧ c ∈ A) :
    ∃ (T : Set (Finset G)) (K : ℕ), 0 < K ∧
      (∀ A ∈ T, ∃ w : G, A = P.image (· + w)) ∧
      (∀ c, ∃! A, A ∈ T ∧ c ∈ A) ∧
      ∀ v : G, ∀ A ∈ T, A.image (· + K • v) ∈ T := by
  obtain ⟨z,hz⟩ := poly
  let F := P.image (· - z)
  have hF : 0 ∈ F := mem_image.mpr ⟨z,hz,sub_self _⟩
  obtain ⟨T,tr,one⟩ := tiled
  have ftr : ∀ A ∈ T, ∃ w : G, A = F.image (· + w) := by
    intro A ha
    obtain ⟨w,rfl⟩ := tr A ha
    refine ⟨z+w,?_⟩
    simp only [F,image_image,Function.comp_def,← add_assoc,sub_add_cancel]
  obtain ⟨_,K,cover,pos,per⟩ := periodic_anchors hF (to_anchors ftr one)
  obtain ⟨U,tu,eu,pu⟩ := from_anchors cover per
  refine ⟨U,K,pos,?_,eu,pu⟩
  intro A ha
  obtain ⟨w,rfl⟩ := tu A ha
  exact ⟨-z+w,by simp only [F,image_image,Function.comp_def,sub_eq_add_neg,add_assoc]⟩

lemma step_one : OMA.R_mse_100293_c2_R1.H1 := by
  intro P poly tiled
  obtain ⟨T,K,pos,tr,one,per⟩ := translation_periodicity poly.1 tiled
  exact ⟨T,K • east,nonzero_scale pos (by simp [east]),tr,one,per east⟩

end LatticeCover

theorem OMA.solution : OMA.R_mse_100293_c2_R1.H1 := LatticeCover.step_one
