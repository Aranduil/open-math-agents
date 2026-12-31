import OMAReductions.R_Green60_green_60_R4
/- 使用 OpenAI 数论库的对数微分和超域构造，部分辅助引理改编自 mo-504306.R3 的算术归约（Apache-2.0）。 -/

open Finset Module Filter
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields ArithmeticJacobian
open scoped Classical Pointwise
noncomputable section
namespace GreenGrowth
abbrev V := Finset (Fin 4)
abbrev I := Fin 5
def row (F : Type) [Field F] (s : V) : I → F :=
  Fin.cons 1 fun i => if i ∈ s then 1 else 0

@[simp] lemma first (F : Type) [Field F] (s : V) : row F s 0 = 1 := by simp [row]
@[simp] lemma rest (F : Type) [Field F] (s : V) (i : Fin 4) :
    row F s i.succ = if i ∈ s then 1 else 0 := by simp [row]

lemma vertices : Fintype.card V = 16 := by
  rw [Fintype.card_finset, Fintype.card_fin]
  rfl

lemma slice (F : Type) [Field F] (n : ℕ) (W : Submodule F (I → F))
    (h : finrank F W ≤ n) (S : Finset V) (hs : ∀ s ∈ S, row F s ∈ W) :
    2 * S.card ≤ 2 ^ n := by
  induction n generalizing W S with
  | zero =>
    have hw := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hmem
      have hz := hs s hmem
      rw [hw, Submodule.mem_bot] at hz
      simpa using congrFun hz 0
    simp [he]
  | succ n ih =>
    by_cases ht : S.card ≤ 1
    · have hh : 1 ≤ 2^n := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (lt_of_not_ge ht)
    obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ a ↔ i ∈ b) := by
      by_contra! hh
      exact hab (Finset.ext hh)
    obtain ⟨a,ha,b,hb,hab'⟩ : ∃ a ∈ S, ∃ b ∈ S, i ∈ a ∧ i ∉ b := by
      by_cases h : i ∈ a
      · exact ⟨a,ha,b,hb,h,by tauto⟩
      exact ⟨b,hb,a,ha,by tauto,h⟩
    let f := LinearMap.proj (R := F) (φ := fun _ : I => F) i.succ
    let g := f - LinearMap.proj (R := F) (φ := fun _ : I => F) 0
    have hf : W ⊓ LinearMap.ker f < W := by
      refine lt_of_le_not_ge inf_le_left fun hh => ?_
      have e := LinearMap.mem_ker.mp ((show row F a ∈ W ⊓ LinearMap.ker f from hh (hs a ha)).2)
      change row F a i.succ = 0 at e
      simp [hab'.1] at e
    have hg : W ⊓ LinearMap.ker g < W := by
      refine lt_of_le_not_ge inf_le_left fun hh => ?_
      have e := LinearMap.mem_ker.mp ((show row F b ∈ W ⊓ LinearMap.ker g from hh (hs b hb)).2)
      change row F b i.succ - row F b 0 = 0 at e
      simp [hab'.2] at e
    have h1 := ih _ (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hg).trans_le h))
      (S.filter fun s => i ∈ s) (by
        intro s hmem
        obtain ⟨hx,hy⟩ := mem_filter.mp hmem
        refine ⟨hs _ hx, LinearMap.mem_ker.mpr ?_⟩
        change row F s i.succ - row F s 0 = 0
        simp [hy])
    have h2 := ih _ (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hf).trans_le h))
      (S.filter fun s => i ∉ s) (by
        intro s hmem
        obtain ⟨hx,hy⟩ := mem_filter.mp hmem
        refine ⟨hs _ hx, LinearMap.mem_ker.mpr ?_⟩
        change row F s i.succ = 0
        simp [hy])
    rw [pow_succ]
    have := card_filter_add_card_filter_not (s := S) (fun s => i ∈ s)
    omega

lemma nextRow (w : V → ℝ) {n : ℕ} (hn : n ≤ 4) (r : Fin n → V)
    (hr : LinearIndependent ℚ (fun i => row ℚ (r i))) :
    ∃ s : V, LinearIndependent ℚ (fun i : Fin (n+1) => row ℚ ((Fin.cons s r : Fin (n+1) → V) i)) ∧
      2 * (univ.filter fun j => w s < w j).card ≤ 2^n ∧
      (∀ t : V, row ℚ t ∉ Submodule.span ℚ (Set.range fun i => row ℚ (r i)) → w t ≤ w s) ∧
      row ℚ s ∉ Submodule.span ℚ (Set.range fun i => row ℚ (r i)) := by
  let W := Submodule.span ℚ (Set.range fun i => row ℚ (r i))
  have hW : finrank ℚ W ≤ n := by
    simpa only [Fintype.card_fin] using! (finrank_range_le_card (R:=ℚ) (fun i => row ℚ (r i)))
  let T := univ.filter fun s => row ℚ s ∉ W
  have ht : T.Nonempty := by
    by_contra h
    have hl := slice ℚ n W hW univ (by
      intro s _
      by_contra hs
      exact h ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩)
    rw [card_univ, vertices] at hl
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  obtain ⟨s,hs,hmax⟩ := exists_max_image T w ht
  refine ⟨s, ?_, slice ℚ n W hW _ ?_, fun t ht => hmax t (mem_filter.mpr ⟨mem_univ _,ht⟩), (mem_filter.mp hs).2⟩
  · rw [show (fun i : Fin (n+1) => row ℚ ((Fin.cons s r : Fin (n+1) → V) i)) =
        Fin.cons (row ℚ s) (fun i => row ℚ (r i)) by
          funext i; cases i using Fin.cases <;> simp]
    exact hr.finCons (mem_filter.mp hs).2
  · intro j hj
    by_contra h
    exact (mem_filter.mp hj).2.not_ge (hmax j (mem_filter.mpr ⟨mem_univ _,h⟩))

lemma capWeight (w : V → ℝ) (a b : ℝ) (k : ℕ) (h : a ≤ b)
    (hk : (univ.filter fun j => a < w j).card ≤ k) :
    ∑ j, min (w j) b ≤ ∑ j, min (w j) a + (k:ℝ) * (b-a) := by
  have hh : ∑ j, min (w j) b ≤ ∑ j, (min (w j) a + if a < w j then b-a else 0) := by
    apply sum_le_sum
    intro j _
    split
    next hj => rw [min_eq_right hj.le]; linarith [min_le_right (w j) b]
    next hj => rw [min_eq_left (le_of_not_gt hj),min_eq_left ((le_of_not_gt hj).trans h),add_zero]
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sub_nonneg.mpr h)))

def mat (f : I → V) := Matrix.of fun i j => row ℚ (f i) j
abbrev Chart := {f : I → V // (mat f).det ≠ 0}

lemma avoid {n : ℕ} {r : Fin n → V} {a b : V}
    (h : row ℚ b ∉ Submodule.span ℚ (Set.range fun i : Fin (n+1) => row ℚ ((Fin.cons a r : Fin (n+1) → V) i))) :
    row ℚ b ∉ Submodule.span ℚ (Set.range fun i => row ℚ (r i)) := by
  intro he
  apply h
  exact (Submodule.span_mono (R:=ℚ) (by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,by simp⟩) : Submodule.span ℚ (Set.range fun i => row ℚ (r i)) ≤
      Submodule.span ℚ (Set.range fun i : Fin (n+1) => row ℚ ((Fin.cons a r : Fin (n+1) → V) i))) he

set_option maxHeartbeats 1500000 in
lemma greedy (w : V → ℝ) :
    ∃ f : Chart, ∀ j,
    5 * (∑ s, w s) + 11 * (w j - w (f.val 0)) ≤ 16 * ∑ i, w (f.val i) ∧
    ∀ l : ℝ, (∀ s, l ≤ w s) → (univ.filter fun s => l < w s).card ≤ 8 →
      5 * (∑ s, w s) + 11 * (w j - l) ≤ 16 * ∑ i, w (f.val i) := by
  obtain ⟨a,ha,ca,ma,na⟩ := nextRow w (n:=0) (by decide) ![] (linearIndependent_empty_type)
  obtain ⟨b,hb,cb,mb,nb⟩ := nextRow w (n:=1) (by decide) _ ha
  obtain ⟨c,hc,cc,mc,nc⟩ := nextRow w (n:=2) (by decide) _ hb
  obtain ⟨d,hd,cd,md,nd⟩ := nextRow w (n:=3) (by decide) _ hc
  obtain ⟨e,he,ce,me,ne⟩ := nextRow w (n:=4) (by decide) _ hd
  let f : I → V := ![e,d,c,b,a]
  have hf : (mat f).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    exact he
  have bound (s : V) : w s ≤ w a := by
    by_contra! h
    have := card_pos.mpr (show (univ.filter (fun j => w a < w j)).Nonempty from
      ⟨s,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    omega
  have ba := ma b (avoid nb)
  have cb' := mb c (avoid nc)
  have dc := mc d (avoid nd)
  have ed := md e (avoid ne)
  have top : ∑ j, min (w j) (w a) = ∑ j, w j :=
    sum_congr rfl fun j _ => min_eq_left (bound j)
  have h1 := capWeight w _ _ 1 ba (by omega)
  have h2 := capWeight w _ _ 2 cb' (by omega)
  have h3 := capWeight w _ _ 4 dc (by omega)
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h1 h2 h3
  have ss : ∑ i, w (f i) = w e + (w d + (w c + (w b + w a))) := by
    simp [f,Fin.sum_univ_succ]
  have last (l : ℝ) (hl : l ≤ w d) (hh : (univ.filter fun s => l < w s).card ≤ 8) :
      ∑ j, min (w j) (w d) ≤ 8 * l + 8 * w d := by
    have h4 := capWeight w _ _ 8 hl hh
    have h5 := sum_le_sum (s := univ) (fun j _ => min_le_right (w j) l)
    rw [sum_const,card_univ,vertices,nsmul_eq_mul] at h5
    norm_num only [Nat.cast_ofNat] at h4 h5
    linarith
  refine ⟨⟨f,hf⟩,fun j => ?_⟩
  simp only [ss,show f 0 = e from rfl]
  constructor
  · have h4 := last _ ed (by omega)
    linarith [bound j]
  · intro l hl hh
    have h4 := last l (hl d) hh
    linarith [bound j,hl e]

end GreenGrowth
end
open Finset Module Filter
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields ArithmeticJacobian
open scoped Classical Pointwise
noncomputable section
namespace GreenGrowth
def val {R : Type} [AddCommMonoid R] (x : I → R) (s : V) : R :=
  x 0 + ∑ i ∈ s, x i.succ

lemma val_sum {F : Type} [Field F] (x : I → F) (s : V) :
    val x s = ∑ i, row F s i * x i := by
  rw [Fin.sum_univ_succ,first,one_mul]
  simp [val,ite_mul]

def Clean (x : I → ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ p : ℕ, p.Prime → ¬ ∀ i, p ∣ x i) ∧ ∀ s, IsSquare (val x s)

lemma val_pos {x : I → ℕ} (hx : Clean x) (s : V) : 0 < val x s :=
  Nat.add_pos_left (hx.1 _) _

lemma div_few {x : I → ℕ} (hx : Clean x) (p : ℕ) (hp : p.Prime) :
    (univ.filter fun s => p ∣ val x s).card ≤ 8 := by
  letI : Fact p.Prime := ⟨hp⟩
  let L : (I → ZMod p) →ₗ[ZMod p] ZMod p :=
    ∑ i : I, (x i : ZMod p) • LinearMap.proj i
  have Lform (v : I → ZMod p) : L v = ∑ i, v i * x i := by
    simp [L, LinearMap.sum_apply, mul_comm]
  have hL : LinearMap.ker L < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun he => hx.2.1 p hp fun i => ?_
    have he' := LinearMap.mem_ker.mp (show Pi.single i 1 ∈ LinearMap.ker L by rw [he]; trivial)
    rw [Lform] at he'
    simpa [Pi.single_apply, ite_mul,ZMod.natCast_eq_zero_iff] using he'
  have hW := Submodule.finrank_lt_finrank_of_lt hL
  rw [finrank_top,finrank_pi,Fintype.card_fin] at hW
  have hcard := slice (ZMod p) 4 (LinearMap.ker L) (by omega)
    (univ.filter fun s => p ∣ val x s) (by
      intro s hs
      rw [LinearMap.mem_ker,Lform, ← val_sum (fun i => (x i : ZMod p))]
      have h := (ZMod.natCast_eq_zero_iff (val x s) p).mpr (mem_filter.mp hs).2
      simpa [val] using h)
  omega

open NumberField Real
abbrev P := Place ℚ
abbrev Fp := FinPlace ℚ
def wt (v : P) (n : ℕ) := -log (v.abv (n : ℚ))
lemma primeUnit (w : Fp) (n : ℕ) : w.abv n = 1 ↔ ¬ w.resPrime.val ∣ n := by
  simpa using (w.abv_eq_one_iff (n : 𝓞 ℚ)).trans (not_congr (w.natCast_mem n))

lemma wt_pos (w : Fp) (n : ℕ) : 0 ≤ wt (.fin w) n := by
  apply neg_nonneg.mpr
  apply Real.log_nonpos (w.abv.nonneg _)
  simpa using w.abv_le_one (n : 𝓞 ℚ)

lemma wt_dvd (w : Fp) {n : ℕ} (hn : n ≠ 0) (hd : w.resPrime.val ∣ n) :
    step (.fin w) ≤ wt (.fin w) n := by
  obtain ⟨k,hk⟩ := hd
  have h : w.abv n ≤ w.abv w.resPrime.val := by
    rw [hk,Nat.cast_mul,map_mul]
    exact mul_le_of_le_one_right (w.abv.nonneg _) (by simpa using w.abv_le_one (k : 𝓞 ℚ))
  have hh := Real.log_le_log (w.abv.pos (by exact_mod_cast hn)) h
  rw [w.abv_resPrime,Real.log_inv] at hh
  have hp : (0:ℝ) ≤ log w.resPrime.val := log_nonneg (by exact_mod_cast w.resPrime.property.one_le)
  exact (div_le_self hp (by exact_mod_cast w.e_pos : (1:ℝ) ≤ w.e)).trans (le_neg.mp hh)

lemma wt_sq (w : Fp) {n : ℕ} (hn : n ≠ 0) (hd : w.resPrime.val ∣ n) (hs : IsSquare n) :
    2 * step (.fin w) ≤ wt (.fin w) n := by
  obtain ⟨r,rfl⟩ := hs
  have hr : r ≠ 0 := left_ne_zero_of_mul hn
  have h := wt_dvd w hr ((w.resPrime.property.dvd_mul.mp hd).elim id id)
  unfold wt at *
  rw [Place.abv_fin,Nat.cast_mul,map_mul,Real.log_mul (w.abv.pos (by exact_mod_cast hr)).ne'
    (w.abv.pos (by exact_mod_cast hr)).ne']
  rw [Place.abv_fin] at h
  linarith

def detQ (f : Chart) : ℚ := (mat f.val).det
def loss (v : P) := ∑ f : Chart, |log (v.abv (detQ f))|
def forms (n : V → ℕ) (t : ℕ) (f : Chart) (i : I) : ℚ := (t : ℚ) * n (f.val i)
def jacQ (n : V → ℕ) (t : ℕ) (f : Chart) := detQ f / ∏ i, forms n t f i
def score (n : V → ℕ) (t : ℕ) (f : Chart) (v : P) :=
  log (v.abv (jacQ n t f)) - penalty v (forms n t f)
lemma score_le {n : V → ℕ} (hn : ∀ s, n s ≠ 0) {t : ℕ} (ht : t ≠ 0) (v : P) (f : Chart) :
    5 * wt v t + (∑ i, wt v (n (f.val i))) - penalty v (forms n t f) - loss v ≤
    score n t f v := by
  have hn' (s : V) : v.abv (n s) ≠ 0 := (v.abv.pos (by exact_mod_cast hn s)).ne'
  have ht' : v.abv t ≠ 0 := (v.abv.pos (by exact_mod_cast ht)).ne'
  have hq (i : I) : v.abv (forms n t f i) ≠ 0 := by
    rw [forms,map_mul]; exact mul_ne_zero ht' (hn' _)
  have hl : -loss v ≤ log (v.abv (detQ f)) := by
    rw [neg_le]
    exact (neg_le_abs _).trans (single_le_sum (f:=fun a : Chart => |log (v.abv (detQ a))|)
      (fun i _ => abs_nonneg _) (mem_univ f))
  unfold score jacQ wt
  rw [map_div₀,map_prod,log_div (v.abv.pos (show detQ f ≠ 0 from f.property)).ne'
    (prod_ne_zero_iff.mpr (fun i _ => hq i)),Real.log_prod (fun i _ => hq i)]
  simp only [forms,map_mul,log_mul ht' (hn' _),sum_add_distrib,sum_neg_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith

lemma localFin {x : I → ℕ} (hx : Clean x) {t : ℕ} (ht : t ≠ 0) (w : Fp) :
    ∃ f : Chart, 64 * wt (.fin w) t + 5 * (∑ s, wt (.fin w) (val x s)) +
      2 * wt (.fin w) (val x univ) - 16 * loss (.fin w) ≤ 16 * score (val x) t f (.fin w) := by
  let u (s : V) := wt (.fin w) (val x s)
  obtain ⟨f,hf⟩ := greedy u
  have hn (s) := (val_pos hx s).ne'
  have hcnt : (univ.filter fun s => 0 < u s).card ≤ 8 := by
    refine (card_le_card ?_).trans (div_few hx w.resPrime.val w.resPrime.property)
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra h
    have h1 := (mem_filter.mp hs).2
    simp [u, wt, (primeUnit _ _).mpr h] at h1
  have gain (s) := (hf s).2 0 (fun _ => wt_pos _ _) hcnt
  simp only [u,sub_zero] at gain
  have hbase := score_le hn ht (.fin w) f
  have hpen : penalty (.fin w) (forms (val x) t f) ≤ wt (.fin w) t ∨
      ∃ j, 2 * penalty (.fin w) (forms (val x) t f) ≤ wt (.fin w) (val x j) := by
    unfold penalty
    split
    · exact Or.inl (wt_pos w t)
    next he =>
      by_cases hd : w.resPrime.val ∣ t
      · exact Or.inl (wt_dvd w ht hd)
      push Not at he
      obtain ⟨j,hj⟩ := he
      right
      refine ⟨f.val j, wt_sq w (hn _) ?_ (hx.2.2 _)⟩
      by_contra h
      apply hj
      rw [forms,Place.abv_fin,map_mul,(primeUnit _ _).mpr hd,(primeUnit _ _).mpr h,one_mul]
  refine ⟨f,?_⟩
  rcases hpen with h|⟨j,h⟩
  · linarith only [hbase,h,gain univ,wt_pos w (val x univ)]
  · linarith only [hbase,h,gain univ,gain j,wt_pos w t,wt_pos w (val x j)]

lemma localInf {n : V → ℕ} (hn : ∀ s, n s ≠ 0) {t : ℕ} (ht : t ≠ 0)
    (w : InfinitePlace ℚ) :
    ∃ f : Chart, 80 * wt (.inf w) t + 5 * (∑ s, wt (.inf w) (n s)) -
      16 * loss (.inf w) ≤ 16 * score n t f (.inf w) := by
  obtain ⟨f,hf⟩ := greedy (fun s => wt (.inf w) (n s))
  have hbase := score_le hn ht (.inf w) f
  have h := (hf (f.val 0)).1
  simp only [penalty,step,ite_self,sub_zero] at hbase
  exact ⟨f,by linarith⟩
lemma splitSum (g : Place ℚ → ℝ) (S : Finset (FinPlace ℚ))
    (h : ∀ w, w ∉ S → g (.fin w) = 0) :
    ∑ᶠ v, g v = g (.inf default) + ∑ w ∈ S, g (.fin w) := by
  have hs : Function.support (fun w => g (.fin w)) ⊆ ↑S :=
    fun w hw => by_contra (fun hn => hw (h w hn))
  have hg : Function.HasFiniteSupport g := by
    change {v | g v ≠ 0}.Finite
    exact eventually_cofinite.mp (Place.eventually_iff_fin.mpr
      (eventually_cofinite.mpr (S.finite_toSet.subset hs) : ∀ᶠ w in cofinite, g (.fin w) = 0))
  rw [Place.finsum_split hg, Fintype.sum_unique, finsum_eq_sum_of_support_subset _ hs]

lemma realInf (r : ℚ) : (Place.inf (default : InfinitePlace ℚ)).abv r = |(r : ℝ)| := by
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  simpa only [Rat.cast_id] using! (default : InfinitePlace ℚ).map_ratCast r

def C₀ := ∑ᶠ v : P, loss v

lemma weight_sum (n : ℕ) (S : Finset Fp) (h : ∀ w, w ∉ S → w.abv n = 1) :
    ∑ w ∈ S, wt (.fin w) n = log n := by
  have hp : ∑ᶠ v : P, log (v.abv n) = 0 := by
    simpa only [Place.rat_weight,one_mul] using Place.product_formula (n : ℚ)
  rw [splitSum _ S (fun w hw => by rw [Place.abv_fin,h _ hw,log_one]),
    realInf,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at hp
  unfold wt
  rw [sum_neg_distrib]
  linarith

set_option maxHeartbeats 1100000 in
lemma globalScore {x : I → ℕ} (hx : Clean x) {t : ℕ} (ht : t ≠ 0) :
    ∃ sel : P → Chart, 2 * log (val x univ : ℕ) - 16 * log t - 16 * C₀ ≤
    16 * ∑ᶠ v : P, score (val x) t (sel v) v := by
  choose f hf using fun w => localFin hx ht w
  choose g hg using fun w => localInf (fun s => (val_pos hx s).ne') ht w
  let sel : P → Chart
    | .fin w => f w
    | .inf w => g w
  refine ⟨sel,?_⟩
  have good : ∀ᶠ w : Fp in cofinite, w.abv t = 1 ∧ (∀ s, w.abv (val x s : ℕ) = 1) ∧
      ∀ a : Chart, w.abv (detQ a) = 1 :=
    (Place.eventually_iff_fin.mp (Place.eventually_one (show (t:ℚ) ≠ 0 by exact_mod_cast ht))).and
      ((Filter.eventually_all.mpr fun s => Place.eventually_iff_fin.mp (Place.eventually_one
        (show ((val x s : ℕ):ℚ) ≠ 0 by exact_mod_cast (val_pos hx s).ne'))).and
        (Filter.eventually_all.mpr fun a => Place.eventually_iff_fin.mp
          (Place.eventually_one (show detQ a ≠ 0 from a.property))))
  let S := (eventually_cofinite.mp good).toFinset
  have out (w) (hw : w ∉ S) : w.abv t = 1 ∧ (∀ s, w.abv (val x s : ℕ) = 1) ∧
      ∀ a : Chart, w.abv (detQ a) = 1 :=
    by_contra fun hn => hw ((eventually_cofinite.mp good).mem_toFinset.mpr hn)
  have hout (w : Fp) (hw : w ∉ S) : score (val x) t (sel (.fin w)) (.fin w) = 0 := by
    obtain ⟨hu,hv,hd⟩ := out w hw
    have hy (a : Chart) (i : I) : w.abv (forms (val x) t a i) = 1 := by
      simp only [forms,map_mul,hu,hv,one_mul]
    simp only [score,penalty,jacQ,Place.abv_fin,map_div₀,map_prod,hd,hy,
      prod_const_one,div_one,log_one,forall_const,ite_true,sub_zero]
  have hloss (w : Fp) (hw : w ∉ S) : loss (.fin w) = 0 := by
    exact sum_eq_zero fun a _ => by rw [Place.abv_fin,(out w hw).2.2 a,log_one,abs_zero]
  rw [splitSum _ S hout,C₀,splitSum _ S hloss]
  have hsum := sum_le_sum (s := S) fun w _ => hf w
  have hval (s) := weight_sum (val x s) S (fun w hw => (out w hw).2.1 s)
  have htot : (∑ w ∈ S, ∑ s, wt (.fin w) (val x s)) = ∑ s, log (val x s : ℕ) := by
    rw [sum_comm]; simp only [hval]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,htot,hval,
    weight_sum t S (fun w hw => (out w hw).1)] at hsum
  have ab (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg _)
  have hinf := hg default
  simp only [wt,realInf,Rat.cast_natCast, ab, sum_neg_distrib] at hinf
  dsimp only [sel]
  linarith only [hinf,hsum]
end GreenGrowth
end
open Finset Module Filter
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields ArithmeticJacobian
open scoped Classical Pointwise Matrix
noncomputable section
namespace GreenGrowth
open IntermediateField
abbrev Poly := MvPolynomial I ℚ
abbrev T := Finset {p : Poly // p ≠ 0} × ℕ
abbrev U := Ultrafilter.of (atTop : Filter T)
abbrev World := Ultrafield U (fun _ => ℚ)
def project : (T → ℚ) →ₐ[ℚ] World :=
  (Ultrafield.mk (u := U) (F := fun _ => ℚ)).toRatAlgHom

lemma algInd (q : I → T → ℚ) (h : ∀ p : Poly, p ≠ 0 →
    ∀ᶠ m in U, MvPolynomial.eval (fun i => q i m) p ≠ 0) :
    AlgebraicIndependent ℚ (fun i => project (q i)) := by
  rw [algebraicIndependent_iff]
  intro p he
  by_contra hp
  rw [← MvPolynomial.comp_aeval_apply] at he
  have hev : ∀ᶠ m in U, MvPolynomial.aeval q p m = 0 := Ultrafield.mk_eq_zero.mp he
  obtain ⟨m,hm,hn⟩ := (hev.and (h p hp)).exists
  apply hn
  have e := MvPolynomial.comp_aeval_apply q (Pi.evalAlgHom ℚ (fun _ : T => ℚ) m) p
  rw [MvPolynomial.aeval_eq_eval] at e
  exact e.symm.trans hm

variable {K : Type} [Field K] [CharZero K]

lemma detVal {X : I → K} (b : Basis I K Ω[K⁄ℚ]) (hb : ∀ i, b i = KaehlerDifferential.D ℚ K (X i))
    (f : Chart) :
    b.det (fun i => dlog ℚ (val X (f.val i))) =
      (detQ f : K) / ∏ i, val X (f.val i) := by
  have hm : b.toMatrix (fun i => KaehlerDifferential.D ℚ K (val X (f.val i))) =
      (Rat.castHom K).mapMatrix (mat f.val)ᵀ := by
    ext i j
    rw [Basis.toMatrix_apply, val, map_add, map_sum]
    simp only [← hb, map_add, map_sum, Finsupp.add_apply, Basis.repr_self, Finsupp.finsetSum_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply, mat,Matrix.of_apply]
    cases i using Fin.cases with
    | zero => simp [Finsupp.single_apply]
    | succ k => simp [Finsupp.single_apply]
  unfold dlog
  rw [AlternatingMap.map_smul_univ,smul_eq_mul,Basis.det_apply,hm,← RingHom.map_det,
    Matrix.det_transpose, prod_inv_distrib,div_eq_mul_inv,mul_comm]
  rfl

lemma generators {T : Type} (x : T → World) :
    let K := adjoin ℚ (Set.range x)
    let y : T → K := fun j => ⟨x j,subset_adjoin _ _ (Set.mem_range_self j)⟩
    adjoin ℚ (Set.range y) = ⊤ := by
  intro K y
  let _ : Algebra ℚ K := K.algebra'
  have h : IntermediateField.map K.val (adjoin ℚ (Set.range y)) = K := by
    rw [adjoin_map,← Set.range_comp]
    rfl
  apply eq_top_iff.mpr
  intro a _
  have ha : K.val a ∈ IntermediateField.map K.val (adjoin ℚ (Set.range y)) := by
    rw [h]
    exact a.property
  obtain ⟨b,hb,he⟩ := ha
  exact K.val.injective he ▸ hb
lemma isEval (φ : K →ₐ[ℚ] World) (ev : K → T → ℚ) (he : ∀ t, project (ev t) = φ t) :
    IsEval (F := fun _ => ℚ) U ev where
  zero := Ultrafield.mk_eq_zero.mp (show project (ev 0) = 0 by rw [he, map_zero])
  one := Ultrafield.mk_eq_mk.mp (show project (ev 1) = project 1 by rw [he,map_one,map_one])
  add x y := Ultrafield.mk_eq_mk.mp (show project (ev (x+y)) = project (ev x + ev y) by
    rw [he,map_add,map_add,he,he])
  mul x y := Ultrafield.mk_eq_mk.mp (show project (ev (x*y)) = project (ev x * ev y) by
    rw [he,map_mul,map_mul,he,he])

def tuple (x : I → ℕ) (t : ℕ) (i : I) : ℚ := (t : ℚ) * x i

lemma map_val (φ : K →ₐ[ℚ] World) (X : I → K) (x : T → I → ℕ) (t : T → ℕ)
    (hp : ∀ i, project (fun m => tuple (x m) (t m) i) = φ (X i)) (s : V) :
    project (fun m => (t m : ℚ) * (val (x m) s : ℕ)) = φ (val X s) := by
  let a (i : I) (m : T) := tuple (x m) (t m) i
  have h : (fun m => (t m : ℚ) * (val (x m) s : ℕ)) = val a s := by
    funext m
    simp only [tuple,val,Pi.add_apply,Finset.sum_apply,a,Nat.cast_add,Nat.cast_sum,
      mul_add,Finset.mul_sum]
  rw [h]
  simp only [val,map_sum,map_add,a,hp]

lemma map_jac (φ : K →ₐ[ℚ] World) (X : I → K) (x : T → I → ℕ) (t : T → ℕ)
    (hp : ∀ i, project (fun m => tuple (x m) (t m) i) = φ (X i)) (f : Chart) :
    project (fun m => jacQ (val (x m)) (t m) f) =
      φ ((detQ f : K) / ∏ i, val X (f.val i)) := by
  let a (i : I) (m : T) := (t m : ℚ) * (val (x m) (f.val i) : ℕ)
  have h : (fun m => jacQ (val (x m)) (t m) f) =
      ((fun _ : T => detQ f) / ∏ i, a i) := by
    funext m
    simp only [Pi.div_apply,Finset.prod_apply,jacQ,forms,a]
  rw [h]
  refine (Ultrafield.mk_div (u := U) (F := fun _ => ℚ) (fun _ : T => detQ f) (∏ i, a i)).trans ?_
  change project (fun _ : T => detQ f) / project (∏ i, a i) = _
  have hq : project (fun _ : T => detQ f) = (detQ f : World) := project.commutes _
  rw [hq,map_prod,map_div₀,map_ratCast,map_prod]
  exact congrArg (fun z => (detQ f : World) / z)
    (prod_congr rfl (fun i _ => map_val φ X x t hp (f.val i)))

set_option maxHeartbeats 1200000 in
lemma applyJac [Algebra.EssFiniteType ℚ K] (hj : BoundedDegreeJacobianBound)
    (X : I → K) (hx : IsTranscendenceBasis ℚ X)
    (x : T → I → ℕ) (t : T → ℕ) (hc : ∀ m, Clean (x m)) (ht : ∀ m, 0 < t m)
    (φ : K →ₐ[ℚ] World) (hp : ∀ i, project (fun m => tuple (x m) (t m) i) = φ (X i))
    (ev : K → T → ℚ) (he : ∀ z, project (ev z) = φ z)
    (H : T → ℝ) (hL : Tendsto H U atTop)
    (hh : ∀ z, ∃ C, ∀ᶠ m in U, height (ev z m) ≤ C * H m) :
    ∀ᶠ m in U, ∀ sel : P → Chart, (∑ᶠ v : P, score (val (x m)) (t m) (sel v) v) ≤
      (1/32 : ℝ) * H m := by
  let b := kaehlerBasis hx
  let y (f : Chart) (i : I) := val X (f.val i)
  let J (f : Chart) := (detQ f : K) / ∏ i, y f i
  have hy (f i) : y f i ≠ 0 := by
    apply mt (congrArg φ)
    rw [map_zero,show y f i = val X (f.val i) from rfl,← map_val φ X x t hp]
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun m =>
      mul_ne_zero (by exact_mod_cast (ht m).ne') (by exact_mod_cast (val_pos (hc m) _).ne'))
  have hd (f) : J f = b.det (fun i => dlog ℚ (y f i)) :=
    (detVal b (kaehlerBasis_apply hx) f).symm
  have hn (f) : J f ≠ 0 := div_ne_zero (by exact_mod_cast (show detQ f ≠ 0 from f.property))
    (prod_ne_zero_iff.mpr fun i _ => hy f i)
  letI : Nonempty Chart := ⟨(greedy (fun _ => 0)).choose⟩
  have h := hj (isEval φ ev he) ⟨1,fun _ => (Module.finrank_self ℚ).le⟩ hL hh b y hy J hd hn
    (show (0:ℝ) < 1/32 by norm_num)
  have h1 : ∀ᶠ m in U, ∀ f i, ev (y f i) m = forms (val (x m)) (t m) f i :=
    Filter.eventually_all.mpr fun f => Filter.eventually_all.mpr fun i =>
      Ultrafield.mk_eq_mk.mp ((he _).trans (map_val φ X x t hp (f.val i)).symm)
  have h2 : ∀ᶠ m in U, ∀ f, ev (J f) m = jacQ (val (x m)) (t m) f :=
    Filter.eventually_all.mpr fun f =>
      Ultrafield.mk_eq_mk.mp ((he _).trans (map_jac φ X x t hp f).symm)
  filter_upwards [h,h1,h2] with m hm h1 h2 sel
  simpa only [score,h1,h2, Place.rat_weight,one_mul,Rat.numberField_discr,
    Int.cast_one,abs_one,Real.log_one,zero_div,zero_add] using hm sel

lemma maxVal {x : I → ℕ} (i : I) : x i ≤ val x univ := by
  cases i using Fin.cases with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    exact Nat.le_add_left_of_le (single_le_sum (f:=fun j : Fin 4 => x j.succ) (fun _ _ => Nat.zero_le _) (mem_univ i))

open Real
set_option maxHeartbeats 1400000 in
lemma impossible (hj : BoundedDegreeJacobianBound)
    (x : T → I → ℕ) (t : T → ℕ) (hc : ∀ m, Clean (x m)) (ht : ∀ m, 0 < t m)
    (hb : ∀ m, t m ^ 32 ≤ val (x m) univ) (hg : ∀ m, m.2 ≤ val (x m) univ)
    (ha : AlgebraicIndependent ℚ (fun i => project (fun m => tuple (x m) (t m) i))) : False := by
  let B (m : T) := val (x m) univ
  have hB (m) : 0 < B m := val_pos (hc m) _
  let H (m : T) := log (B m)
  have hL : Tendsto H U atTop := by
    have h : Tendsto B atTop atTop := by
      refine tendsto_atTop.mpr fun n => ?_
      filter_upwards [eventually_ge_atTop ((∅,n) : T)] with m hm
      exact hm.2.trans (hg m)
    exact (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)).mono_left (Ultrafilter.of_le _)
  let Y (i : I) := project (fun m => tuple (x m) (t m) i)
  let K := adjoin ℚ (Set.range Y)
  let X : I → K := fun i => ⟨Y i,subset_adjoin _ _ (Set.mem_range_self i)⟩
  have ht' : adjoin ℚ (Set.range X) = ⊤ := generators Y
  have hfg : (⊤ : IntermediateField ℚ K).FG := by
    use univ.image X
    simpa only [coe_image,coe_univ,Set.image_univ] using ht'
  let _ : Algebra.EssFiniteType ℚ K := fg_top_iff.mp hfg
  have hx : IsTranscendenceBasis ℚ X := tb_iff.mpr ⟨ha.of_comp K.val, by rw [ht',eq_top_iff]; exact le_acl _⟩
  let ev (z : K) := Ultrafield.rep (K.val z)
  have he (z : K) : project (ev z) = K.val z := Ultrafield.mk_rep _
  have halg : Algebra.IsAlgebraic ℚ ℚ := inferInstance
  have hK : K.toSubfield ≤ @Ultrafield.bddHeight T U (fun _ => ℚ) _ _ _ (fun _ => halg) hL := by
    apply adjoin_le_subfield
    · rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ _
    rintro _ ⟨i,rfl⟩
    change ∃ C, ∀ᶠ m in U, height ((Y i).rep m) ≤ C * H m
    refine ⟨2,?_⟩
    filter_upwards [Ultrafield.eventually_rep_mk U (F := fun _ => ℚ)
      (fun m => tuple (x m) (t m) i)] with m hm
    change (Y i).rep m = tuple (x m) (t m) i at hm
    rw [hm]
    change height (tuple (x m) (t m) i) ≤ 2 * log (B m)
    rw [show tuple (x m) (t m) i = ((↑(t m * x m i) : ℤ) : ℚ) by simp [tuple],
      height_intCast,Int.norm_eq_abs,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),
      ← Nat.cast_ofNat (R:=ℝ) (n:=2),← log_pow]
    apply log_le_log (by positivity)
    have hh : t m ≤ B m := (Nat.le_self_pow (by decide : 32 ≠ 0) _).trans (hb m)
    rw [sq]
    exact max_le (by exact_mod_cast Nat.mul_pos (hB m) (hB m))
      (by exact_mod_cast Nat.mul_le_mul hh (maxVal (x:=x m) i))
  have h := applyJac hj X hx x t hc ht K.val (fun _ => rfl) ev he H hL (fun z => hK z.property)
  obtain ⟨m,hm,hl⟩ := (h.and (hL.eventually (eventually_gt_atTop (16*C₀)))).exists
  obtain ⟨sel,hsel⟩ := globalScore (hc m) (ht m).ne'
  have hlog : (32:ℝ)*log (t m) ≤ H m := by
    have h' := Real.log_le_log (by exact_mod_cast pow_pos (ht m) 32 : (0:ℝ) < (t m:ℝ)^32)
      (by exact_mod_cast hb m : (t m:ℝ)^32 ≤ B m)
    rw [Real.log_pow] at h'
    simpa only [Nat.cast_ofNat] using h'
  change 2 * H m - 16 * log (t m) - 16 * C₀ ≤ _ at hsel
  linarith only [hm sel,hl,hsel,hlog]

theorem obstruction (hj : BoundedDegreeJacobianBound) :
    ∃ (p : Poly) (L : ℕ), p ≠ 0 ∧ ∀ x : I → ℕ, Clean x → L ≤ val x univ →
      ∀ t : ℕ, 0 < t → t^32 ≤ val x univ → MvPolynomial.eval (tuple x t) p = 0 := by
  by_contra! hn
  let prodP (m : T) : Poly := ∏ p ∈ m.1, p.val
  have hp (m : T) : prodP m ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
  choose x hc hg t ht hb hv using fun m : T => hn (prodP m) m.2 (hp m)
  refine impossible hj x t hc ht hb hg (algInd _ ?_)
  intro p h
  have he : ∀ᶠ m in U, (({⟨p,h⟩},0) : T) ≤ m :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  filter_upwards [he] with m hm
  have hmem : (⟨p,h⟩ : {p : Poly // p ≠ 0}) ∈ m.1 :=
    (show ({⟨p,h⟩} : Finset {p : Poly // p ≠ 0}) ⊆ m.1 from hm.1) (mem_singleton_self _)
  have hv' := hv m
  unfold prodP at hv'
  rw [map_prod] at hv'
  exact prod_ne_zero_iff.mp hv' _ hmem
end GreenGrowth
end
theorem OMA.solution : OMA.R_Green60_green_60_R4.H2 := GreenGrowth.obstruction
