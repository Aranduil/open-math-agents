import OMAStatements.S_mo_432133_c2
-- Earlier partial proof by: gemini-4-neon-xhigh
open OMA.S_mo_432133_c2

/-!
## A multiscale entropy argument for the diameter bound

For a list of generators, retain entries independently at rate p and add them.
The law of the sum is mass. The increase in entropy from one extra entry is gain.

* efficient chooses a list of length M n by maximizing the sum of entropies at
  finitely many dyadic rates. Single-entry exchanges and a telescoping estimate
  give a simultaneous upper bound on total gain for every generator.
* robust_exists uses the distance to a far point. Averaging over a small set of
  positions leaves a large distance increment somewhere. Blocking lets us find
  one generator detectable even after any bounded number of positions is ignored.
* Robust.test averages those detecting functions to keep every coordinate
  influence small. The functions change sign under the chosen generator.
* Comparison.tensor controls high moments of the resulting smoothed function.
  It uses a scalar comparison with an error quadratic in the coordinate energy.
  Truncating the centered expansion and bounding the rest by its second moment
  gives miss_small. The rare event where the function is nonpositive therefore
  distinguishes the noisy sum from its translate and gives level_gain.
* costly adds the gains. The parameters in choose_scales make their sum exceed
  the upper bound, independently of the cardinality of the blocking set.
-/

namespace BlockDiam

variable {n t : ℕ}
abbrev V (n : ℕ) := Fin n → ZMod 2

def Reach (A : Finset (V n)) (v : V n) (r : ℕ) : Prop :=
  ∃ l : List (V n), l.length ≤ r ∧ (∀ x ∈ l, x ∈ A) ∧ l.sum = v

theorem scaleReduction
    (bound : ∀ k : ℕ, 0 < k → ∃ t C : ℕ, ∀ n : ℕ,
      ∀ A : Finset (V n), IsBlocking n t A → ∀ v : V n,
        ∃ r, Reach A v r ∧ k * r ≤ n + C) :
    type_of% @OMA.S_mo_432133_c2.main := by
  intro ε hε
  have hscale : ∃ k : ℕ, 2 < ε * k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    exact ⟨k, by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hk⟩
  obtain ⟨k, hk⟩ := hscale
  have hk0 : 0 < k := by
    by_contra! hn
    norm_num [Nat.eq_zero_of_le_zero hn] at hk
  obtain ⟨t, C, hC⟩ := bound k hk0
  refine ⟨t, C, ?_⟩
  intro n hn A hA v
  obtain ⟨r, ⟨l, hl, hlA, hsum⟩, hr⟩ := hC n A hA v
  have hsmall : (r : ℝ) < ε * n := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k : ℝ) by positivity)
    calc
      (k : ℝ) * r ≤ n + (C : ℝ) := by exact_mod_cast hr
      _ < 2 * (n : ℝ) := by linarith [show (C : ℝ) < n by exact_mod_cast hn]
      _ ≤ ε * k * n := mul_le_mul_of_nonneg_right hk.le (by positivity)
      _ = k * (ε * n) := by ring
  exact ⟨r, l, hsmall, hl, hlA, hsum⟩


variable {A : Finset (V n)}

lemma matchTests (hA : IsBlocking n t A) {ι : Type} [Fintype ι]
    (hi : Fintype.card ι ≤ t) (f : ι → V n →ₗ[ZMod 2] ZMod 2) (v : V n) :
    ∃ x ∈ A, ∀ i, f i x = f i v := by
  let F : V n →ₗ[ZMod 2] (ι → ZMod 2) := LinearMap.pi f
  have hr := F.finrank_range_add_finrank_ker
  have hd := Submodule.finrank_le F.range
  rw [show Module.finrank (ZMod 2) (V n) = n by
    simp [V]] at hr
  rw [Module.finrank_pi] at hd
  obtain ⟨x, hx, hk⟩ := hA F.ker (Nat.sub_le_iff_le_add.mpr (hr.ge.trans (Nat.add_le_add_right (hd.trans hi) _))) v
  have heq := LinearMap.mem_ker.mp hk
  rw [map_sub, sub_eq_zero] at heq
  exact ⟨x, hx, fun i => congrFun heq i⟩

lemma escape (hA : IsBlocking n t A) {ι : Type} [Fintype ι]
    (hi : Fintype.card ι ≤ t) (U : ι → Submodule (ZMod 2) (V n))
    (v : V n) (hv : ∀ i, v ∉ U i) : ∃ a ∈ A, ∀ i, a ∉ U i := by
  choose f hne hker using fun i => Submodule.exists_le_ker_of_notMem (hv i)
  obtain ⟨a, ha, heq⟩ := matchTests hA hi f v
  exact ⟨a, ha, fun i h => hne i ((heq i).symm.trans (LinearMap.mem_ker.mp (hker i h)))⟩

lemma basisIn (ht : 0 < t) (hA : IsBlocking n t A) :
    ∃ b : Module.Basis (Fin n) (ZMod 2) (V n), ∀ i, b i ∈ A := by
  classical
  have hs : Submodule.span (ZMod 2) (A : Set (V n)) = ⊤ := by
    refine top_unique fun v _ => ?_
    by_contra hv
    obtain ⟨x,hx,h⟩ := escape hA (ι := Unit) (by simpa using Nat.succ_le_of_lt ht)
      (fun _ => Submodule.span (ZMod 2) (A : Set (V n))) v (fun _ => hv)
    exact h () (Submodule.subset_span hx)
  obtain ⟨s, hsA, hsp, hli⟩ := exists_linearIndependent (ZMod 2) (A : Set (V n))
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range ((↑) : s → V n)) := by
    rw [Subtype.range_val, hsp, hs]
  let b := Module.Basis.mk hli htop
  have hc : Fintype.card s = n := by
    rw [← Module.finrank_eq_card_basis b]
    simp [V]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  simp only [b, Module.Basis.mk_apply]
  exact hsA (e.symm i).property

lemma ztwo (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

variable (b : Module.Basis (Fin n) (ZMod 2) (V n))

lemma coordSum (s : Finset (Fin n)) (i : Fin n) :
    b.coord i (∑ j ∈ s, b j) = if i ∈ s then 1 else 0 := by
  rw [map_sum]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  simp

lemma matchCoords (hA : IsBlocking n t A) (s : Finset (Fin n)) (hs : s.card ≤ t)
    (v : V n) : ∃ a ∈ A, ∀ i ∈ s, b.coord i a = b.coord i v := by
  obtain ⟨a, ha, he⟩ := matchTests hA (ι := s) (by simpa using hs)
    (fun i => b.coord i.val) v
  exact ⟨a, ha, fun i hi => he ⟨i, hi⟩⟩

lemma largeSupport (hA : IsBlocking n t A) (s : Finset (Fin n)) (hs : t ≤ s.card) :
    ∃ a ∈ A, t ≤ (s.filter (fun i => b.coord i a = 1)).card := by
  obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq hs
  obtain ⟨a, ha, he⟩ := matchCoords b hA u hcard.le (∑ i ∈ u, b i)
  refine ⟨a, ha, hcard ▸ ?_⟩
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨hu hi, by rw [he i hi, coordSum, if_pos hi]⟩


lemma reachBasisSum (hb : ∀ i, b i ∈ A) (s : Finset (Fin n)) :
    Reach A (∑ i ∈ s, b i) s.card := by
  refine ⟨s.toList.map b, by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hb i
  · simp

lemma Reach.add {v w : V n} {r s : ℕ} (hv : Reach A v r) (hw : Reach A w s) :
    Reach A (v + w) (r + s) := by
  obtain ⟨l, hl, hlA, rfl⟩ := hv
  obtain ⟨m, hm, hmA, rfl⟩ := hw
  refine ⟨l ++ m, by simpa using Nat.add_le_add hl hm, ?_, by simp⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hlA a) (hmA a)

lemma Reach.single {a : V n} (ha : a ∈ A) : Reach A a 1 :=
  ⟨[a], by simp, by simpa, by simp⟩

lemma Reach.zero : Reach A 0 0 := ⟨[], by simp, by simp, by simp⟩

lemma basicWalk (ht : 0 < t) (hA : IsBlocking n t A) (v : V n) :
    ∃ r, Reach A v r ∧ r ≤ n := by
  obtain ⟨b, hb⟩ := basisIn ht hA
  let S := Finset.univ.filter (fun i => b.coord i v = 1)
  have h : ∑ i ∈ S, b i = v := by
    apply b.ext_elem
    intro i
    change b.coord i _ = b.coord i _
    rw [coordSum]
    rcases ztwo (b.coord i v) with hi | hi <;> simp [S, -Module.Basis.coord_apply, hi]
  refine ⟨S.card, h ▸ reachBasisSum b hb S, ?_⟩
  simpa using S.card_le_univ


/-- A cover by at most t subspaces extends to the whole space. -/
lemma extendCover (hA : IsBlocking n t A) {ι : Type} [Fintype ι] (hi : Fintype.card ι ≤ t)
    (U : ι → Submodule (ZMod 2) (V n)) (h : ∀ a ∈ A, ∃ i, a ∈ U i) (v : V n) :
    ∃ i, v ∈ U i := by
  by_contra! hv
  obtain ⟨a, ha, hn⟩ := escape hA hi U v hv
  obtain ⟨i, hi⟩ := h a ha
  exact hn i hi

lemma Reach.mem_span {v : V n} {r : ℕ} (h : Reach A v r)
    (U : Submodule (ZMod 2) (V n)) (hu : ∀ a ∈ A, a ∈ U) : v ∈ U := by
  obtain ⟨l, hlen, hA, rfl⟩ := h
  clear hlen
  induction l with
  | nil => exact U.zero_mem
  | cons x l ih =>
    rw [List.sum_cons]
    exact U.add_mem (hu x (hA x (by simp))) (ih fun a ha => hA a (by simp [ha]))

lemma reachOfSpan (S : Finset (V n)) (hs : S ⊆ A)
    {v : V n} (hv : v ∈ Submodule.span (ZMod 2) (S : Set (V n))) :
    Reach A v S.card := by
  classical
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hv
  let D := S.filter fun x => f x = 1
  refine ⟨D.toList, by simpa using (Finset.filter_subset (fun x => f x = 1) S |>
    Finset.card_le_card), ?_, ?_⟩
  · intro x hx
    have hxD : x ∈ D := by simpa using hx
    exact hs (Finset.mem_filter.mp hxD).1
  · rw [Finset.sum_toList]
    change ∑ x ∈ S with f x = 1, x = v
    rw [Finset.sum_filter, ← hf]
    apply Finset.sum_congr rfl
    intro x _
    rcases ztwo (f x) with h | h <;> simp [h]

lemma finiteGroups {α : Type} [DecidableEq α] (B : Finset α)
    {q m : ℕ} (hq : 0 < q) (h : B.card ≤ q * m) :
    ∃ c : α → Fin q,
      ∀ j, (B.filter (fun b => c b = j)).card ≤ m := by
  classical
  have hc : Fintype.card B ≤ Fintype.card (Fin q × Fin m) := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let c (b : α) : Fin q := if hb : b ∈ B then (e ⟨b,hb⟩).1 else ⟨0,hq⟩
  refine ⟨c, ?_⟩
  intro j
  let D := B.filter (fun b => c b = j)
  let f : D → Fin m := fun x => (e ⟨x.val, (Finset.mem_filter.mp x.property).1⟩).2
  have hf : Function.Injective f := by
    intro x y hxy
    obtain ⟨hx,hcx⟩ := Finset.mem_filter.mp x.property
    obtain ⟨hy,hcy⟩ := Finset.mem_filter.mp y.property
    simp only [c, dif_pos hx, dif_pos hy] at hcx hcy
    have he : e ⟨x.val,hx⟩ = e ⟨y.val,hy⟩ := Prod.ext (hcx.trans hcy.symm) hxy
    exact Subtype.ext (congrArg (fun z : B => z.val) (e.injective he))
  simpa [D] using Fintype.card_le_of_injective f hf

lemma Reach.mono {v : V n} {r q : ℕ} (h : Reach A v r) (hle : r ≤ q) : Reach A v q := by
  obtain ⟨l,hl,ha,hs⟩ := h
  exact ⟨l,hl.trans hle,ha,hs⟩

lemma addZeroTwo (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

lemma twoSame (x : V n) : x+x=0 := by
  ext i
  exact addZeroTwo (x i)

end BlockDiam
namespace BlockDiam
noncomputable section
open scoped Classical
variable {n : ℕ} {p q : ℝ}

/-- Flip in direction a with probability p. -/
def flip (p : ℝ) (a : V n) (f : V n → ℝ) (x : V n) :=
  (1-p)*f x + p*f (x+a)

def noise (p : ℝ) : List (V n) → (V n → ℝ) → V n → ℝ
  | [], f => f
  | a::l, f => noise p l (flip p a f)

def mass (l : List (V n)) (p : ℝ) : V n → ℝ :=
  noise p l (fun x => if x = 0 then 1 else 0)

structure Law (P : V n → ℝ) : Prop where
  pos : ∀ x, 0 ≤ P x
  total : ∑ x, P x = 1

lemma endTwo (x a : V n) : x+a+a=x := by rw [add_assoc,twoSame,add_zero]

lemma flip_comm (a b : V n) (f : V n → ℝ) :
    flip p a (flip q b f) = flip q b (flip p a f) := by
  funext x
  simp only [flip,add_right_comm x a b]
  ring

lemma noise_flip (l : List (V n)) (a : V n) (f : V n → ℝ) :
    noise p l (flip q a f) = flip q a (noise p l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    rw [noise,flip_comm,ih,noise]

lemma noise_cons (a : V n) (l : List (V n)) (f : V n → ℝ) :
    noise p (a::l) f = flip p a (noise p l f) := noise_flip _ _ _

lemma mass_cons (a : V n) (l : List (V n)) :
    mass (a::l) p = flip p a (mass l p) := noise_cons _ _ _

lemma noise_comm (l m : List (V n)) (f : V n → ℝ) :
    noise p l (noise q m f) = noise q m (noise p l f) := by
  induction m generalizing f with
  | nil => rfl
  | cons b m ih => rw [noise,ih,noise_flip,noise]

lemma noise_lin (l : List (V n)) (f g : V n → ℝ) (r s : ℝ) :
    noise p l (fun x => r*f x + s*g x) =
    fun x => r*noise p l f x + s*noise p l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [noise_cons,ih,noise_cons,noise_cons]
    funext x
    simp only [flip]
    ring

lemma noise_add (l : List (V n)) (f : V n → ℝ) (a : V n) :
    noise p l (fun x => f (x+a)) = fun x => noise p l f (x+a) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [noise_cons,ih,noise_cons]
    funext x
    simp only [flip,add_right_comm x a b]

lemma noise_const (l : List (V n)) (c : ℝ) :
    noise p l (fun _ => c) = fun _ => c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [noise_cons,ih]
    funext x
    unfold flip
    ring

lemma noise_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (l : List (V n))
    {f g : V n → ℝ} (h : ∀ x, f x ≤ g x) (x : V n) :
    noise p l f x ≤ noise p l g x := by
  induction l generalizing x with
  | nil => exact h x
  | cons a l ih =>
    rw [noise_cons,noise_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih x) (by linarith : 0 ≤ 1-p))
      (mul_le_mul_of_nonneg_left (ih _) hp)

lemma Law.step {P : V n → ℝ} (h : Law P) (hp : 0 ≤ p) (hp' : p ≤ 1) (a : V n) :
    Law (flip p a P) := by
  constructor
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (h.pos _)) (mul_nonneg hp (h.pos _))
  · have hsum : ∑ x, P (x+a) = ∑ x, P x := Equiv.sum_comp (Equiv.addRight a) P
    simp only [flip,Finset.sum_add_distrib,← Finset.mul_sum,hsum,h.total]
    ring

lemma massLaw (l : List (V n)) (hp : 0 ≤ p) (hp' : p ≤ 1) : Law (mass l p) := by
  induction l with
  | nil =>
    constructor
    · intro x
      simp only [mass,noise]
      split <;> norm_num
    · simp [mass,noise]
  | cons a l ih => rw [mass_cons]; exact ih.step hp hp' _

lemma noise_eq_sum (l : List (V n)) (p : ℝ) (f : V n → ℝ) :
    noise p l f 0 = ∑ x, mass l p x * f x := by
  induction l generalizing f with
  | nil => simp [noise,mass]
  | cons a l ih =>
    rw [noise,ih,mass_cons]
    have hs : ∑ x, mass l p (x+a)*f x = ∑ x, mass l p x*f (x+a) := by
      simpa only [Equiv.coe_addRight,endTwo] using
        (Equiv.sum_comp (Equiv.addRight a) (fun x => mass l p x*f (x+a)))
    simp only [flip,mul_add,add_mul,← mul_assoc,Finset.sum_add_distrib]
    simp_rw [mul_comm (mass l p _) (1-p),mul_comm (mass l p _) p, mul_assoc,
      ← Finset.mul_sum,hs]
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
open Real
variable {n : ℕ} {p q x y : ℝ}

def dl (x y : ℝ) := x * (log x - log y)

lemma dl_min (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y) (z : ℝ) :
    z*x + x - exp z*y ≤ dl x y := by
  rcases hx.eq_or_lt with he|hp
  · subst x
    simp [dl,mul_nonneg (exp_pos z).le hy]
  have h1 := Real.add_one_le_exp (z + log y - log x)
  rw [Real.exp_sub,Real.exp_add,Real.exp_log hp,Real.exp_log (h hp)] at h1
  unfold dl
  linarith only [(le_div_iff₀ hp).mp h1]

lemma dl_zero (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y) :
    x-y ≤ dl x y := by simpa using dl_min hx hy h 0

lemma dl_convex {u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hxy : 0 < x → 0 < y) (huv : 0 < u → 0 < v) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    dl ((1-q)*x+q*u) ((1-q)*y+q*v) ≤ (1-q)*dl x y + q*dl u v := by
  let X := (1-q)*x+q*u
  let Y := (1-q)*y+q*v
  let z := log X - log Y
  have ha := sub_nonneg.mpr hq'
  have h1 := mul_le_mul_of_nonneg_left (dl_min hx hy hxy z) ha
  have h2 := mul_le_mul_of_nonneg_left (dl_min hu hv huv z) hq
  have hX : 0 ≤ X := add_nonneg (mul_nonneg ha hx) (mul_nonneg hq hu)
  rcases hX.eq_or_lt with he | hp
  · have hb := mul_nonneg ha hx
    have hc := mul_nonneg hq hu
    have he' : 0 = (1-q)*x+q*u := he
    have hb' : (1-q)*x = 0 := by linarith only [hb,hc,he']
    have hc' : q*u = 0 := by linarith only [hb,hc,he']
    change dl X Y ≤ _
    rw [← he]
    simp only [dl,← mul_assoc,hb',hc',zero_mul,zero_add,le_refl]
  refine le_trans (b := z*X + X - exp z*Y) ?_ ?_
  · have hY : 0 < Y := by
      unfold X at hp
      rcases lt_or_ge 0 ((1-q)*x) with hpos|hle
      · obtain ⟨hqa,hxx⟩ := (mul_pos_iff.mp hpos).resolve_right (by intro h; linarith [h.1])
        exact add_pos_of_pos_of_nonneg (mul_pos hqa (hxy hxx)) (mul_nonneg hq hv)
      · have hp' : 0 < q*u := by linarith
        obtain ⟨hqq,huu⟩ := (mul_pos_iff.mp hp').resolve_right (by intro h; linarith [h.1])
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha hy) (mul_pos hqq (huv huu))
    have he : exp z * Y = X := by
      unfold z
      rw [Real.exp_sub,Real.exp_log hp,Real.exp_log hY,div_mul_cancel₀ _ hY.ne']
    change dl X Y ≤ _
    rw [he]
    unfold dl z
    linarith
  · unfold X Y
    linarith only [h1,h2]

def termH (x : ℝ) := -(x * log x)
def entropy (P : V n → ℝ) := ∑ x, termH (P x)

def gap (p x y : ℝ) := termH ((1-p)*x+p*y) - ((1-p)*termH x+p*termH y)

lemma gap_eq (p x y : ℝ) :
    gap p x y = (1-p)*dl x ((1-p)*x+p*y) + p*dl y ((1-p)*x+p*y) := by
  unfold gap termH dl
  ring

lemma gap_min (hp : 0 < p) (hp' : p < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    p * (z*y - (exp z - 1)*((1-p)*x+p*y)) ≤ gap p x y := by
  have ha := sub_pos.mpr hp'
  have hm := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hp.le hy)
  have h1 := dl_zero hx hm fun hh => add_pos_of_pos_of_nonneg (mul_pos ha hh) (mul_nonneg hp.le hy)
  have h2 := dl_min hy hm (fun hh => add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx) (mul_pos hp hh)) z
  rw [gap_eq]
  linarith only [mul_le_mul_of_nonneg_left h1 ha.le,mul_le_mul_of_nonneg_left h2 hp.le]

lemma gap_convex {u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    gap p ((1-q)*x+q*u) ((1-q)*y+q*v) ≤ (1-q)*gap p x y + q*gap p u v := by
  have h := sub_pos.mpr hp'
  have h₁ := mul_nonneg h.le hx
  have h₂ := mul_nonneg hp.le hy
  have h₃ := mul_nonneg h.le hu
  have h₄ := mul_nonneg hp.le hv
  have hm := add_nonneg h₁ h₂
  have hn := add_nonneg h₃ h₄
  have ha := dl_convex hx hm hu hn
    (fun hh => add_pos_of_pos_of_nonneg (mul_pos h hh) h₂)
    (fun hh => add_pos_of_pos_of_nonneg (mul_pos h hh) h₄) hq hq'
  have hb := dl_convex hy hm hv hn
    (fun hh => add_pos_of_nonneg_of_pos h₁ (mul_pos hp hh))
    (fun hh => add_pos_of_nonneg_of_pos h₃ (mul_pos hp hh)) hq hq'
  rw [gap_eq,gap_eq,gap_eq,
    show (1-p)*((1-q)*x+q*u)+p*((1-q)*y+q*v) =
      (1-q)*((1-p)*x+p*y)+q*((1-p)*u+p*v) by ring]
  linarith only [mul_le_mul_of_nonneg_left ha h.le,mul_le_mul_of_nonneg_left hb hp.le]

lemma dl_half (hx : 0 ≤ x) (hy : 0 ≤ y) : dl x ((x+y)/2) ≤ x := by
  rcases hx.eq_or_lt with he|hp
  · subst x; simp [dl]
  have hm : 0 < (x+y)/2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hp hm)
  rw [Real.log_div hp.ne' hm.ne'] at h
  have he : x/((x+y)/2) ≤ 2 := (div_le_iff₀ hm).mpr (by linarith)
  unfold dl
  nlinarith

lemma gap_half (hx : 0 ≤ x) (hy : 0 ≤ y) : gap (1/2) x y ≤ (x+y)/2 := by
  rw [gap_eq,show (1-1/2)*x+1/2*y=(x+y)/2 by ring]
  have := dl_half hy hx
  rw [add_comm y x] at this
  linarith [dl_half hx hy]

lemma gap_step (hp : 0 < p) (hp' : p < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap p x y ≤ 2 * (gap p x y - gap (p/2) x y) + p*(x+y) := by
  have h := gap_convex hx hx hx hy (by norm_num : (0:ℝ)<1/2) (by norm_num) hp.le hp'.le
  rw [show (1-p)*x+p*x=x by ring,show gap (1/2) x x=0 by unfold gap; ring_nf] at h
  have h1 : gap (1/2) x ((1-p)*x+p*y) ≤ p*((x+y)/2) :=
    h.trans (by rw [mul_zero,zero_add]; exact mul_le_mul_of_nonneg_left (gap_half hx hy) hp.le)
  unfold gap at *
  rw [show (1-1/2)*x+1/2*((1-p)*x+p*y) = (1-p/2)*x+p/2*y by ring] at h1
  linarith
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
open Real
variable {n : ℕ} {p q : ℝ} {P : V n → ℝ}

def gain (P : V n → ℝ) (p : ℝ) (a : V n) := entropy (flip p a P) - entropy P

lemma gain_eq (P : V n → ℝ) (p : ℝ) (a : V n) :
    gain P p a = ∑ x, gap p (P x) (P (x+a)) := by
  have he : ∑ x, termH (P (x+a)) = ∑ x, termH (P x) :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => termH (P x))
  unfold gain entropy gap flip
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,he]
  ring

lemma gain_decreases (h : Law P) (hp : 0 < p) (hp' : p < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (a b : V n) :
    gain (flip q b P) p a ≤ gain P p a := by
  let g := fun x => gap p (P x) (P (x+a))
  have hsum : ∑ x, g (x+b) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight b) g
  rw [gain_eq,gain_eq]
  change _ ≤ ∑ x, g x
  calc
    _ ≤ ∑ x, ((1-q)*g x + q*g (x+b)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      unfold flip g
      rw [add_right_comm x a b]
      exact gap_convex (h.pos _) (h.pos _) (h.pos _) (h.pos _) hp hp' hq hq'
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hsum]; ring

lemma gain_step (h : Law P) (hp : 0 < p) (hp' : p < 1) (a : V n) :
    gain P p a ≤ 2*(entropy (flip p a P) - entropy (flip (p/2) a P))+2*p := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    gap_step hp hp' (h.pos x) (h.pos (x+a))
  have hsum : ∑ x, P (x+a) = ∑ x, P x := Equiv.sum_comp (Equiv.addRight a) P
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,hsum,h.total,←gain_eq,←gain_eq] at hs
  unfold gain at *
  linarith

lemma entropy_bounds (h : Law P) : 0 ≤ entropy P ∧ entropy P ≤ n := by
  constructor
  · refine Finset.sum_nonneg fun x _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (h.pos x) (Real.log_nonpos (h.pos x) ?_))
    rw [← h.total]
    exact Finset.single_le_sum (fun y _ => h.pos y) (Finset.mem_univ _)
  let u : ℝ := 1 / 2^n
  have hu : 0 < u := by unfold u; positivity
  have hun : ∑ _x : V n, u = 1 := by
    simp [u,V,ZMod.card]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    dl_zero (h.pos x) hu.le (fun _ => hu)
  simp only [dl,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h.total,hun] at hs
  have hh : log u = -(n:ℝ)*log 2 := by
    unfold u; rw [one_div,Real.log_inv,Real.log_pow,neg_mul]
  rw [hh] at hs
  unfold entropy termH
  rw [Finset.sum_neg_distrib]
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

lemma Law.noised (h : Law P) (l : List (V n)) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Law (noise q l P) := by
  induction l with
  | nil => exact h
  | cons b l ih => rw [noise_cons]; exact ih.step hq hq' b

lemma weaken_gain (h : Law P) (hp : 0 < p) (hp' : p < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (l : List (V n)) (a : V n) :
    gain (noise q l P) p a ≤ gain P p a := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [noise_cons]
    exact (gain_decreases (h.noised l hq hq') hp hp' hq hq' a b).trans ih

lemma noise_append (l r : List (V n)) (p : ℝ) (f : V n → ℝ) :
    noise p (l++r) f = noise p l (noise p r f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,noise_cons,ih,noise_cons]

lemma mass_append (l r : List (V n)) (p : ℝ) :
    mass (l++r) p = noise p l (mass r p) := noise_append _ _ _ _

lemma noise_double (l : List (V n)) (h : q+p/2-2*q*(p/2)=p) (f : V n → ℝ) :
    noise p l f = noise q l (noise (p/2) l f) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [noise_cons,ih,noise_cons b l (p := p/2),noise_flip,noise_cons]
    funext x
    generalize noise q l (noise (p/2) l f) = g
    simp only [flip,endTwo]
    linarith only [congrArg (fun z => z*g x) h,congrArg (fun z => z*g (x+b)) h]

lemma gain_prefix (l r : List (V n)) (hp : 0 < p) (hp' : p ≤ 1/2) (a : V n) :
    gain (mass (l++r) p) p a ≤
     2*(entropy (noise (p/2) l (mass (a::r) p)) -
        entropy (noise (p/2) (l++[a]) (mass r p))) + 2*p := by
  let q := p/(2*(1-p))
  have hd : 0 < 2*(1-p) := by linarith
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hqq : q+p/2-2*q*(p/2)=p := by
    have he : q*(2*(1-p))=p := div_mul_cancel₀ _ hd.ne'
    linarith
  have hp1 : p < 1 := by linarith
  have h := (massLaw r hp.le hp1.le).noised l (by linarith : 0 ≤ p/2) (by linarith)
  rw [mass_append,noise_double l hqq,mass_cons,noise_flip,noise_append]
  change gain _ _ _ ≤ 2 * (_ - entropy (noise (p/2) l (flip (p/2) a (mass r p)))) + _
  rw [noise_flip]
  exact (weaken_gain h hp hp1 hq hq' l a).trans (gain_step h hp hp1 a)
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
open Real
variable {n : ℕ} {p : ℝ} {P : V n → ℝ}

def bad (g : V n → ℝ) (x : V n) : ℝ := if g x ≤ 0 then 1 else 0

def Anti (a : V n) (g : V n → ℝ) := ∀ x, g (x+a) = -g x

lemma gain_high (h : Law P) {g : V n → ℝ} {a : V n} (ha : Anti a g)
    {k : ℕ} (hk : 32 ≤ k) (hp : 0 < p) (hp' : p < 1) (htiny : 2^k * p ≤ 1)
    (htail : 2^k * (∑ x, P x * bad g x) ≤ 1) :
    (k:ℝ) / 8 * p ≤ gain P p a := by
  let Z : ℝ := 2^k
  let T := log Z
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
  have hZ : 2 ≤ Z := (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hZ0 : 0 < Z := by linarith
  have hT : (k:ℝ)/2 ≤ T := by
    have hl := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [Real.log_inv] at hl
    unfold T Z
    rw [Real.log_pow]
    nlinarith
  let B := ∑ x, P x * bad g x
  let C := ∑ x, P (x+a) * bad g x
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ => mul_nonneg (h.pos _) (by
    unfold bad; split <;> norm_num)
  have hBC : 1 ≤ B+C := by
    have he : C = ∑ x, P x * bad g (x+a) := by
      simpa only [C,Equiv.coe_addRight,endTwo] using
        Equiv.sum_comp (Equiv.addRight a) (fun x => P x * bad g (x+a))
    rw [he,← h.total,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [←mul_add]
    apply le_mul_of_one_le_right (h.pos x)
    simp only [bad,ha x]
    split_ifs <;> linarith
  have hC : C ≤ 1 := by
    have hs : ∑ x, P (x+a) = ∑ x, P x := Equiv.sum_comp (Equiv.addRight a) P
    rw [←h.total,←hs]
    refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (h.pos _) ?_
    unfold bad
    split <;> norm_num
  change Z*B ≤ 1 at htail
  change Z*p ≤ 1 at htiny
  have hC' : 1/2 ≤ C := by nlinarith
  have h1 (x : V n) : p * (T * (P (x+a)*bad g x) -
      Z*((1-p)*(P x*bad g x)+p*(P (x+a)*bad g x))) ≤ gap p (P x) (P (x+a)) := by
    by_cases hx : g x ≤ 0
    · have hs := gap_min hp hp' (h.pos x) (h.pos (x+a)) T
      rw [show exp T = Z from Real.exp_log hZ0] at hs
      simp only [bad,if_pos hx,mul_one]
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (by linarith : Z-1 ≤ Z)
          (add_nonneg (mul_nonneg (by linarith : 0 ≤ 1-p) (h.pos _))
            (mul_nonneg hp.le (h.pos _)))) _) hp.le) hs
    · simpa [bad,hx] using gap_min hp hp' (h.pos x) (h.pos (x+a)) 0
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => h1 x
  rw [←gain_eq,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hs
  change p*(T*C - Z*((1-p)*B+p*C)) ≤ _ at hs
  rw [mul_comm _ p]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) hs
  have ht : (k:ℝ)/4 ≤ T*C := by nlinarith
  have hb : (1-p)*B+p*C ≤ B+p := by nlinarith
  have := mul_le_mul_of_nonneg_left hb hZ0.le
  linarith
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n m L : ℕ} {p : ℝ} {A : Finset (V n)}

def rate (p : ℝ) (i : ℕ) := p / 2^i

lemma rate_bounds (hp : 0 < p) (hp' : p ≤ 1/2) (i : ℕ) :
    0 < rate p i ∧ rate p i ≤ 1/2 := by
  exact ⟨by unfold rate; positivity,
    (div_le_self hp.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hp'⟩

lemma rate_next (p : ℝ) (i : ℕ) : rate p (i+1) = rate p i / 2 := by
  unfold rate; rw [pow_succ]; ring

lemma rate_sum (hp : 0 < p) (L : ℕ) : (∑ i ∈ Finset.range L, rate p i) ≤ 2*p := by
  have h : (∑ i ∈ Finset.range L, rate p i) = 2*p - 2*rate p L := by
    induction L with
    | zero => simp [rate]
    | succ L ih => rw [Finset.sum_range_succ,ih,rate_next]; ring
  rw [h]
  exact sub_le_self _ (by unfold rate; positivity)

def utility (l : List (V n)) (p : ℝ) (L : ℕ) :=
  ∑ i ∈ Finset.range L, entropy (mass l (rate p i))

def cost (l : List (V n)) (p : ℝ) (L : ℕ) (a : V n) :=
  ∑ i ∈ Finset.range L, gain (mass l (rate p i)) (rate p i) a

def stage (l r : List (V n)) (p : ℝ) (L : ℕ) :=
  ∑ i ∈ Finset.range L,
    entropy (noise (rate p i / 2) l (mass r (rate p i)))

lemma stage_step (l r : List (V n)) (hp : 0 < p) (hp' : p ≤ 1/2)
    (L : ℕ) (a : V n) :
    cost (l++r) p L a ≤ 2*(stage l (a::r) p L - stage (l++[a]) r p L) + 4*p := by
  have hs := Finset.sum_le_sum (s := Finset.range L) fun i _ =>
    gain_prefix l r (rate_bounds hp hp' i).1 (rate_bounds hp hp' i).2 a
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  linarith [rate_sum hp L]

lemma stage_budget (l r : List (V n)) (hp : 0 < p) (hp' : p ≤ 1/2)
    {c : ℝ} (h : ∀ l₁ l₂ a, r = l₁++a::l₂ → c ≤ cost ((l++l₁)++l₂) p L a) :
    (r.length:ℝ)*c ≤ 2*(stage l r p L - stage (l++r) [] p L) + r.length*(4*p) := by
  induction r generalizing l with
  | nil => simp
  | cons a r ih =>
    have h₁ : c ≤ cost (l++r) p L a := by simpa using h [] r a rfl
    have hs := h₁.trans (stage_step l r hp hp' L a)
    have h₂ := ih (l++[a]) (by
      intro l₁ l₂ b he
      simpa [List.append_assoc] using h (a::l₁) l₂ b (by simp [he]))
    simp only [List.length_cons,List.append_assoc,List.singleton_append,Nat.cast_add,Nat.cast_one] at *
    linarith only [hs,h₂]

lemma stage_end (l : List (V n)) (hp : 0 < p) (hp' : p ≤ 1/2) (L : ℕ) :
    stage [] l p L - stage l [] p L ≤ n := by
  let f i := entropy (mass l (rate p i))
  have he : stage [] l p L - stage l [] p L = f 0 - f L := by
    unfold stage
    rw [←Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ Finset.range L, (f i - f (i+1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold f
        rw [rate_next]
        rfl
      _ = _ := by
        induction L with
        | zero => simp
        | succ L ih => rw [Finset.sum_range_succ,ih]; ring
  have hb (i : ℕ) : 0 ≤ f i ∧ f i ≤ n := by
    obtain ⟨h₁,h₂⟩ := rate_bounds hp hp' i
    exact entropy_bounds (massLaw _ h₁.le (by linarith))
  rw [he]
  linarith [(hb 0).2,(hb L).1]

def pool (A : Finset (V n)) : ℕ → Finset (List (V n))
  | 0 => {[]}
  | m+1 => A.biUnion fun a => (pool A m).image (List.cons a)

lemma mem_pool (l : List (V n)) :
    l ∈ pool A m ↔ l.length = m ∧ ∀ x ∈ l, x ∈ A := by
  induction m generalizing l with
  | zero => cases l <;> simp [pool]
  | succ m ih =>
    cases l with
    | nil => simp [pool]
    | cons a l =>
      simp [pool,ih]
      tauto

lemma permute_cost (l r : List (V n)) (a : V n) :
    cost (l++r) p L a = utility (l++a::r) p L - utility (l++r) p L := by
  unfold cost utility gain
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass_append,mass_append,mass_cons,noise_flip]

/-- A dictionary with uniformly small total gain over geometrically spaced levels. -/
theorem efficient (hA : A.Nonempty) (m L : ℕ) (hp : 0 < p) (hp' : p ≤ 1/2) :
    ∃ l : List (V n), l.length = m ∧ (∀ x ∈ l, x ∈ A) ∧
      ∀ a ∈ A, (m:ℝ)*cost l p L a ≤ 2*n + m*(4*p) := by
  obtain ⟨b,hb⟩ := hA
  have hne : (pool A m).Nonempty := by
    refine ⟨List.replicate m b,(mem_pool _).mpr ⟨List.length_replicate ..,?_⟩⟩
    intro y hy
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hy
    exact hb
  obtain ⟨l,hl,hm⟩ := (pool A m).exists_max_image (fun l => utility l p L) hne
  obtain ⟨hlen,hsub⟩ := (mem_pool _).mp hl
  refine ⟨l,hlen,hsub,?_⟩
  intro a ha
  have had (l₁ l₂ : List (V n)) (x : V n) (he : l = l₁++x::l₂) :
      cost l p L a ≤ cost (([]++l₁)++l₂) p L x := by
    rw [List.nil_append]
    have hh : l₁++a::l₂ ∈ pool A m := by
      rw [mem_pool]
      constructor
      · simpa [he] using hlen
      · intro y hy
        simp only [List.mem_append,List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        · exact hsub y (by rw [he]; simp [hy])
        · exact ha
        · exact hsub y (by rw [he]; simp [hy])
    have hi := hm _ hh
    rw [he] at hi ⊢
    have hw : cost (l₁++x::l₂) p L a ≤ cost (l₁++l₂) p L a := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mass_append,mass_append,mass_cons,noise_flip]
      obtain ⟨h₁,h₂⟩ := rate_bounds hp hp' i
      have h₃ : rate p i < 1 := by linarith
      exact gain_decreases ((massLaw l₂ h₁.le h₃.le).noised l₁ h₁.le h₃.le)
        h₁ h₃ h₁.le h₃.le a x
    apply hw.trans
    rw [permute_cost,permute_cost]
    linarith only [hi]
  have hs := stage_budget [] l hp hp' had
  rw [List.nil_append,hlen] at hs
  linarith only [hs,stage_end l hp hp' L]
end
end BlockDiam

namespace BlockDiam
noncomputable section

/- The scalar moment comparison. The second error term accounts for
   inputs that are large on a single coordinate. -/

lemma near_power (k : ℕ) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ x+z)
    (h : ((k:ℝ)+2)*z ≤ x) :
    (x+z)^(k+2) ≤ (x^2+((k:ℝ)+2)*z*x+((k:ℝ)+2)^2*z^2)*x^k := by
  induction k with
  | zero => push_cast; nlinarith [sq_nonneg z]
  | succ k ih =>
    push_cast at h ⊢
    have h0 : ((k:ℝ)+2)*z ≤ x := by
      rcases le_total 0 z with hp|hp
      · linarith
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp).trans hx
    calc
      _ = (x+z)^(k+2)*(x+z) := pow_succ _ _
      _ ≤ ((x^2+((k:ℝ)+2)*z*x+((k:ℝ)+2)^2*z^2)*x^k)*(x+z) :=
        mul_le_mul_of_nonneg_right (ih h0) hz
      _ ≤ _ := by
        rw [pow_succ x k]
        have hc := mul_le_mul_of_nonneg_left h0
          (show 0 ≤ ((k:ℝ)+2)*z^2*x^k by positivity)
        linarith only [hc,show 0 ≤ z^2*x*x^k by positivity]

lemma power_tangent (k : ℕ) (x d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    (x^2+((k:ℝ)+2)*x*d)*x^k ≤ (x+d)^(k+2) := by
  induction k with
  | zero => push_cast; nlinarith
  | succ k ih =>
    push_cast
    calc
      _ ≤ ((x^2+((k:ℝ)+2)*x*d)*x^k)*(x+d) := by
        rw [pow_succ x k]
        linarith only [show 0 ≤ ((k:ℝ)+2)*x*d^2*x^k by positivity]
      _ ≤ _ := by
        rw [show (x+d)^(k.succ+2) = (x+d)^(k+2)*(x+d) by rw [←pow_succ]]
        exact mul_le_mul_of_nonneg_right ih (by positivity)

lemma quad_bounds {x y z : ℝ} (hx0 : 0 ≤ x) (hz0 : 0 ≤ z) (h : y^2 ≤ x*z) (w : ℝ) :
    0 ≤ x + 2*w*y + w^2*z ∧ x + 2*w*y + w^2*z ≤ 2*x+2*w^2*z := by
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg w)
  by_cases hx : 0 ≤ x + w^2*z
  · constructor
    · by_contra! hn
      nlinarith only [hm,sq_nonneg (x-w^2*z), mul_neg_of_neg_of_pos hn
        (show 0 < x-2*w*y+w^2*z by linarith)]
    · by_contra! hn
      nlinarith only [hm,sq_nonneg (x-w^2*z),mul_pos
        (show 0 < x+2*w*y+w^2*z by linarith)
        (show 0 < -(x-2*w*y+w^2*z) by linarith)]
  · exfalso
    exact hx (by positivity)

lemma quad_near {x y z w : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : y^2 ≤ x*z) (k : ℕ) (hsmall : 9*((k:ℝ)+2)^2*w^2*z ≤ x) :
    (x + 2*w*y + w^2*z)^(k+2) ≤
      (x^2+((k:ℝ)+2)*(2*w*y)*x+10*((k:ℝ)+2)^2*w^2*z*x)*x^k := by
  have hr : 1 ≤ ((k:ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hw : w^2*z ≤ x := by
    have he : 1 ≤ 9*((k:ℝ)+2)^2 := by nlinarith
    linarith only [hsmall,mul_le_mul_of_nonneg_right he (show 0 ≤ w^2*z by positivity)]
  have hs : (2*w*y+w^2*z)^2 ≤ 9*w^2*z*x := by
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg w)
    have h2 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ w^2*z)
    linarith only [h1,h2,sq_nonneg (2*w*y-2*w^2*z)]
  have ht : ((k:ℝ)+2)*(2*w*y+w^2*z) ≤ x := by
    have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg ((k:ℝ)+2))
    have h2 := mul_le_mul_of_nonneg_right hsmall hx
    by_contra! hn
    linarith only [h1,h2,pow_lt_pow_left₀ hn hx (by decide : 2 ≠ 0)]
  rw [add_assoc x]
  have ht0 : 0 ≤ x+(2*w*y+w^2*z) := by rw [←add_assoc]; exact (quad_bounds hx hz h w).1
  refine (near_power k _ _ hx ht0 ht).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg ((k:ℝ)+2))
  have h2 := mul_le_mul_of_nonneg_right (show (k:ℝ)+2 ≤ ((k:ℝ)+2)^2 by nlinarith)
    (by positivity : 0 ≤ w^2*z*x)
  linarith only [h1,h2]
end
end BlockDiam

namespace BlockDiam
noncomputable section

structure Coin where
  q : ℝ
  u : ℝ
  v : ℝ
  pos : 0 < q
  small : q < 1
  centered : (1-q)*u + q*v = 0

def Coin.avg (c : Coin) (x y : ℝ) := (1-c.q)*x + c.q*y
def Coin.var (c : Coin) := c.avg (c.u^2) (c.v^2)

lemma Coin.mono (c : Coin) {x y x' y' : ℝ} (h : x ≤ x') (h' : y ≤ y') :
    c.avg x y ≤ c.avg x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr c.small.le))
    (mul_le_mul_of_nonneg_left h' c.pos.le)

lemma Coin.var_nonneg (c : Coin) : 0 ≤ c.var :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr c.small.le) (sq_nonneg _))
    (mul_nonneg c.pos.le (sq_nonneg _))

def Coin.quad (c : Coin) (k : ℕ) (x y z : ℝ) :=
  c.avg ((x+2*c.u*y+c.u^2*z)^(k+2)) ((x+2*c.v*y+c.v^2*z)^(k+2))

structure Comparison (c : Coin) (k : ℕ) (θ R : ℝ) : Prop where
  large : 1 ≤ R
  exactBound : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ z → y^2 ≤ x*z →
    c.quad k x y z ≤ (x+R*z)^(k+2)
  sharp : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ z → y^2 ≤ x*z →
    c.quad k x y z ≤ (x+θ*z)^(k+2) + (R*z)^2*(x+R*z)^k

lemma comparison_exists (c : Coin) (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1)
    (hvar : 10*((k:ℝ)+2)*c.var ≤ θ) :
    ∃ R, Comparison c k θ R := by
  let B (w : ℝ) := 9*((k:ℝ)+2)^2*w^2
  let M := 1 + c.u^2 + c.v^2 + B c.u + B c.v
  have hM : 1 ≤ M := by
    unfold M B
    linarith [sq_nonneg c.u,sq_nonneg c.v,show 0 ≤ 9*((k:ℝ)+2)^2*c.u^2 by positivity,
      show 0 ≤ 9*((k:ℝ)+2)^2*c.v^2 by positivity]
  have h₁ : B c.u ≤ M := by unfold M B; linarith [sq_nonneg c.u,sq_nonneg c.v,
    show 0 ≤ 9*((k:ℝ)+2)^2*c.v^2 by positivity]
  have h₂ : B c.v ≤ M := by unfold M B; linarith [sq_nonneg c.u,sq_nonneg c.v,
    show 0 ≤ 9*((k:ℝ)+2)^2*c.u^2 by positivity]
  have hu : c.u^2 ≤ M := by
    unfold M B
    linarith [sq_nonneg c.v,show 0 ≤ 9*((k:ℝ)+2)^2*c.u^2 by positivity,
      show 0 ≤ 9*((k:ℝ)+2)^2*c.v^2 by positivity]
  have hv : c.v^2 ≤ M := by
    unfold M B
    linarith [sq_nonneg c.u,show 0 ≤ 9*((k:ℝ)+2)^2*c.u^2 by positivity,
      show 0 ≤ 9*((k:ℝ)+2)^2*c.v^2 by positivity]
  let R := 4*M
  have hR : 1 ≤ R := by unfold R; linarith
  have casesBound (x y z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : y^2 ≤ x*z) :
      c.quad k x y z ≤ (x+θ*z)^(k+2) ∨ c.quad k x y z ≤ (R*z)^(k+2) := by
    rcases le_total (M*z) x with h|h
    · left
      have hs := c.mono (quad_near hx hz hy k
        ((mul_le_mul_of_nonneg_right h₁ hz).trans h))
        (quad_near hx hz hy k ((mul_le_mul_of_nonneg_right h₂ hz).trans h))
      apply hs.trans
      apply le_trans _ (power_tangent k x (θ*z) hx (mul_nonneg hθ hz))
      have he := congrArg (fun r => ((k:ℝ)+2)*2*y*x*x^k*r) c.centered
      have hi := mul_le_mul_of_nonneg_right hvar
        (by positivity : 0 ≤ ((k:ℝ)+2)*z*x*x^k)
      unfold Coin.var Coin.avg at hi
      unfold Coin.avg
      dsimp only [B] at *
      linarith only [he,hi]
    · right
      have hh (w : ℝ) (hw : w^2 ≤ M) :
          (x+2*w*y+w^2*z)^(k+2) ≤ (R*z)^(k+2) := by
        apply pow_le_pow_left₀ (quad_bounds hx hz hy w).1
        apply (quad_bounds hx hz hy w).2.trans
        unfold R
        linarith only [h,mul_le_mul_of_nonneg_right hw hz]
      apply (c.mono (hh _ hu) (hh _ hv)).trans
      unfold Coin.avg
      linarith
  have hRp : 0 ≤ R := by linarith
  refine ⟨R,hR,?_,?_⟩
  · intro x y z hx hz hy
    rcases casesBound x y z hx hz hy with h|h
    · exact h.trans (pow_le_pow_left₀ (by positivity)
        (by linarith [mul_le_mul_of_nonneg_right (ht.trans hR) hz]) _)
    · exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · intro x y z hx hz hy
    rcases casesBound x y z hx hz hy with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    apply h.trans
    rw [pow_add,mul_comm ((R*z)^k)]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) k) (sq_nonneg _))

lemma tangent_aux (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + ((k:ℝ)+1)*(y-x))*x^k ≤ y^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ y (k+1)]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hy)
    rw [pow_succ x k]
    push_cast
    linarith only [show 0 ≤ ((k:ℝ)+1)*(y-x)^2*x^k by positivity]

lemma weighted_am (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k:ℝ)+2)*x^k*y^2 ≤ (k:ℝ)*x^(k+2)+2*y^(k+2) := by
  rw [pow_add x k 2,pow_succ y (k+1)]
  linarith only [mul_le_mul_of_nonneg_right (tangent_aux k hx hy) hy,
    show 0 ≤ (k:ℝ)*x^k*(x-y)^2 by positivity]

lemma Coin.mixed (c : Coin) (k : ℕ) {x y u v X Y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hp : c.avg (x^(k+2)) (y^(k+2)) ≤ X^(k+2))
    (hq : c.avg (u^(k+2)) (v^(k+2)) ≤ Y^(k+2)) :
    c.avg (x^k*u^2) (y^k*v^2) ≤ X^k*Y^2 := by
  have hq₁ := sub_pos.mpr c.small
  have hq₂ := c.pos
  have zero_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (h : c.avg (a^(k+2)) (b^(k+2)) ≤ (0:ℝ)^(k+2)) : a = 0 ∧ b = 0 := by
    unfold Coin.avg at h
    rw [zero_pow (by omega : k+2 ≠ 0)] at h
    constructor
    · by_contra ha'
      have hpos := ha.lt_of_ne (Ne.symm ha')
      linarith [show 0 < (1-c.q)*a^(k+2) by positivity,show 0 ≤ c.q*b^(k+2) by positivity]
    · by_contra hb'
      have hpos := hb.lt_of_ne (Ne.symm hb')
      linarith [show 0 < c.q*b^(k+2) by positivity,show 0 ≤ (1-c.q)*a^(k+2) by positivity]
  rcases hY.eq_or_lt with he|hY'
  · subst Y
    obtain ⟨rfl,rfl⟩ := zero_pair hu hv hq
    simp [Coin.avg]
  rcases hX.eq_or_lt with he|hX'
  · subst X
    obtain ⟨rfl,rfl⟩ := zero_pair hx hy hp
    cases k with
    | zero => simpa using hq
    | succ k => simp [Coin.avg]
  have h₁ := c.mono (weighted_am k (mul_nonneg hx hY) (mul_nonneg hu hX))
    (weighted_am k (mul_nonneg hy hY) (mul_nonneg hv hX))
  have h₂ := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (k:ℝ)*Y^(k+2))
  have h₃ := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 2*X^(k+2))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)+2)*Y^k*X^2)
  simp only [Coin.avg,mul_pow,pow_add] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical

/-- Coefficients indexed by a binary string, with one bit per position in the dictionary. -/
abbrev Coeff := List Bool → ℝ

def side (f : Coeff) (b : Bool) : Coeff := fun l => f (b::l)
def combine (f g : Coeff) (w : ℝ) : Coeff := fun l => f l + w*g l
def atRoot (f : Coeff) (w : ℝ) := combine (side f false) (side f true) w

def wt : ℕ → ℝ → Coeff → ℝ
  | 0, _, f => f [] ^ 2
  | n+1, r, f => wt n r (side f false) + r*wt n r (side f true)

def moment : ℕ → Coin → ℕ → Coeff → ℝ
  | 0, _, k, f => (f [] ^ 2) ^ k
  | n+1, c, k, f => c.avg (moment n c k (atRoot f c.u)) (moment n c k (atRoot f c.v))

variable {n k : ℕ} {r R θ : ℝ} {c : Coin}

lemma wt_nonneg (n : ℕ) (hr : 0 ≤ r) (f : Coeff) : 0 ≤ wt n r f := by
  induction n generalizing f with
  | zero => exact sq_nonneg _
  | succ n ih => exact add_nonneg (ih _) (mul_nonneg hr (ih _))

lemma wt_succ (n : ℕ) (r : ℝ) (f : Coeff) :
    wt (n+1) r f = wt n r (side f false) + r*wt n r (side f true) := by rw [wt]

lemma wt_zero (n : ℕ) (r : ℝ) : wt n r (fun _ => 0) = 0 := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [wt]
    change wt n r (fun _ => 0) + r*wt n r (fun _ => 0) = 0
    rw [ih,mul_zero,zero_add]

lemma wt_quad (n : ℕ) (hr : 0 ≤ r) (f g : Coeff) :
    ∃ y : ℝ, y^2 ≤ wt n r f * wt n r g ∧
      ∀ w : ℝ, wt n r (combine f g w) = wt n r f + 2*w*y + w^2*wt n r g := by
  induction n generalizing f g with
  | zero =>
    refine ⟨f [] * g [], by simp [wt,mul_pow], fun w => ?_⟩
    simp only [wt,combine]
    ring
  | succ n ih =>
    obtain ⟨y,hy,ey⟩ := ih (side f false) (side g false)
    obtain ⟨v,hv,ev⟩ := ih (side f true) (side g true)
    refine ⟨y+r*v,?_,?_⟩
    · rw [wt,wt]
      let a := wt n r (side f false)
      let b := wt n r (side g false)
      let d := wt n r (side f true)
      let e := wt n r (side g true)
      have ha : 0 ≤ a := wt_nonneg _ hr _
      have hb : 0 ≤ b := wt_nonneg _ hr _
      have hd : 0 ≤ d := wt_nonneg _ hr _
      have he : 0 ≤ e := wt_nonneg _ hr _
      change y^2 ≤ a*b at hy
      change v^2 ≤ d*e at hv
      have hc : 2*y*v ≤ a*e+d*b := by
        have hh := mul_le_mul hy hv (sq_nonneg _) (mul_nonneg ha hb)
        by_contra! hn
        linarith only [sq_nonneg (a*e-d*b),hh,pow_lt_pow_left₀ hn
          (show 0 ≤ a*e+d*b by positivity) (by decide : 2 ≠ 0)]
      change (y+r*v)^2 ≤ (a+r*d)*(b+r*e)
      linarith only [hy,mul_le_mul_of_nonneg_left hv (sq_nonneg r),
        mul_le_mul_of_nonneg_left hc hr]
    · intro w
      have he (b : Bool) : side (combine f g w) b = combine (side f b) (side g b) w := rfl
      rw [wt,wt,wt,he,he,ey,ev]
      ring

lemma Comparison.wt_avg (h : Comparison c k θ R) (n : ℕ) (f : Coeff) :
    c.avg ((wt n R (atRoot f c.u))^(k+2)) ((wt n R (atRoot f c.v))^(k+2)) ≤
      (wt (n+1) R f)^(k+2) := by
  have hR : 0 ≤ R := le_trans zero_le_one h.large
  obtain ⟨y,hy,he⟩ := wt_quad n hR (side f false) (side f true)
  unfold atRoot
  rw [he,he,wt_succ n]
  exact h.exactBound _ _ _ (wt_nonneg _ hR _) (wt_nonneg _ hR _) hy

lemma moment_one (n : ℕ) (c : Coin) (f : Coeff) : moment n c 1 f = wt n c.var f := by
  induction n generalizing f with
  | zero => simp [moment,wt]
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := wt_quad n c.var_nonneg (side f false) (side f true)
    rw [moment,ih,ih,wt_succ n]
    unfold atRoot
    rw [he,he]
    unfold Coin.var Coin.avg
    linarith only [congrArg (fun r => 2*r*y) c.centered]

def pin (i : ℕ) (f : Coeff) : Coeff :=
  fun l => if l[i]? = some true then f l else 0

lemma pin_first (n : ℕ) (r : ℝ) (f : Coeff) :
    wt (n+1) r (pin 0 f) = r*wt n r (side f true) := by
  have hl : side (pin 0 f) false = (fun _ => 0) := by ext; simp [side,pin]
  have hr : side (pin 0 f) true = side f true := by ext; simp [side,pin]
  rw [wt,hl,wt_zero,hr,zero_add]

lemma pin_side (i : ℕ) (f : Coeff) (b : Bool) :
    side (pin (i+1) f) b = pin i (side f b) := by
  ext; simp [side,pin]

lemma pin_root (i : ℕ) (f : Coeff) (w : ℝ) :
    pin i (atRoot f w) = atRoot (pin (i+1) f) w := by
  unfold atRoot
  rw [pin_side,pin_side]
  ext l
  simp only [combine,pin]
  split <;> simp

def errTerm (n : ℕ) (R : ℝ) (k : ℕ) (f : Coeff) (i : ℕ) :=
  (wt n R f)^k * (wt n R (pin i f))^2

lemma Comparison.err (h : Comparison c k θ R) (n : ℕ) (f : Coeff) (i : ℕ) :
    c.avg (errTerm n R k (atRoot f c.u) i) (errTerm n R k (atRoot f c.v) i)
      ≤ errTerm (n+1) R k f (i+1) := by
  have hr : 0 ≤ R := le_trans zero_le_one h.large
  unfold errTerm
  rw [pin_root,pin_root]
  exact c.mixed k (wt_nonneg _ hr _) (wt_nonneg _ hr _) (wt_nonneg _ hr _)
    (wt_nonneg _ hr _) (wt_nonneg _ hr _) (wt_nonneg _ hr _) (h.wt_avg n f)
    (h.wt_avg n (pin (i+1) f))

/-- Tensorized moment estimate with an error controlled by squared influences. -/
theorem Comparison.tensor (h : Comparison c k θ R) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (n : ℕ) (f : Coeff) :
    moment n c (k+2) f ≤ (wt n θ f)^(k+2) + ∑ i ∈ Finset.range n, errTerm n R k f i := by
  induction n generalizing f with
  | zero => simp [moment,wt]
  | succ n ih =>
    have hR := le_trans zero_le_one h.large
    obtain ⟨y,hy,he⟩ := wt_quad n ht (side f false) (side f true)
    have hmon (g : Coeff) : wt n θ g ≤ wt n R g := by
      have htR := ht'.trans h.large
      clear ih f y hy he
      induction n generalizing g with
      | zero => exact le_rfl
      | succ n ih =>
        rw [wt,wt]
        exact add_le_add (ih _) (mul_le_mul htR (ih _) (wt_nonneg _ ht _) hR)
    have h₁ := h.sharp _ _ _ (wt_nonneg _ ht _) (wt_nonneg _ ht _) hy
    have he1 : c.avg ((wt n θ (atRoot f c.u))^(k+2)) ((wt n θ (atRoot f c.v))^(k+2)) ≤
        (wt (n+1) θ f)^(k+2) + errTerm (n+1) R k f 0 := by
      unfold atRoot errTerm
      rw [he,he,wt_succ n θ,pin_first,mul_comm _ ((R*_)^2),wt_succ n R f]
      refine h₁.trans (add_le_add le_rfl (mul_le_mul ?_ ?_ (pow_nonneg
        (add_nonneg (wt_nonneg _ ht _) (mul_nonneg hR (wt_nonneg _ ht _))) k) (sq_nonneg _)))
      · exact pow_le_pow_left₀ (mul_nonneg hR (wt_nonneg _ ht _))
          (mul_le_mul_of_nonneg_left (hmon _) hR) _
      · exact pow_le_pow_left₀ (add_nonneg (wt_nonneg _ ht _)
          (mul_nonneg hR (wt_nonneg _ ht _))) (add_le_add (hmon _)
          (mul_le_mul_of_nonneg_left (hmon _) hR)) _
    have he2 := Finset.sum_le_sum (s := Finset.range n) fun i _ => h.err n f i
    rw [moment,Finset.sum_range_succ']
    apply (c.mono (ih _) (ih _)).trans
    unfold Coin.avg at he1 he2 ⊢
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at he2
    linarith only [he1,he2]
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n k : ℕ} {r R θ : ℝ} {c : Coin}

lemma wt_monotone (n : ℕ) (hr : 0 ≤ r) (ht : r ≤ R) (f : Coeff) :
    wt n r f ≤ wt n R f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [wt,wt]
    exact add_le_add (ih _) (mul_le_mul ht (ih _) (wt_nonneg _ hr _) (hr.trans ht))

lemma wt_sq_mono (n : ℕ) (hr : 0 ≤ r) {f g : Coeff}
    (h : ∀ l : List Bool, l.length = n → f l ^ 2 ≤ g l ^ 2) :
    wt n r f ≤ wt n r g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [wt,wt]
    refine add_le_add (ih fun l hl => ?_) (mul_le_mul_of_nonneg_left (ih fun l hl => ?_) hr)
    · exact h (false::l) (by simp [hl])
    · exact h (true::l) (by simp [hl])

lemma wt_scale (n : ℕ) (r a : ℝ) (f : Coeff) :
    wt n r (fun l => a*f l) = a^2 * wt n r f := by
  induction n generalizing f with
  | zero => simp [wt,mul_pow]
  | succ n ih =>
    have hs (b : Bool) : side (fun l => a*f l) b = fun l => a*side f b l := rfl
    rw [wt,wt,hs,hs,ih,ih]
    ring

lemma wt_add (n : ℕ) (hr : 0 ≤ r) (f g : Coeff) :
    wt n r (fun l => f l+g l) ≤ 2*(wt n r f + wt n r g) := by
  induction n generalizing f g with
  | zero =>
    simp only [wt]
    linarith [sq_nonneg (f []-g [])]
  | succ n ih =>
    have hs (b : Bool) : side (fun l => f l+g l) b = fun l => side f b l+side g b l := rfl
    rw [wt,wt,wt,hs,hs]
    linarith only [ih (side f false) (side g false),
      mul_le_mul_of_nonneg_left (ih (side f true) (side g true)) hr]

lemma pin_le_wt (n : ℕ) (hr : 0 ≤ r) (f : Coeff) (i : ℕ) :
    wt n r (pin i f) ≤ wt n r f := by
  refine wt_sq_mono n hr fun l _ => ?_
  unfold pin
  split
  · exact le_rfl
  · simpa using sq_nonneg (f l)

lemma wt_total (n : ℕ) (f : Coeff) :
    wt n (1/2) f + (∑ i ∈ Finset.range n, wt n (1/2) (pin i f)) ≤ wt n 1 f := by
  induction n generalizing f with
  | zero => simp [wt]
  | succ n ih =>
    rw [Finset.sum_range_succ',pin_first,wt_succ,wt_succ n 1]
    simp_rw [wt_succ n (1/2),pin_side]
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    linarith only [ih (side f false),ih (side f true),
      wt_monotone n (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (side f true)]

def low (d : ℕ) (f : Coeff) : Coeff := fun l => if l.count true < d then f l else 0

lemma low_zero (f : Coeff) : low 0 f = (fun _ => 0) := by ext; simp [low]
lemma side_low0 (d : ℕ) (f : Coeff) :
    side (low d f) false = low d (side f false) := by ext; simp [low,side]
lemma side_low1 (d : ℕ) (f : Coeff) :
    side (low (d+1) f) true = low d (side f true) := by ext; simp [low,side]

lemma pin_low (i d : ℕ) (f : Coeff) : pin i (low d f) = low d (pin i f) := by
  ext l
  simp only [pin,low]
  split <;> split <;> simp

lemma wt_low (n d : ℕ) (hr : 0 ≤ r) (f : Coeff) :
    wt n r (low d f) ≤ wt n r f := by
  refine wt_sq_mono n hr fun l _ => ?_
  unfold low
  split
  · exact le_rfl
  · simpa using sq_nonneg (f l)

lemma wt_change (n d : ℕ) (hR : 1 ≤ R) (f : Coeff) :
    wt n R (low d f) ≤ (2*R)^d * wt n (1/2) f := by
  have hRp : 0 ≤ R := by linarith
  have hh : 1 ≤ 2*R := by linarith
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  induction n generalizing d f with
  | zero =>
    have h := wt_low 0 d hRp f
    apply h.trans
    change f [] ^ 2 ≤ (2*R)^d*(f [] ^ 2)
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hh)
  | succ n ih =>
    cases d with
    | zero =>
      rw [low_zero,wt_zero]
      exact mul_nonneg (by positivity) (wt_nonneg _ hhalf _)
    | succ d =>
      rw [wt,wt,side_low0,side_low1]
      apply (add_le_add (ih (d+1) (side f false))
        (mul_le_mul_of_nonneg_left (ih d (side f true)) hRp)).trans
      rw [pow_succ]
      exact le_of_eq (by ring)

lemma wt_remainder (n d : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1) (f : Coeff) :
    wt n r (fun l => f l - low d f l) ≤ r^d * wt n 1 f := by
  induction n generalizing d f with
  | zero =>
    rw [wt,wt]
    unfold low
    simp only [List.count_nil]
    cases d <;> simp [mul_nonneg (pow_nonneg hr _) (sq_nonneg _)]
  | succ n ih =>
    cases d with
    | zero =>
      simp only [low_zero,sub_zero,pow_zero,one_mul]
      exact wt_monotone _ hr hr' f
    | succ d =>
      have hs (b : Bool) : side (fun l => f l-low (d+1) f l) b =
          fun l => side f b l - side (low (d+1) f) b l := rfl
      rw [wt,wt,hs,hs,side_low0,side_low1]
      apply (add_le_add (ih (d+1) (side f false))
        (mul_le_mul_of_nonneg_left (ih d (side f true)) hr)).trans
      rw [pow_succ]
      exact le_of_eq (by ring)

lemma wt_centered (n : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1) (f : Coeff)
    (h : f (List.replicate n false) = 0) : wt n r f ≤ r * wt n 1 f := by
  induction n generalizing f with
  | zero => change f [] = 0 at h; simp [wt,h]
  | succ n ih =>
    rw [List.replicate_succ] at h
    rw [wt,wt]
    exact (add_le_add (ih (side f false) h) (mul_le_mul_of_nonneg_left
      (wt_monotone n hr hr' (side f true)) hr)).trans (le_of_eq (by ring))
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical

/-- The probability that the shifted polynomial takes a nonpositive value. -/
def miss : ℕ → Coin → ℝ → Coeff → ℝ
  | 0, _, m, f => if m + f [] ≤ 0 then 1 else 0
  | n+1, c, m, f => c.avg (miss n c m (atRoot f c.u)) (miss n c m (atRoot f c.v))

variable {n k : ℕ} {r R θ : ℝ} {c : Coin}

lemma miss_split (n K : ℕ) (c : Coin) (f g : Coeff) {m A : ℝ}
    (hm : 0 < m) (hA : 1 ≤ A) (hlarge : 4 ≤ A*m^2) :
    miss n c m f ≤ A^K * moment n c K g + A * moment n c 1 (fun l => f l-g l) := by
  have hA0 : 0 < A := by linarith
  induction n generalizing f g with
  | zero =>
    rw [miss,moment,moment,pow_one,←mul_pow]
    split
    next hb =>
      rcases le_total (g []) (-m/2) with h1 | h1
      · have hs : m^2 ≤ 4*g [] ^ 2 := by nlinarith
        have hl : 1 ≤ A*g [] ^ 2 := by nlinarith
        exact le_add_of_le_of_nonneg (one_le_pow₀ hl) (by positivity)
      · have hs : m^2 ≤ 4*(f [] - g [])^2 := by nlinarith
        exact le_add_of_nonneg_of_le (by positivity) (by nlinarith)
    · positivity
  | succ n ih =>
    rw [miss,moment,moment]
    apply (c.mono (ih _ (atRoot g c.u)) (ih _ (atRoot g c.v))).trans
    have he (w : ℝ) : atRoot (fun l => f l-g l) w =
        fun l => atRoot f w l-atRoot g w l := by
      ext l
      simp only [atRoot,combine,side]
      ring
    rw [he,he]
    unfold Coin.avg
    exact le_of_eq (by ring)

def Regular (n : ℕ) (f : Coeff) (e : ℝ) :=
  f (List.replicate n false) = 0 ∧ wt n 1 f ≤ 4 ∧
    ∀ i ∈ Finset.range n, wt n (1/2) (pin i f) ≤ e

lemma err_sum (n k d : ℕ) (hR : 1 ≤ R) {f : Coeff} {e : ℝ} (he : 0 ≤ e)
    (hf : Regular n f e) :
    ∑ i ∈ Finset.range n, errTerm n R k (low d f) i ≤
      (4*(2*R)^d)^k * ((2*R)^d)^2 * 4 * e := by
  let B := (2*R)^d
  have hR0 : 0 ≤ R := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hW := wt_total n f
  have h0 := wt_nonneg n (by norm_num : (0:ℝ) ≤ 1/2) f
  have hp : 0 ≤ ∑ i ∈ Finset.range n, wt n (1/2) (pin i f) :=
    Finset.sum_nonneg fun i _ => wt_nonneg _ (by norm_num) _
  have hw : wt n R (low d f) ≤ 4*B := (wt_change n d hR f).trans (by
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by linarith [hf.2.1]) hB)
  have ha (i : ℕ) (hi : i ∈ Finset.range n) : errTerm n R k (low d f) i ≤
      ((4*B)^k*B^2*e) * wt n (1/2) (pin i f) := by
    have hs : wt n R (pin i (low d f)) ≤ B * wt n (1/2) (pin i f) := by
      rw [pin_low]
      exact wt_change _ _ hR _
    have hx := wt_nonneg n (by norm_num : (0:ℝ) ≤ 1/2) (pin i f)
    unfold errTerm
    refine (mul_le_mul (pow_le_pow_left₀ (wt_nonneg _ hR0 _) hw k)
      (pow_le_pow_left₀ (wt_nonneg _ hR0 _) hs 2) (sq_nonneg _) (by positivity)).trans ?_
    simpa only [mul_assoc,sq, mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left (hf.2.2 i hi)
        (by positivity : 0 ≤ (4*B)^k*B^2*wt n (1/2) (pin i f))
  apply (Finset.sum_le_sum ha).trans
  rw [←Finset.mul_sum]
  have hl : ∑ i ∈ Finset.range n, wt n (1/2) (pin i f) ≤ 4 := by linarith [hf.2.1]
  change _ ≤ (4*B)^k*B^2*4*e
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (4*B)^k*B^2*e)).trans
    (le_of_eq (by ring))

lemma wt_tail_small {A : ℝ} (hA : 1 ≤ A) (ht : 0 < θ) (htiny : 8*A*θ ≤ 1/4)
    (k : ℕ) :
    2^(k+2) * (A^(k+2) * (4*θ)^(k+2)) ≤ 1/4 ∧
    2^(k+2) * (A * (θ^(k+2)*4)) ≤ 1/4 := by
  have ha : 0 < A := by linarith
  have h1 : (8*A*θ)^(k+2) ≤ 1/4 := by
    have hb : 0 ≤ 8*A*θ := by positivity
    exact (pow_le_of_le_one hb (by linarith) (by omega : k+2 ≠ 0)).trans htiny
  have hm : 2^(k+2) * (A^(k+2) * (4*θ)^(k+2)) ≤ 1/4 := by
    rw [←mul_pow,←mul_pow,show (2:ℝ)*(A*(4*θ)) = 8*A*θ by ring]
    exact h1
  refine ⟨hm,le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hm⟩
  rw [mul_pow]
  have h2 : 4*A ≤ A^(k+2)*4^(k+2) := by
    rw [mul_comm 4 A]
    exact mul_le_mul (le_self_pow₀ hA (by omega)) (le_self_pow₀ (by norm_num)
      (by omega : k+2 ≠ 0)) (by norm_num) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg ht.le (k+2))]

theorem miss_small (c : Coin) (k : ℕ) {A θ : ℝ} (hA : 1 ≤ A)
    (ht : 0 < θ) (ht' : θ ≤ 1) (htiny : 8*A*θ ≤ 1/4)
    (hvar : 10*((k:ℝ)+2)*c.var ≤ θ) :
    ∃ e : ℝ, 0 < e ∧ ∀ n : ℕ, ∀ f : Coeff, Regular n f e → ∀ m : ℝ,
      0 < m → 4 ≤ A*m^2 → 2^(k+2) * miss n c m f ≤ 1 := by
  obtain ⟨R,hR⟩ := comparison_exists c k ht.le ht' hvar
  let B := (4*(2*R)^(k+2))^k * ((2*R)^(k+2))^2 * 4
  have ha : 0 < A := by linarith
  have hr : 0 < R := by linarith [hR.large]
  have hb : 0 < B := by unfold B; positivity
  let e : ℝ := 1 / (2 * 2^(k+2) * A^(k+2) * B)
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,?_⟩
  intro n f hf m hm h4
  let g := low (k+2) f
  have hV : c.var ≤ θ := by
    have hh := c.var_nonneg
    nlinarith [show 0 ≤ (k:ℝ) by positivity]
  have h₁ : moment n c (k+2) g ≤ (4*θ)^(k+2)+B*e := by
    apply (hR.tensor ht.le ht' _ _).trans
    have hmain : wt n θ g ≤ 4*θ := by
      apply (wt_low _ _ ht.le _).trans
      apply (wt_centered _ ht.le ht' _ hf.1).trans
      nlinarith [hf.2.1]
    exact add_le_add (pow_le_pow_left₀ (wt_nonneg _ ht.le _) hmain _) (err_sum _ _ _ hR.large he.le hf)
  have h₂ : moment n c 1 (fun l => f l - g l) ≤ θ^(k+2)*4 := by
    rw [moment_one]
    apply (wt_remainder n (k+2) c.var_nonneg (hV.trans ht') f).trans
    exact mul_le_mul (pow_le_pow_left₀ c.var_nonneg hV _) hf.2.1 (wt_nonneg _ zero_le_one _)
      (by positivity)
  have h₃ : 2^(k+2) * A^(k+2) * B * e = 1/2 := by
    unfold e
    field_simp
  have h₄ := wt_tail_small hA ht htiny k
  apply le_trans (mul_le_mul_of_nonneg_left (miss_split n (k+2) c f g hm hA h4) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (pow_nonneg ha.le (k+2))) (mul_le_mul_of_nonneg_left h₂ ha.le))
    (by positivity))
  linarith only [h₃,h₄.1,h₄.2]
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n : ℕ} {p q r : ℝ} {c : Coin}

def dev (p : ℝ) := Real.sqrt (p*(1-p))

def part (p : ℝ) (a : V n) (b : Bool) (f : V n → ℝ) (x : V n) :=
  if b then dev p * (f (x+a)-f x) else flip p a f x

/-- Expansion of a function of the sum in the normalized biased basis. -/
def coeffs (p : ℝ) : List (V n) → (V n → ℝ) → Coeff
  | [], f => fun _ => f 0
  | a::l, f => fun s => match s with
    | [] => 0
    | b::u => coeffs p l (part p a b f) u

lemma side_coeffs (l : List (V n)) (a : V n) (f : V n → ℝ) (p : ℝ) (b : Bool) :
    side (coeffs p (a::l) f) b = coeffs p l (part p a b f) := rfl

lemma part_false (p : ℝ) (a : V n) (f : V n → ℝ) : part p a false f = flip p a f := rfl

lemma coeffs_lin (l : List (V n)) (p : ℝ) (f g : V n → ℝ) (u v : ℝ) :
    coeffs p l (fun x => u*f x + v*g x) =
      fun s => u*coeffs p l f s + v*coeffs p l g s := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    ext s
    cases s with
    | nil => simp [coeffs]
    | cons b s =>
      have hp : part p a b (fun x => u*f x + v*g x) =
          fun x => u*part p a b f x + v*part p a b g x := by
        ext x
        cases b <;> simp only [part,flip,Bool.false_eq_true,if_false,if_true] <;> ring
      simp only [coeffs,hp,ih]

lemma coeffs_zeros (l : List (V n)) (p : ℝ) :
    coeffs p l (fun _ => 0) = fun _ => 0 := by
  simpa using coeffs_lin l p (fun _ => 0) (fun _ => 0) 0 0

lemma coeffs_mean (l : List (V n)) (p : ℝ) (f : V n → ℝ) :
    coeffs p l f (List.replicate l.length false) = noise p l f 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.length_cons,List.replicate_succ]; exact ih (flip p a f)

lemma coeffs_norm (l : List (V n)) (hp : 0 < p) (hp' : p < 1) (f : V n → ℝ) :
    wt l.length 1 (coeffs p l f) = noise p l (fun x => f x ^ 2) 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,wt,side_coeffs,side_coeffs,ih,ih,noise]
    have he : flip p a (fun x => f x ^ 2) =
        fun x => 1 * (part p a false f x)^2 + 1*(part p a true f x)^2 := by
      ext x
      have hs : dev p ^ 2 = p*(1-p) := Real.sq_sqrt (mul_nonneg hp.le (by linarith))
      simp only [part,flip,Bool.false_eq_true,if_false,if_true,mul_pow,hs]
      ring
    rw [he,noise_lin]
    simp

lemma coeffs_inactive (l : List (V n)) {a : V n} (i : ℕ) (hi : l[i]? = some a)
    (p : ℝ) (f : V n → ℝ) (h : ∀ x, f (x+a) = f x) :
    pin i (coeffs p l f) = fun _ => 0 := by
  induction l generalizing i f with
  | nil => simp at hi
  | cons b l ih =>
    ext s
    cases s with
    | nil => simp [pin]
    | cons t s =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
        subst b
        cases t with
        | false => simp [pin]
        | true =>
          have he : part p a true f = fun _ => 0 := by ext x; simp [part,h]
          simp [pin,coeffs,he,coeffs_zeros]
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        have he : ∀ x, part p b t f (x+a) = part p b t f x := by
          intro x
          simp only [part,flip,add_right_comm x a b,h]
        simpa only [pin,coeffs,List.getElem?_cons_succ] using
          congrFun (ih i hi (part p b t f) he) s

lemma coeffs_root (l : List (V n)) (a : V n) (f : V n → ℝ) {w : ℝ}
    (hw : w * dev p = r-p) :
    atRoot (coeffs p (a::l) f) w = coeffs p l (flip r a f) := by
  have he : flip r a f = fun x => 1 * part p a false f x + w*part p a true f x := by
    ext x
    simp only [part,flip,Bool.false_eq_true,if_false,if_true]
    linarith only [congrArg (fun z => z*(f (x+a)-f x)) hw]
  unfold atRoot combine
  rw [he,coeffs_lin,side_coeffs,side_coeffs]
  simp

lemma coeffs_miss (l : List (V n)) (f : V n → ℝ) (m : ℝ)
    (hu : c.u * dev p = r-p) (hv : c.v * dev p = 1-r-p) :
    miss l.length c m (coeffs p l f) =
    noise c.q l (fun x => if m+noise r l f x ≤ 0 then 1 else 0) 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,miss,coeffs_root l a f hu,coeffs_root l a f hv,ih,ih,
      noise_cons a l (p := c.q),show noise r (a::l) f = noise r l (flip r a f) from rfl]
    have he : flip (1-r) a f = fun x => flip r a f (x+a) := by
      ext x
      simp only [flip,endTwo]
      ring
    have he' : (fun x => if m+noise r l (flip r a f) (x+a) ≤ 0 then (1:ℝ) else 0) =
      fun x => (fun y => if m+noise r l (flip r a f) y ≤ 0 then (1:ℝ) else 0) (x+a) := rfl
    rw [he,noise_add,he',noise_add l (fun y => if m+noise r l (flip r a f) y ≤ 0 then (1:ℝ) else 0) a]
    unfold Coin.avg flip
    simp

lemma split_noise (hp : 0 < p) (hp' : p ≤ 1/2) (hq : 0 < q) (hq' : q < p) :
    ∃ (r : ℝ) (c : Coin), c.q = q ∧ c.u * dev p = r-p ∧ c.v * dev p = 1-r-p ∧
      c.var * p ≤ 2*q := by
  let r := (p-q)/(1-2*q)
  have hd : 0 < 1 - 2*q := by linarith
  have hr : r*(1-2*q)=p-q := div_mul_cancel₀ _ hd.ne'
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hd.le
  have hr1 : r ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  have hs : dev p ^ 2 = p*(1-p) := Real.sq_sqrt (mul_nonneg hp.le (by linarith))
  have hs0 : 0 < dev p := Real.sqrt_pos.mpr (mul_pos hp (by linarith))
  let w := (1-2*r)/dev p
  have hw : w * dev p = 1-2*r := div_mul_cancel₀ _ hs0.ne'
  let c : Coin := ⟨q,-q*w,(1-q)*w,hq,by linarith,by ring⟩
  refine ⟨r,c,rfl,?_,?_,?_⟩
  · change -q*w*dev p = _
    rw [mul_assoc,hw]
    linarith
  · change (1-q)*w*dev p = _
    rw [mul_assoc,hw]
    linarith
  · have hww : w^2*p ≤ 2 := by
      have he : w^2*(p*(1-p))=(1-2*r)^2 := by rw [←hs,←mul_pow,hw]
      have hh : (1-2*r)^2 ≤ 1 := by nlinarith
      nlinarith only [he,hh,mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ w^2*p)]
    have hc : c.var = q*(1-q)*w^2 := by unfold Coin.var Coin.avg c; dsimp; ring
    rw [hc]
    linarith only [mul_le_mul_of_nonneg_left hww hq.le,
      show 0 ≤ q^2*w^2*p by positivity]
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n : ℕ} {p q r : ℝ}

def center (p : ℝ) (l : List (V n)) (f : V n → ℝ) (x : V n) := f x - noise p l f 0

lemma noise_sub_const (l : List (V n)) (f : V n → ℝ) (p t : ℝ) :
    noise p l (fun x => f x-t) = fun x => noise p l f x - t := by
  simpa only [noise_const,one_mul,neg_one_mul,sub_eq_add_neg] using
    (noise_lin (p := p) l f (fun _ => t) 1 (-1))

lemma Anti.smooth {a : V n} {f : V n → ℝ} (h : Anti a f) (l : List (V n)) (p : ℝ) :
    Anti a (noise p l f) := by
  induction l with
  | nil => exact h
  | cons b l ih =>
    rw [noise_cons]
    intro x
    simp only [flip,add_right_comm x a b,ih x,ih (x+b)]
    ring

lemma coeffs_bad {c : Coin} (l : List (V n)) (f : V n → ℝ)
    (hu : c.u * dev p = r-p) (hv : c.v * dev p = 1-r-p) :
    miss l.length c (noise p l f 0) (coeffs p l (center p l f)) =
      ∑ x, mass l c.q x * bad (noise r l f) x := by
  rw [coeffs_miss _ _ _ hu hv,noise_eq_sum]
  unfold center
  rw [noise_sub_const]
  simp only [add_sub_cancel,bad]

theorem level_gain {δ A θ : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A) (hδA : 4 ≤ A*δ^2)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hsmall : 8*A*θ ≤ 1/4) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hq : 0 < q) (hq' : q < p) {k : ℕ} (hk : 32 ≤ k)
    (htiny : 2^(k+2)*q ≤ 1) (hvar : 10*((k:ℝ)+2)*(2*q) ≤ θ*p) :
    ∃ e : ℝ, 0 < e ∧ ∀ n : ℕ, ∀ l : List (V n), ∀ a : V n, ∀ f : V n → ℝ,
      Anti a f → δ ≤ noise p l f 0 → Regular l.length (coeffs p l (center p l f)) e →
        ((k:ℝ)+2) / 8 * q ≤ gain (mass l q) q a := by
  obtain ⟨r,c,he,hu,hv,hcv⟩ := split_noise hp hp' hq hq'
  have hc : 10*((k:ℝ)+2)*c.var ≤ θ := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hcv (by positivity)).trans hvar
  obtain ⟨e,he0,hh⟩ := miss_small c k hA ht ht' hsmall hc
  refine ⟨e,he0,?_⟩
  intro n l a f ha hm hf
  have h0 := hh _ _ hf _ (hδ.trans_le hm)
    (hδA.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hm _) (by linarith)))
  rw [coeffs_bad _ _ hu hv,he] at h0
  have hq1 : q < 1 := by linarith
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    gain_high (massLaw l hq.le hq1.le) (ha.smooth l r) (by omega) hq hq1 htiny h0
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n J : ℕ} {p δ : ℝ} {a : V n} {l : List (V n)}

def Inv (a : V n) (f : V n → ℝ) := ∀ x, f (x+a) = f x

def Robust (l : List (V n)) (p δ : ℝ) (J : ℕ) (a : V n) :=
  ∀ S : Finset (V n), S ⊆ l.toFinset → S.card ≤ J →
    ∃ f : V n → ℝ, Anti a f ∧ (∀ x, |f x| ≤ 1) ∧ δ ≤ noise p l f 0 ∧
      ∀ b ∈ S, Inv b f

def expansion (l : List (V n)) (p : ℝ) (f : V n → ℝ) := coeffs p l (center p l f)
def influence (l : List (V n)) (p : ℝ) (f : V n → ℝ) (i : ℕ) :=
  wt l.length (1/2) (pin i (expansion l p f))

lemma noise_plus (l : List (V n)) (p : ℝ) (f g : V n → ℝ) :
    noise p l (fun x => f x + g x) = fun x => noise p l f x + noise p l g x := by
  simpa using (noise_lin (p := p) l f g 1 1)

lemma noise_scale (l : List (V n)) (p u : ℝ) (f : V n → ℝ) :
    noise p l (fun x => u*f x) = fun x => u*noise p l f x := by
  simpa using (noise_lin (p := p) l f f u 0)

lemma expansion_add (l : List (V n)) (p : ℝ) (f g : V n → ℝ) :
    expansion l p (fun x => f x+g x) = fun s => expansion l p f s + expansion l p g s := by
  have he : center p l (fun x => f x+g x) = fun x => 1*center p l f x+1*center p l g x := by
    unfold center
    rw [noise_plus]
    ext x
    ring
  unfold expansion
  rw [he,coeffs_lin]
  simp

lemma expansion_scale (l : List (V n)) (p u : ℝ) (f : V n → ℝ) :
    expansion l p (fun x => u*f x) = fun s => u*expansion l p f s := by
  have he : center p l (fun x => u*f x) = fun x => u*center p l f x := by
    unfold center
    rw [noise_scale]
    ext x
    ring
  unfold expansion
  rw [he]
  simpa using coeffs_lin l p (center p l f) f u 0

lemma pin_add (i : ℕ) (f g : Coeff) :
    pin i (fun s => f s+g s) = fun s => pin i f s+pin i g s := by
  ext s
  unfold pin
  split <;> simp

lemma influence_scale (l : List (V n)) (p u : ℝ) (f : V n → ℝ) (i : ℕ) :
    influence l p (fun x => u*f x) i = u^2 * influence l p f i := by
  have hs : pin i (fun s => u*expansion l p f s) = fun s => u*pin i (expansion l p f) s := by
    ext s
    unfold pin
    split <;> simp
  unfold influence
  rw [expansion_scale,hs,wt_scale]

lemma expansion_norm (l : List (V n)) (hp : 0 < p) (hp' : p < 1)
    {f : V n → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    wt l.length 1 (expansion l p f) ≤ 4*M^2 := by
  have he : |noise p l f 0| ≤ M := by
    have hu := noise_mono hp.le hp'.le l (g := fun _ => M)
      (fun x => (abs_le.mp (hf x)).2) 0
    have hd := noise_mono hp.le hp'.le l (f := fun _ => -M)
      (fun x => (abs_le.mp (hf x)).1) 0
    rw [noise_const] at hu hd
    exact abs_le.mpr ⟨hd,hu⟩
  have hh (x : V n) : center p l f x ^ 2 ≤ 4*M^2 := by
    have h : |center p l f x| ≤ M+M :=
      (abs_sub _ _).trans (add_le_add (hf x) he)
    nlinarith [abs_nonneg (center p l f x),sq_abs (center p l f x)]
  unfold expansion
  rw [coeffs_norm l hp hp']
  have hm := noise_mono hp.le hp'.le l hh 0
  rwa [noise_const] at hm

lemma few_influential (hp : 0 < p) (hp' : p < 1) (hJ : 0 < J)
    (f : V n → ℝ) (hf : ∀ x, |f x| ≤ J) :
    ((Finset.range l.length).filter fun i => (J:ℝ) < influence l p f i).card ≤ 4*J := by
  let S := (Finset.range l.length).filter fun i => (J:ℝ) < influence l p f i
  have htot := wt_total l.length (expansion l p f)
  have hnorm := expansion_norm l hp hp' hf
  have ht : (∑ i ∈ Finset.range l.length, influence l p f i) ≤ 4*(J:ℝ)^2 := by
    unfold influence
    linarith only [htot,hnorm,wt_nonneg l.length (by norm_num : (0:ℝ) ≤ 1/2) (expansion l p f)]
  have hs : (S.card:ℝ)*J ≤ 4*(J:ℝ)^2 := calc
    _ = ∑ _i ∈ S, (J:ℝ) := by simp
    _ ≤ ∑ i ∈ S, influence l p f i :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ Finset.range l.length, influence l p f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        wt_nonneg _ (by norm_num) _
    _ ≤ _ := ht
  have hh : (S.card:ℝ) ≤ 4*J := by
    apply le_of_mul_le_mul_right _ (show 0 < (J:ℝ) by exact_mod_cast hJ)
    linarith only [hs]
  exact_mod_cast hh

lemma Robust.sumTest (h : Robust l p δ (4*J) a) (hp : 0 < p) (hp' : p < 1)
    (hJ : 0 < J) (j : ℕ) (hj : j ≤ J) :
    ∃ f : V n → ℝ, Anti a f ∧ (∀ x, |f x| ≤ j) ∧ (j:ℝ)*δ ≤ noise p l f 0 ∧
      ∀ i ∈ Finset.range l.length, influence l p f i ≤ 2*(J+4:ℝ) := by
  induction j with
  | zero =>
    refine ⟨fun _ => 0, fun x => by simp,fun _ => by simp,by simp [noise_const],?_⟩
    intro i _
    have he := pin_le_wt l.length (by norm_num : (0:ℝ) ≤ 1/2)
      (expansion l p (fun _ => 0)) i
    apply he.trans
    apply (wt_monotone _ (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 1) _).trans
    apply (expansion_norm l hp hp' (M := 0) (f := fun _ => 0) (by simp)).trans
    have : (0:ℝ) ≤ J := by positivity
    linarith
  | succ j ih =>
    obtain ⟨f,ha,hf,hm,hi⟩ := ih (by omega)
    let T := (Finset.range l.length).filter fun i => (J:ℝ) < influence l p f i
    have hT : T.card ≤ 4*J := few_influential hp hp' hJ f
      (fun x => (hf x).trans (by exact_mod_cast (show j ≤ J by omega)))
    let atPos := fun i : ℕ => (l[i]?).getD 0
    let S := T.image atPos
    have hpos (i : ℕ) (hil : i ∈ Finset.range l.length) : l[i]? = some (atPos i) := by
      unfold atPos
      rw [List.getElem?_eq_getElem (Finset.mem_range.mp hil)]
      rfl
    have hs : S ⊆ l.toFinset := by
      intro b hb
      obtain ⟨i,hit,rfl⟩ := Finset.mem_image.mp hb
      have he := hpos i (Finset.mem_filter.mp hit).1
      rw [List.getElem?_eq_getElem (Finset.mem_range.mp (Finset.mem_filter.mp hit).1)] at he
      rw [←Option.some.inj he,List.mem_toFinset]
      exact List.getElem_mem _
    obtain ⟨g,hga,hg,hd,hb⟩ := h S hs (Finset.card_image_le.trans hT)
    refine ⟨fun x => f x+g x,?_,?_,?_,?_⟩
    · intro x
      simp only [ha x,hga x]
      ring
    · intro x
      push_cast
      exact (abs_add_le _ _).trans (add_le_add (hf _) (hg _))
    · rw [noise_plus]
      push_cast
      linarith
    · intro i hil
      rw [influence,expansion_add,pin_add]
      by_cases hit : i ∈ T
      · have hinv := hb (atPos i) (Finset.mem_image_of_mem atPos hit)
        have he : pin i (expansion l p g) = fun _ => 0 :=
          coeffs_inactive l i (hpos i hil) p (center p l g)
            (fun x => by unfold center; rw [hinv x])
        rw [he]
        simp only [add_zero]
        exact hi i hil
      · have hif : influence l p f i ≤ J := le_of_not_gt fun h => hit
          (Finset.mem_filter.mpr ⟨hil,h⟩)
        have hig : influence l p g i ≤ 4 := by
          apply (pin_le_wt l.length (by norm_num : (0:ℝ) ≤ 1/2) _ i).trans
          apply (wt_monotone _ (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 1) _).trans
          simpa using expansion_norm l hp hp' hg
        exact (wt_add _ (by norm_num) _ _).trans
          (mul_le_mul_of_nonneg_left (add_le_add hif hig) (by norm_num))
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n J : ℕ} {p δ : ℝ} {a : V n} {l : List (V n)}

theorem Robust.test (h : Robust l p δ (4*J) a) (hp : 0 < p) (hp' : p < 1)
    (hJ : 0 < J) {e : ℝ} (he : 10 ≤ e*J) :
    ∃ f : V n → ℝ, Anti a f ∧ δ ≤ noise p l f 0 ∧
      Regular l.length (expansion l p f) e := by
  obtain ⟨g,ha,hg,hm,hi⟩ := h.sumTest hp hp' hJ J le_rfl
  have hJ' : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hJ1 : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J from hJ)
  let f (x : V n) := (J:ℝ)⁻¹*g x
  have hf (x : V n) : |f x| ≤ 1 := by
    unfold f; rw [abs_mul,abs_inv,abs_of_pos hJ']
    exact (inv_mul_le_iff₀ hJ').mpr (by simpa using hg x)
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro x
    unfold f
    rw [ha x,mul_neg]
  · unfold f
    rw [noise_scale]
    exact (le_inv_mul_iff₀ hJ').mpr hm
  · unfold expansion center
    simp only [coeffs_mean,noise_sub_const,sub_self]
  · simpa using expansion_norm l hp hp' hf
  · intro i hil
    change influence l p f i ≤ e
    unfold f
    rw [influence_scale,inv_pow,inv_mul_le_iff₀ (by positivity : (0:ℝ) < (J:ℝ)^2)]
    apply (hi i hil).trans
    linarith only [mul_le_mul_of_nonneg_right he hJ'.le,hJ1]
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n t : ℕ} {A : Finset (V n)} {p δ : ℝ}

def StepBound (A : Finset (V n)) (δ : ℝ) (d : V n → ℝ) :=
  ∀ a ∈ A, ∀ x, d (x+a) ≤ d x + δ

lemma StepBound.lower {d : V n → ℝ} (h : StepBound A δ d) {a : V n} (ha : a ∈ A)
    (x : V n) : d x ≤ d (x+a) + δ := by simpa only [endTwo] using h a ha (x+a)

lemma step_span (A : Finset (V n)) (hδ : 0 ≤ δ)
    {d : V n → ℝ} (h : StepBound A δ d) {v : V n}
    (hv : v ∈ Submodule.span (ZMod 2) (A : Set (V n))) :
    d v ≤ d 0 + n*δ := by
  obtain ⟨s,hs,hspan,hlin⟩ := exists_linearIndependent (ZMod 2) (A : Set (V n))
  have hcard : s.toFinset.card ≤ n := by
    simpa [V] using hlin.fintype_card_le_finrank
  have hsub : s.toFinset ⊆ A := by
    intro x hx
    exact hs (by simpa using hx)
  have hh : v ∈ Submodule.span (ZMod 2) (s.toFinset : Set (V n)) := by
    rw [Set.coe_toFinset,hspan]
    exact hv
  obtain ⟨l,hl,hmem,rfl⟩ := reachOfSpan s.toFinset hsub hh
  have aux (l : List (V n)) (hmem : ∀ a ∈ l, a ∈ A) :
      d l.sum ≤ d 0 + l.length*δ := by
    induction l with
    | nil => simp
    | cons a l ih =>
      specialize ih (fun b hb => hmem b (List.mem_cons_of_mem a hb))
      rw [List.sum_cons,add_comm,List.length_cons]
      push_cast
      linarith [h a (hmem a List.mem_cons_self) l.sum]
  exact (aux l hmem).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hl.trans hcard) hδ))

lemma distance_witness (ha : IsBlocking n t A) (ht : 0 < t) {v : V n}
    {D : ℝ} (hd : ∀ r : ℕ, Reach A v r → D ≤ r) :
    ∃ d : V n → ℝ, d 0 = 0 ∧ D ≤ d v ∧ StepBound A 1 d := by
  have hw (x : V n) : ∃ r, Reach A x r := by
    obtain ⟨r,h,_⟩ := basicWalk ht ha x
    exact ⟨r,h⟩
  let d (x : V n) : ℕ := Nat.find (hw x)
  have hreach (x : V n) : Reach A x (d x) := Nat.find_spec (hw x)
  have hd0 : d 0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hw 0) Reach.zero)
  refine ⟨fun x => (d x:ℝ),by simp [hd0],hd _ (hreach v),?_⟩
  intro a ha x
  have hh : d (x+a) ≤ d x+1 := Nat.find_min' (hw (x+a))
    ((hreach x).add (Reach.single ha))
  change (d (x+a):ℝ) ≤ (d x:ℝ) + 1
  exact_mod_cast hh

lemma StepBound.smooth {d : V n → ℝ} (h : StepBound A δ d) (l : List (V n))
    (hp : 0 ≤ p) (hp' : p ≤ 1) : StepBound A δ (noise p l d) := by
  intro a ha x
  have hh := noise_mono hp hp' l (h a ha) x
  rw [noise_add,noise_plus,noise_const] at hh
  exact hh

lemma noise_close {d : V n → ℝ} (h : StepBound A 1 d) (l : List (V n))
    (hl : ∀ a ∈ l, a ∈ A) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : V n) :
    |noise p l d x - d x| ≤ p*l.length := by
  induction l with
  | nil => simp [noise]
  | cons a l ih =>
    specialize ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    have ha := hl a List.mem_cons_self
    have h1 := (h.smooth l hp hp') a ha x
    have h2 := (h.smooth l hp hp').lower ha x
    obtain ⟨h₁,h₂⟩ := abs_le.mp ih
    rw [noise_cons,flip,List.length_cons,abs_le]
    push_cast
    constructor <;> nlinarith

lemma Inv.smooth {d : V n → ℝ} {a : V n} (h : Inv a d)
    (l : List (V n)) (p : ℝ) : Inv a (noise p l d) := by
  intro x
  have he : (fun y => d (y+a)) = d := funext h
  have hh := (noise_add (p := p) l d a)
  rw [he] at hh
  exact (congrFun hh x).symm

lemma erase_steps (l : List (V n)) (d : V n → ℝ) (a : V n) (ha : a ∈ l) :
    Inv a (noise (1/2) l d) := by
  induction l generalizing d with
  | nil => simp at ha
  | cons b l ih =>
    rw [noise]
    rcases List.mem_cons.mp ha with rfl|ha
    · apply Inv.smooth
      intro x
      simp only [flip,endTwo]
      ring
    · exact ih _ ha
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n t q J m : ℕ} {A : Finset (V n)} {p δ : ℝ}

def slow (A : Finset (V n)) (F : V n → ℝ) (δ : ℝ) :=
  A.filter fun a => ∀ x, F (x+a) ≤ F x + δ

lemma slow_misses (hδ : 0 ≤ δ) (A : Finset (V n)) (F : V n → ℝ) (v : V n)
    (h : F 0 + n*δ < F v) :
    v ∉ Submodule.span (ZMod 2) (slow A F δ : Set (V n)) := by
  intro hv
  exact h.not_ge (step_span _ hδ (fun a ha => (Finset.mem_filter.mp ha).2) hv)

lemma detector {a : V n} (ha : a ∈ A) {d : V n → ℝ} (hd : StepBound A 1 d)
    (l : List (V n)) (p : ℝ)
    (h : a ∉ Submodule.span (ZMod 2) (slow A (noise p l d) δ : Set (V n))) :
    ∃ f : V n → ℝ, Anti a f ∧ (∀ y, |f y| ≤ 1) ∧ δ ≤ noise p l f 0 ∧
      ∀ b, Inv b d → Inv b f := by
  have hh : ¬∀ x, noise p l d (x+a) ≤ noise p l d x + δ := by
    intro he
    exact h (Submodule.subset_span (Finset.mem_filter.mpr ⟨ha,he⟩))
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  let f (y : V n) := d (y+(x+a)) - d (y+x)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro y
    unfold f
    rw [add_right_comm y a (x+a),add_right_comm y a x,add_assoc y x a,
      add_assoc, endTwo]
    ring
  · intro y
    unfold f
    rw [←add_assoc,abs_le]
    constructor <;> linarith [hd a ha (y+x),hd.lower ha (y+x)]
  · have he : f = fun y => 1*d (y+(x+a))+(-1)*d (y+x) := by
      ext y; unfold f; ring
    rw [he,noise_lin _ (fun y => d (y+(x+a))) (fun y => d (y+x)),noise_add,noise_add]
    simp only [zero_add]
    linarith
  · intro b hb y
    unfold f
    rw [add_right_comm y b (x+a),add_right_comm y b x,hb,hb]

/-- A bounded family of coordinate masks suffices, by grouping the dictionary. -/
theorem robust_exists (ha : IsBlocking n t A) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hδ : 0 < δ) (hn : 0 < n) (l : List (V n)) (hl : ∀ x ∈ l, x ∈ A)
    (hcost : p*l.length ≤ δ*n)
    {d : V n → ℝ} (hstep : StepBound A 1 d) (hd0 : d 0 = 0)
    {v : V n} (hfar : 8*δ*n ≤ d v)
    (hq : 0 < q) (ht : 2^q ≤ t) (hsize : l.length ≤ q*m) (hm : (J:ℝ)*m ≤ δ*n) :
    ∃ a ∈ A, Robust l p δ J a := by
  obtain ⟨color,hcolor⟩ := finiteGroups l.toFinset hq (l.toFinset_card_le.trans hsize)
  let group (i : Fin q) := l.toFinset.filter fun b => color b = i
  let S (I : Finset (Fin q)) := if I.card ≤ J then I.biUnion group else ∅
  have hs (I : Finset (Fin q)) : (S I).card ≤ J*m := by
    unfold S
    split
    next hi =>
      calc
        _ ≤ ∑ i ∈ I, (group i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ I, m := Finset.sum_le_sum fun i _ => hcolor i
        _ = I.card*m := by simp
        _ ≤ J*m := Nat.mul_le_mul_right _ hi
    · simp
  have hsa (I : Finset (Fin q)) : ∀ b ∈ (S I).toList, b ∈ A := by
    intro b hb
    rw [Finset.mem_toList] at hb
    unfold S at hb
    split at hb
    · obtain ⟨i,_,hib⟩ := Finset.mem_biUnion.mp hb
      exact hl b (List.mem_toFinset.mp (Finset.mem_filter.mp hib).1)
    · simp at hb
  let D (I : Finset (Fin q)) := noise (1/2) (S I).toList d
  let F (I : Finset (Fin q)) := noise p l (D I)
  have hD (I : Finset (Fin q)) : StepBound A 1 (D I) :=
    hstep.smooth _ (by norm_num) (by norm_num)
  have he (I : Finset (Fin q)) (x : V n) : |F I x - d x| ≤ 2*δ*n := by
    have h₁ : |F I x-D I x| ≤ δ*n := (noise_close (hD I) l hl hp hp' x).trans hcost
    have h₂ : |D I x-d x| ≤ δ*n := by
      apply (noise_close hstep _ (hsa I) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) x).trans
      rw [Finset.length_toList]
      have hi : ((S I).card:ℝ) ≤ J*(m:ℝ) := by exact_mod_cast hs I
      linarith [Nat.cast_nonneg (α := ℝ) (S I).card]
    linarith [abs_sub_le (F I x) (D I x) (d x)]
  let U (I : Finset (Fin q)) :=
    Submodule.span (ZMod 2) (slow A (F I) δ : Set (V n))
  have hmiss (I : Finset (Fin q)) : v ∉ U I := by
    apply slow_misses hδ.le
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    linarith [(abs_le.mp (he I 0)).2,(abs_le.mp (he I v)).1,mul_pos hδ hn']
  obtain ⟨a,haA,haU⟩ := escape ha (by simpa using ht : Fintype.card (Finset (Fin q)) ≤ t) U v hmiss
  refine ⟨a,haA,?_⟩
  intro T hT hTJ
  let I := T.image color
  have hI : I.card ≤ J := Finset.card_image_le.trans hTJ
  obtain ⟨f,hfa,hf,hfδ,hfi⟩ := detector haA (hD I) l p (haU I)
  refine ⟨f,hfa,hf,hfδ,?_⟩
  intro b hb
  apply hfi
  apply erase_steps
  rw [Finset.mem_toList]
  unfold S
  rw [if_pos hI]
  exact Finset.mem_biUnion.mpr ⟨color b,Finset.mem_image_of_mem _ hb,
    Finset.mem_filter.mpr ⟨hT hb,rfl⟩⟩
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical
variable {n L : ℕ} {p P A θ δ : ℝ}

lemma Regular.mono {f : Coeff} {e e' : ℝ} (h : Regular n f e) (hle : e ≤ e') :
    Regular n f e' := ⟨h.1,h.2.1,fun i hi => (h.2.2 i hi).trans hle⟩

/-- Use one accuracy for the finite sequence of dyadic scales. -/
theorem costly (hδ : 0 < δ) (hA : 1 ≤ A) (hδA : 4 ≤ A*δ^2)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hsmall : 8*A*θ ≤ 1/4) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hP : 0 < P) (hP' : P < p) (hvar : 680*P ≤ θ*p) (L : ℕ)
    (htiny : 2^(32*2^L+2)*p ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ ∀ n : ℕ, ∀ l : List (V n), ∀ a : V n, ∀ f : V n → ℝ,
      Anti a f → δ ≤ noise p l f 0 → Regular l.length (coeffs p l (center p l f)) e →
        4*P*L ≤ cost l P L a := by
  induction L with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intros
    simp [cost]
  | succ L ih =>
    let k := 32*2^L
    have h₁ : (1:ℕ) ≤ 2^L := one_le_pow₀ (by decide)
    have hk : 32 ≤ k := by unfold k; omega
    have hk' : (k:ℝ) = 32*(2:ℝ)^L := by unfold k; push_cast; rfl
    have htiny' : 2^(k+2)*p ≤ 1 := by
      apply le_trans _ htiny
      apply mul_le_mul_of_nonneg_right _ hp.le
      exact pow_le_pow_right₀ (by norm_num) (by unfold k; rw [pow_succ]; omega)
    obtain ⟨e,he,h₀⟩ := ih htiny'
    let q := rate P L
    have hq : 0 < q := by unfold q rate; positivity
    have hqP : q ≤ P := div_le_self hP.le (one_le_pow₀ (by norm_num))
    have hq' := hqP.trans_lt hP'
    have hqc : 2^(k+2)*q ≤ 1 :=
      (mul_le_mul_of_nonneg_left hq'.le (by positivity)).trans htiny'
    have hqc' : (2:ℝ)^L * q = P := by
      unfold q rate
      rw [mul_div_cancel₀ _ (by positivity)]
    have hv : 10*((k:ℝ)+2)*(2*q) ≤ θ*p := by
      rw [hk']
      linarith only [hqc',hqP,hvar]
    obtain ⟨e',he',h₁⟩ := level_gain hδ hA hδA ht ht' hsmall hp hp' hq hq' hk hqc hv
    refine ⟨min e e',lt_min he he',?_⟩
    intro n l a f ha hm hf
    have ha₁ := h₀ n l a f ha hm (hf.mono (min_le_left _ _))
    have ha₂ := h₁ n l a f ha hm (hf.mono (min_le_right _ _))
    have hhi : 4*P ≤ gain (mass l q) q a := by
      apply le_trans _ ha₂
      rw [hk']
      linarith only [hqc',hq]
    rw [cost,Finset.sum_range_succ]
    push_cast
    unfold cost at ha₁
    unfold q at hhi
    linarith only [ha₁,hhi]
end
end BlockDiam

namespace BlockDiam
noncomputable section
open scoped Classical

lemma choose_scales {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (M L : ℕ) (p P e : ℝ), 0 < M ∧ 0 < p ∧ p ≤ 1/2 ∧ p*M = δ ∧
      0 < P ∧ P ≤ 1/2 ∧ 0 < e ∧ 2 + M*(4*P) < M*(4*P*L) ∧
      ∀ n : ℕ, ∀ l : List (V n), ∀ a : V n, ∀ f : V n → ℝ,
      Anti a f → δ ≤ noise p l f 0 → Regular l.length (expansion l p f) e →
        4*P*L ≤ cost l P L a := by
  let A := 4/δ^2
  have ha : 0 < A := by unfold A; positivity
  have hδA : A*δ^2 = 4 := div_mul_cancel₀ _ (by positivity)
  have hA : 1 ≤ A := by
    apply (le_div_iff₀ (by positivity : 0 < δ^2)).mpr
    nlinarith
  let θ := 1/(32*A)
  have ht : 0 < θ := by unfold θ; positivity
  have heq : θ*(32*A)=1 := div_mul_cancel₀ _ (by positivity)
  have ht' : θ ≤ 1 := by nlinarith
  have hsmall : 8*A*θ ≤ 1/4 := by linarith
  let s := δ*θ/1024
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt ((2+4*s)/(4*s))
  have hL' : 2+4*s < L*(4*s) := (div_lt_iff₀ (by positivity)).mp hL
  obtain ⟨M,hM⟩ := exists_nat_gt (2+(2:ℝ)^(32*2^L+2))
  have hM' : 2 < (M:ℝ) := by linarith [show 0 < (2:ℝ)^(32*2^L+2) by positivity]
  have hM0 : 0 < (M:ℝ) := by linarith
  let p := δ / M
  have hp : 0 < p := by unfold p; positivity
  have hpe : p*M = δ := div_mul_cancel₀ _ hM0.ne'
  have hp' : p ≤ 1/2 := (div_le_iff₀ hM0).mpr (by linarith)
  have htiny : 2^(32*2^L+2)*p ≤ 1 := by
    linarith only [hδ',hpe,mul_lt_mul_of_pos_right hM hp,hp]
  let P := p*θ/1024
  have hP : 0 < P := by unfold P; positivity
  have hP' : P < p := by unfold P; nlinarith
  have hPe : M*P=s := by unfold P s; rw [←hpe]; ring
  have hv : 680*P ≤ θ*p := by unfold P; nlinarith
  obtain ⟨e,he,hcost⟩ := costly hδ hA hδA.ge ht ht' hsmall hp hp' hP hP' hv L htiny
  refine ⟨M,L,p,P,e,by exact_mod_cast hM0,hp,hp',hpe,hP,hP'.le.trans hp',he,?_,hcost⟩
  rw [←hPe] at hL'
  linarith only [hL']

lemma group_sizes {δ : ℝ} (hδ : 0 < δ) (M B : ℕ) (hM : 0 < M) :
    ∃ q N : ℕ, 0 < q ∧ ∀ n : ℕ, N < n → ∃ m : ℕ, M*n ≤ q*m ∧ (B:ℝ)*m ≤ δ*n := by
  obtain ⟨D,hD⟩ := exists_nat_gt ((B:ℝ)/δ)
  have hd : (0:ℝ)<D := lt_of_le_of_lt (by positivity) hD
  have hd' : 0 < D := by exact_mod_cast hd
  have hbd := (div_lt_iff₀ hδ).mp hD
  refine ⟨M*(2*D),D,by positivity,?_⟩
  intro n hn
  have h₁ : 1 ≤ n / D := Nat.div_pos hn.le hd'
  have h₂ : n ≤ 2*D*(n/D) := by
    have hh := Nat.mod_add_div n D
    have hr := Nat.mod_lt n hd'
    have hm := Nat.mul_le_mul_left D h₁
    nlinarith
  refine ⟨n/D,by rw [mul_assoc M]; exact Nat.mul_le_mul_left M h₂,?_⟩
  have h₃ : (D:ℝ)*↑(n/D) ≤ (n:ℝ) := by exact_mod_cast Nat.mul_div_le n D
  linarith only [mul_le_mul_of_nonneg_right hbd.le (Nat.cast_nonneg (α := ℝ) (n/D)),
    mul_le_mul_of_nonneg_left h₃ hδ.le]
end
end BlockDiam

open BlockDiam in
theorem OMA.solution : type_of% @OMA.S_mo_432133_c2.main := by
  intro ε hε
  let δ := min 1 (ε/8)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hεδ : 8*δ ≤ ε := by linarith [show δ ≤ ε/8 from min_le_right _ _]
  obtain ⟨M,L,p,P,e,hM,hp,hp',hpe,hP,hP',he,hlarge,hcost⟩ := choose_scales hδ hδ'
  obtain ⟨J,hJ⟩ := exists_nat_gt (10/e)
  have hJ0 : (0:ℝ) < J := lt_trans (by positivity) hJ
  have hJ' : 0 < J := by exact_mod_cast hJ0
  have heJ : 10 ≤ e*J := by linarith [(div_lt_iff₀ he).mp hJ]
  obtain ⟨q,N,hq,hsize⟩ := group_sizes hδ M (4*J) hM
  refine ⟨2^q,N,?_⟩
  intro n hn A ha v
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  by_contra hno
  have hd : ∀ r : ℕ, Reach A v r → ε*n ≤ r := by
    intro r hr
    obtain ⟨l,hl,hlA,hv⟩ := hr
    exact le_of_not_gt fun h => hno ⟨r,l,h,hl,hlA,hv⟩
  obtain ⟨d,hd0,hfar,hstep⟩ := distance_witness ha (by positivity) hd
  have hne : A.Nonempty := by
    obtain ⟨a,haA,_⟩ := ha ⊤ (by simp) 0
    exact ⟨a,haA⟩
  obtain ⟨l,hlen,hsub,heff⟩ := efficient hne (M*n) L hP hP'
  obtain ⟨m,hm,hbudget⟩ := hsize n hn
  have hw : p*l.length ≤ δ*n := by
    rw [hlen,Nat.cast_mul,←mul_assoc,hpe]
  obtain ⟨a,haA,hrob⟩ := robust_exists ha hp.le (by linarith) hδ hn0 l hsub hw
    hstep hd0 ((mul_le_mul_of_nonneg_right hεδ hn'.le).trans hfar)
    hq le_rfl (hlen.le.trans hm) hbudget
  obtain ⟨f,hanti,hmean,hreg⟩ := hrob.test hp (by linarith) hJ' heJ
  have hlow := hcost n l a f hanti hmean hreg
  have hu := heff a haA
  rw [Nat.cast_mul] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (M:ℝ)*n),
    mul_lt_mul_of_pos_right hlarge hn']

