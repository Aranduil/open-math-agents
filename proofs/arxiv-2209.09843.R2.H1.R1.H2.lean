import OMAReductions.R_arxiv_2209_09843_R2_H1_R1
import Mathlib

-- Credit: @yi908478-oss

/-
The case of one exceptional coefficient t with all right weights >= 1-t.
We use Fibre.endpoints from the reduction by @PythonProgrammer77.
The rows at i+b and i+x, with weights 1-t and t, give 2t^2 in the Z-span of 1,t.
The Z-span of the right weights is preserved by t, so t is a quadratic integer
and every weight has integer coordinates in the basis 1,t.
A row of maximal absolute slope bounds the conjugate and forces the norm of 1-t
to be 1. The same row then gives incompatible integer bounds on its size.
-/

section
open Finset Polynomial OMA.R_arxiv_2209_09843_R2_H1_R1

theorem OMA.solution : OMA.R_arxiv_2209_09843_R2_H1_R1.H2 :=
by
  intro A B i t w F hi hB ht ht1 hp hu hc he ho hmin hbig _ _
  obtain ⟨a,ha,c,hcA,u,huB,b,hb,x,hx,_,hax,_,hu1,hwb,hxt,hfirst,hleast⟩ :=
    Fibre.endpoints hp hu ht ht1 hc he ho hi hB
  have hai : a < i := by
    obtain ⟨z,hz,least⟩ := B.exists_min_image id hB
    obtain ⟨v,hv⟩ := Fibre.active hu ht ht1 he hz
    obtain ⟨hvB,d,hd,hdv⟩ := (hc _ _).mp hv
    have : z ≤ v := least v hvB
    have := ne_of_mem_of_not_mem hd hi
    have := hfirst d hd
    omega
  let M := Submodule.span ℤ ({t,1} : Set ℝ)
  have tM : t ∈ M := Submodule.subset_span (Or.inl rfl)
  have one : (1:ℝ) ∈ M := Submodule.subset_span (Or.inr rfl)
  -- rows are processed in increasing order
  have gen (n : ℕ) (hit : ∀ j ∈ B, i+j < n → (∀ z ∈ B, a+z < i+j → w z ∈ M) → 1-t*w j ∈ M) :
      ∀ v ∈ B, a+v < n → w v ∈ M := fun v => Nat.strongRecOn v fun v ih hv hlow => by
    have hmem : v ∈ F (a+v) := (hc _ _).mpr ⟨hv,a,ha,rfl⟩
    have row : ∑ z ∈ F (a+v), w z ∈ M := by
      by_cases h : ∃ j ∈ B, i+j = a+v
      · obtain ⟨j,hj,hjv⟩ := h
        rw [← hjv,he j hj]
        exact hit j hj (by omega) fun z hz _ => ih z (by omega) hz (by omega)
      · rwa [ho _ ⟨v,hmem⟩ fun j hj e => h ⟨j,hj,e⟩]
    rw [← add_sum_erase _ w hmem] at row
    refine (M.add_mem_iff_left (M.sum_mem fun z hz => ?_)).mp row
    obtain ⟨hne,hm⟩ := mem_erase.mp hz
    obtain ⟨hzB,d,hd,_⟩ := (hc _ _).mp hm
    have := hfirst d hd
    exact ih z (by omega) hzB (by omega)
  have early := gen (i+b) fun j hj h _ => by
    rw [show w j = 1 from (hu j hj).antisymm
      (le_of_not_gt fun h1 => by have := hleast j hj h1; omega),mul_one]
    exact M.sub_mem one tM
  have rowx : ∀ y ∈ F (i+x), w y = 1-t^2 := fun y hy => by
    have small : ¬2 ≤ (F (i+x)).card := fun h => by
      have := Fibre.gap hp hc hmin h
      rw [he x hx,hxt] at this
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne)]
    obtain ⟨z,hz,hwz⟩ := Fibre.solo hu ht ht1 he hx small
    rw [card_le_one.mp (by omega) y hy z hz,hwz,hxt,sq]
  have quad : t^2+t^2 ∈ M := by
    have total := he b hb
    rw [hwb] at total
    have rest : ∑ v ∈ (F (i+b)).erase (i+b-a), w v ∈ M := M.sum_mem fun v hv => by
      obtain ⟨hne,hm⟩ := mem_erase.mp hv
      obtain ⟨hvB,d,hd,_⟩ := (hc _ _).mp hm
      have := hfirst d hd
      exact early v hvB (by omega)
    by_cases hy : i+b-a ∈ F (i+b)
    · rw [← add_sum_erase _ w hy,
        rowx _ ((hc _ _).mpr ⟨((hc _ _).mp hy).1,c,hcA,by omega⟩)] at total
      convert M.add_mem rest tM using 1
      linear_combination -total
    · rw [erase_eq_of_notMem hy,total] at rest
      have h := M.sub_mem rest (M.sub_mem one tM)
      convert M.add_mem h h using 1
      ring
  have int : IsIntegral ℤ t := by
    let N := Submodule.span ℤ (w '' (B : Set ℕ))
    have mem (v) (hv : v ∈ B) : w v ∈ N := Submodule.subset_span ⟨v,hv,rfl⟩
    have e : (1:ℝ) ∈ N := hu1 ▸ mem u huB
    have closed : N ≤ N.comap (LinearMap.mulLeft ℤ t) := Submodule.span_le.mpr (by
      rintro _ ⟨v,hv,rfl⟩
      have h : ∑ j ∈ F (i+v), w j ∈ N := N.sum_mem fun j hj => mem j ((hc _ _).mp hj).1
      rw [he v hv] at h
      simpa using N.sub_mem e h)
    exact isIntegral_of_smul_mem_submodule N (N.ne_bot_iff.mpr ⟨1,e,one_ne_zero⟩)
      (Submodule.fg_span (B.finite_toSet.image w)) t closed
  have irr : Irrational t := fun ⟨r,hr⟩ => by
    obtain ⟨z,rfl⟩ := int.exists_int_iff_exists_rat.mp ⟨r,hr.symm⟩
    norm_cast at ht ht1
    omega
  obtain ⟨S,P,hq⟩ : ∃ S P : ℤ, t^2 = S*t+P := by
    obtain ⟨p,q,h⟩ := Submodule.mem_span_pair.mp quad
    have deg : (2*X^2-C p*X-C q : ℤ[X]).natDegree = 2 := by compute_degree!
    have le := natDegree_le_natDegree <| minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (s := t)
      (ne_zero_of_natDegree_gt (n := 1) (deg ▸ one_lt_two)) (by
        simp [map_ofNat] at h ⊢
        linear_combination -h)
    have lo : 2 ≤ (minpoly ℤ t).natDegree :=
      (minpoly.two_le_natDegree_iff int).mpr fun ⟨z,hz⟩ => irr.ne_int z hz.symm
    have two : (minpoly ℤ t).natDegree = 2 := by omega
    have hm := minpoly.monic int
    have h0 := minpoly.aeval ℤ t
    rw [Monic,leadingCoeff,two] at hm
    rw [aeval_eq_sum_range,two] at h0
    simp [sum_range_succ,hm] at h0
    exact ⟨-(minpoly ℤ t).coeff 1,-(minpoly ℤ t).coeff 0,by push_cast; linarith⟩
  have tmul : ∀ r ∈ M, t*r ∈ M := fun r hr => by
    obtain ⟨m,n,rfl⟩ := Submodule.mem_span_pair.mp hr
    exact Submodule.mem_span_pair.mpr ⟨m*S+n,m*P,by simp; linear_combination -(m:ℝ)*hq⟩
  have all (v) (hv : v ∈ B) : w v ∈ M :=
    gen (a+v+1) (fun j hj _ ih => M.sub_mem one (tmul _ (ih j hj (by omega)))) v hv (by omega)
  choose! m n rep using fun v hv => Submodule.mem_span_pair.mp (all v hv)
  simp only [zsmul_eq_mul,mul_one] at rep
  have uni (p q : ℤ) (e : (p:ℝ)*t+q = 0) : p = 0 := by
    by_contra h
    exact ((irr.intCast_mul h).add_intCast q).ne_zero e
  obtain ⟨y,hy⟩ := Fibre.active hu ht ht1 he hx
  have hyB := ((hc _ _).mp hy).1
  obtain ⟨j,hj,best⟩ := B.exists_max_image (fun v => |(m v : ℝ)|) ⟨y,hyB⟩
  have big : 2 ≤ |(m j : ℝ)| := by
    refine le_trans ?_ (best y hyB)
    have := uni (m y+S) (n y-1+P) (by push_cast; linear_combination rep y hyB+rowx y hy-hq)
    rw [show m y = -S by omega,Int.cast_neg,abs_neg]
    have : 2 ≤ |S| := by
      by_contra! h
      obtain ⟨h1,h2⟩ := abs_lt.mp h
      have l : (-1:ℝ) ≤ S := by exact_mod_cast (show -1 ≤ S by omega)
      have r : (S:ℝ) ≤ 1 := by exact_mod_cast (show S ≤ 1 by omega)
      have : 0 < S+P := by exact_mod_cast (show (0:ℝ) < S+P by nlinarith)
      have : S+P < 1 := by exact_mod_cast (show (S+P:ℝ) < 1 by nlinarith)
      omega
    exact_mod_cast this
  have strict : 1-t < w j := (hmin j hj).lt_of_ne fun e => by
    have := uni (m j+1) (n j-1) (by push_cast; linear_combination rep j hj-e)
    rw [show m j = -1 by omega] at big
    norm_num at big
  have sub (v) (hv : v ∈ F (i+j)) : v ∈ B := ((hc _ _).mp hv).1
  have row := he j hj
  rw [sum_congr rfl fun v hv => (rep v (sub v hv)).symm,sum_add_distrib,← sum_mul,
    ← rep j hj] at row
  have sl := uni (∑ v ∈ F (i+j), m v+S*m j+n j) (∑ v ∈ F (i+j), n v-1+P*m j)
    (by push_cast; linear_combination row-(m j:ℝ)*hq)
  have sl' : ∑ v ∈ F (i+j), (m v:ℝ)+S*m j+n j = 0 := by exact_mod_cast sl
  have h1 := (abs_sum_le_sum_abs (fun v => (m v:ℝ)) (F (i+j))).trans
    (sum_le_card_nsmul _ _ _ fun v hv => best v (sub v hv))
  rw [nsmul_eq_mul] at h1
  have key : |((S:ℝ)-t)*m j| ≤ (F (i+j)).card*|(m j:ℝ)|+1 := by
    rw [show ((S:ℝ)-t)*m j = -∑ v ∈ F (i+j), (m v:ℝ) - w j by linear_combination sl'-rep j hj]
    refine (abs_sub _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
    rw [abs_of_pos (hp j hj)]
    exact hu j hj
  have est : |(S:ℝ)-t| ≤ (F (i+j)).card+1/2 := by
    rw [abs_mul] at key
    exact le_of_mul_le_mul_right (by linarith) (two_pos.trans_le big)
  have cap : ((F (i+j)).card:ℝ)*(1-t) < 1-t*(1-t) := by
    have := card_nsmul_le_sum (F (i+j)) w (1-t) fun v hv => hmin v (sub v hv)
    rw [nsmul_eq_mul,he j hj] at this
    linarith [mul_lt_mul_of_pos_left strict ht]
  have hm := sub_pos.mpr ht1
  obtain ⟨d,hd⟩ : ∃ d : ℤ, (d:ℝ) = (1-t)*(1-S+t) :=
    ⟨1-S-P,by push_cast; linear_combination hq⟩
  have small : |((S:ℝ)-t)*(1-t)| < 1 := by
    rw [abs_mul,abs_of_pos hm]
    nlinarith only [mul_le_mul_of_nonneg_right est hm.le,cap,mul_pos (show 0 < t-1/2 by linarith) hm]
  obtain ⟨l,r⟩ := abs_lt.mp small
  have d1 : -1 < d := by exact_mod_cast (show (-1:ℝ) < d by nlinarith)
  have d2 : d < 2 := by exact_mod_cast (show (d:ℝ) < 2 by nlinarith)
  have d0 : d ≠ 0 := fun e => by
    rw [e,Int.cast_zero,zero_eq_mul] at hd
    exact irr.ne_int (S-1) (by push_cast; linarith [hd.resolve_left hm.ne'])
  rw [show d = 1 by omega,Int.cast_one] at hd
  have : ((F (i+j)).card:ℤ) < 1-S := by
    exact_mod_cast (show ((F (i+j)).card:ℝ) < 1-S from
      lt_of_mul_lt_mul_right (by nlinarith only [cap,hd]) hm.le)
  have : ((F (i+j)).card:ℝ) ≤ -S := by
    exact_mod_cast (show ((F (i+j)).card:ℤ) ≤ -S by omega)
  linarith [neg_le_abs ((S:ℝ)-t)]

end
