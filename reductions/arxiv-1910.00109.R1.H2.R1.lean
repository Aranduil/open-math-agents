import OMAReductions.R_arxiv_1910_00109_R1

namespace OMA.R_arxiv_1910_00109_R1_H2_R1
open OMA.S_arxiv_1910_00109
open OMA.R_arxiv_1910_00109_R1

/-- Four prescribed translates of the same crossing pattern occur together.
The offsets of the four occurrences are unconstrained relative to one another. -/
def H1 : Prop :=
  ∀ (U : Set LinearForm) (l r : ℕ → LinearForm), isUlam U → standardForm U l r →
    (∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) →
    let P := fun i a : ℤ => 1 ≤ i ∧ (3*i+1,a) ∈ U ∧ (3*i+1,a+1) ∈ U ∧
      (3*i-1,a-2) ∈ U ∧ ∀ b ≤ a-2, (3*i+2,b) ∈ U
    ∀ d e f K : ℤ, ∃ x a b c g : ℤ, K < x ∧ P x a ∧ P (x+d) b ∧ P (x+e) c ∧ P (x+f) g

/-- A sum coverage question for any slope with uniformly bounded one-sided error.
Only one summand needs a tail. -/
def H2 : Prop :=
  ∀ (U : Set LinearForm) (l r : ℕ → LinearForm), isUlam U → standardForm U l r →
    (∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) →
    ∀ t : ℝ, (∃ C : ℝ, ∀ p ∈ U, 0 < p.1 →
      (if p.1%3=1 then (p.1:ℝ)*t-p.2 else (p.2:ℝ)-p.1*t) ≤ C) →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℤ, ∀ n : ℤ, K ≤ n → n%3 ≠ 0 →
      let s : ℤ := if n%3=1 then 1 else -1
      let P := fun i : ℤ => 0 < i ∧ i < n-i ∧ ∃ a b : ℤ,
        (∀ u : ℤ, s*u ≤ 0 → (i,a+u) ∈ U) ∧ (n-i,b) ∈ U ∧
        (s:ℝ)*(n*t-((a+b:ℤ):ℝ)) < 1+ε
      ∃ i j, i ≠ j ∧ P i ∧ P j

variable {U : Set LinearForm} {l r : ℕ → LinearForm}
variable (h : isUlam U) (s : standardForm U l r)
variable (z : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0)

include h in
lemma block {i j a b : ℤ} (pi : 0 < i) (lt : i < j)
    (x : (i,a) ∈ U) (y : (j,b) ∈ U)
    (w : (i+j,a+b) ∈ U) (v : (i+j,a+b-1) ∈ U) : False := by
  have hh : 1 < i+j := by omega
  obtain ⟨p,_,uniq⟩ := ((h.2.2 _ (.inl hh)).mp w).1.2
  have e := uniq ((i,a),(j,b)) ⟨x,y,.inl lt,rfl⟩
  have f := uniq ((0,1),(i+j,a+b-1)) ⟨unit_mem h,v,.inl (show 0 < i+j by omega),
    Prod.ext (zero_add _) (by dsimp; omega)⟩
  have := congrArg (fun q : LinearForm × LinearForm => q.1.1) (e.trans f.symm)
  simp at this
  omega

variable (P : ℤ → ℤ → Prop)
variable (pat : ∀ i a, P i a → 1 ≤ i ∧ (3*i+1,a) ∈ U ∧ (3*i+1,a+1) ∈ U ∧
    (3*i-1,a-2) ∈ U ∧ ∀ b ≤ a-2, (3*i+2,b) ∈ U)
variable (rich : ∀ d e f K : ℤ, ∃ x a b c g : ℤ, K < x ∧ P x a ∧ P (x+d) b ∧
    P (x+e) c ∧ P (x+f) g)

include h pat in
lemma triangle {i j a b c : ℤ} (lt : i < j)
    (hi : P i a) (hj : P j b) (hk : P (i+j) c) :
    a+b-4 ≤ c ∧ c ≤ a+b+1 := by
  obtain ⟨ip,u,_,v,_⟩ := pat _ _ hi
  obtain ⟨_,w,_,_,down⟩ := pat _ _ hj
  obtain ⟨_,p,q,_,low⟩ := pat _ _ hk
  constructor
  · by_contra! bad
    let t := c+1-(a-2)
    have e : 3*i-1+(3*j+2) = 3*(i+j)+1 := by omega
    apply block h (by omega) (by omega) v (down t (by unfold t; omega))
    · rwa [e,show a-2+t=c+1 by unfold t; omega]
    · rwa [e,show a-2+t-1=c by unfold t; omega]
  · by_contra! bad
    apply block h (by omega) (by omega) u w <;>
      rw [show 3*i+1+(3*j+1)=3*(i+j)+2 by omega] <;> apply low <;> omega

variable (D : ℤ → ℤ → Prop)
variable (rep : ∀ n d, D n d ↔ ∃ x a b : ℤ, P x a ∧ P (x+n) b ∧ d=b-a)

include h pat rich rep in
lemma variation {n d e : ℤ} (hn : 0 ≤ n) (u : D n d) (v : D n e) :
    d ≤ e+10 := by
  obtain ⟨i,a,b,ia,ib,rfl⟩ := (rep _ _).mp u
  obtain ⟨j,c,f,jc,jf,rfl⟩ := (rep _ _).mp v
  obtain ⟨x,p,q,r,t,big,xp,xq,ir,jt⟩ := rich n (-i) (-j) (max (2*i+n) (2*j+n))
  have t1 := triangle h P pat (by omega : i < x + -i) ia ir
    (c:=p) (by rwa [show i+(x+ -i) = x by omega])
  have t2 := triangle h P pat (by omega : i+n < x + -i) ib ir
    (c:=q) (by rwa [show i+n+(x+ -i) = x+n by omega])
  have t3 := triangle h P pat (by omega : j < x + -j) jc jt
    (c:=p) (by rwa [show j+(x+ -j) = x by omega])
  have t4 := triangle h P pat (by omega : j+n < x + -j) jf jt
    (c:=q) (by rwa [show j+n+(x+ -j) = x+n by omega])
  omega

include h pat rich rep in
lemma scale {n d : ℤ} (hn : 0 < n) (u : D n d) (r : ℤ) (hr : 1 ≤ r) :
    ∀ e, D (r*n) e → r*d-20*r ≤ e ∧ e ≤ r*d+20*r := by
  have var := @variation U h P pat rich D rep
  induction r,hr using Int.leInduction with
  | base =>
    intro e v
    rw [one_mul] at v
    have := var hn.le u v
    have := var hn.le v u
    omega
  | succ r hr ih =>
    intro e v
    obtain ⟨x,a,b,c,_,_,pa,pb,pc,_⟩ := rich (r*n) ((r+1)*n) 0 0
    have allD : D ((r+1)*n) (c-a) := (rep _ _).mpr ⟨_,_,_,pa,pc,rfl⟩
    have lastD : D n (c-b) := (rep _ _).mpr ⟨_,_,c,pb,by rwa [show x+r*n+n=x+(r+1)*n by ring],rfl⟩
    have hp : 0 ≤ (r+1)*n := by positivity
    have lo := var hp v allD
    have hi := var hp allD v
    have lo' := var hn.le u lastD
    have hi' := var hn.le lastD u
    have aux := ih (b-a) ((rep _ _).mpr ⟨_,_,_,pa,pb,rfl⟩)
    rw [add_mul,one_mul]
    omega

include h pat rich rep in
lemma chord {n m d e : ℤ} (hn : 0 < n) (hm : 0 < m) (u : D n d) (v : D m e) :
    m*d - n*e ≤ 20*(m+n) := by
  obtain ⟨x,a,b,_,_,_,pa,pb,_⟩ := rich (m*n) 0 0 0
  have w : D (m*n) (b-a) := (rep _ _).mpr ⟨_,_,_,pa,pb,rfl⟩
  have low := (scale h P pat rich D rep hn u m hm _ w).1
  rw [mul_comm m n] at w
  have high := (scale h P pat rich D rep hm v n hn _ w).2
  omega

include h pat rich rep in
lemma slope :
    ∃ T : ℝ, ∀ n d : ℤ, 0 < n → D n d →
      n*T-20 ≤ d ∧ (d:ℝ) ≤ n*T+20 := by
  let S : Set ℝ := {x | ∃ n d : ℤ, 0 < n ∧ D n d ∧ x = ((d:ℝ)-20)/n}
  have bound (m e : ℤ) (hm : 0 < m) (v : D m e) : ((e:ℝ)+20)/m ∈ upperBounds S := by
    rintro _ ⟨n,d,hn,u,rfl⟩
    apply (div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)
      (by exact_mod_cast hm : (0:ℝ) < m)).mpr
    have q := chord h P pat rich D rep hn hm u v
    have w : (m:ℝ)*d - n*e ≤ 20*(m+n:ℝ) := by exact_mod_cast q
    linarith only [w]
  obtain ⟨i,a,b,_,_,_,pa,pb,_⟩ := rich 1 0 0 0
  have one : D 1 (b-a) := (rep _ _).mpr ⟨_,_,_,pa,pb,rfl⟩
  have ne : S.Nonempty := ⟨_,1,_,one_pos,one,rfl⟩
  have bd : BddAbove S := ⟨_,bound _ _ one_pos one⟩
  refine ⟨sSup S,fun n d hn u => ?_⟩
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have lo := (le_div_iff₀ np).mp (csSup_le ne (bound _ _ hn u))
  have hi := (div_le_iff₀ np).mp (le_csSup bd
    (show ((d:ℝ)-20)/n ∈ S from ⟨n,d,hn,u,rfl⟩))
  constructor <;> linarith only [lo,hi]

include h pat rich rep in
lemma boundA {n a : ℤ} (hn : 0 < n) (u : (3*n+1,a) ∈ U) :
    ∃ d, D n d ∧ d ≤ a+1 := by
  obtain ⟨x,b,c,_,_,gt,p,q,_⟩ := rich n 0 0 n
  refine ⟨c-b,(rep _ _).mpr ⟨_,_,_,p,q,rfl⟩,?_⟩
  by_contra! bad
  have low := (pat _ _ q).2.2.2.2
  apply block h (by omega) (by omega) u (pat _ _ p).2.1 <;>
    rw [show 3*n+1+(3*x+1)=3*(x+n)+2 by omega] <;> apply low <;> omega

include h pat rich rep in
lemma boundB {n a : ℤ} (hn : 0 ≤ n) (u : (3*n+2,a) ∈ U) :
    ∃ d, D (n+1) d ∧ a ≤ d+2 := by
  obtain ⟨x,b,c,_,_,gt,p,q,_⟩ := rich (n+1) 0 0 n
  refine ⟨c-b,(rep _ _).mpr ⟨_,_,_,p,q,rfl⟩,?_⟩
  by_contra! bad
  have low := (pat _ _ p).2.2.2.2 (c+1-a) (by omega)
  apply block h (by omega) (by omega) u low <;>
    rw [show 3*n+2+(3*x+2)=3*(x+(n+1))+1 by omega, show a+(c+1-a)=c+1 by omega]
  · exact (pat _ _ q).2.2.1
  rw [add_sub_cancel_right]
  exact (pat _ _ q).2.1

include h z pat rich rep in
lemma coarse :
    ∃ t C : ℝ, ∀ p ∈ U, 0 < p.1 →
      (if p.1%3=1 then (p.1:ℝ)*t-p.2 else (p.2:ℝ)-p.1*t) ≤ C := by
  obtain ⟨T,fit⟩ := slope h P pat rich D rep
  refine ⟨T/3,22+|T|,?_⟩
  rintro ⟨m,a⟩ u hp
  change 0 < m at hp
  have nz : m%3 ≠ 0 := z _ u hp
  let n := m/3
  have np : 0 ≤ n := by unfold n; omega
  have ht := le_abs_self T
  have ha := abs_nonneg T
  dsimp only
  split_ifs with e
  · have em : m=3*n+1 := by unfold n; omega
    by_cases lo : n=0
    · have mm : m=1 := by omega
      rw [mm] at u ⊢
      have w : 0 ≤ a := by
        by_contra! neg
        have eq := (h.1 (1,a) (by simp [precedes]; omega)).mp u
        simp at eq
        omega
      have ww : (0:ℝ) ≤ a := by exact_mod_cast w
      rw [Int.cast_one]
      linarith only [ww,ht,ha]
    obtain ⟨d,v,le⟩ := boundA h P pat rich D rep (show 0 < n by omega)
      (a:=a) (by rwa [← em])
    have w : (d:ℝ) ≤ a+1 := by exact_mod_cast le
    have f : (m:ℝ) = 3*n+1 := by exact_mod_cast em
    rw [f]
    linarith only [(fit _ _ (by omega) v).1,w,ht,ha]
  · have em : m=3*n+2 := by unfold n; omega
    obtain ⟨d,v,le⟩ := boundB h P pat rich D rep np (a:=a) (by rwa [← em])
    have w : (a:ℝ) ≤ d+2 := by exact_mod_cast le
    have f : (m:ℝ) = 3*n+2 := by exact_mod_cast em
    have top := (fit _ _ (by omega) v).2
    rw [Int.cast_add, Int.cast_one] at top
    rw [f]
    linarith only [top,w,ht,ha]

include h s z in
lemma rough_fit (occ : H1) :
    ∃ t C : ℝ, ∀ p ∈ U, 0 < p.1 →
      (if p.1%3=1 then (p.1:ℝ)*t-p.2 else (p.2:ℝ)-p.1*t) ≤ C := by
  let G := fun i a : ℤ => 1 ≤ i ∧ (3*i+1,a) ∈ U ∧ (3*i+1,a+1) ∈ U ∧
    (3*i-1,a-2) ∈ U ∧ ∀ b ≤ a-2, (3*i+2,b) ∈ U
  let E := fun n d : ℤ => ∃ x a b : ℤ, G x a ∧ G (x+n) b ∧ d=b-a
  exact coarse h z G (fun _ _ u => u) (occ U l r h s z) E (fun _ _ => Iff.rfl)

lemma reach {n b i σ : ℤ} {t ε : ℝ} (bad : ε < (σ:ℝ)*(n*t-b))
    (pair : ∃ a c : ℤ, (∀ u : ℤ, σ*u ≤ 0 → (i,a+u) ∈ U) ∧ (n-i,c) ∈ U ∧
        (σ:ℝ)*(n*t-((a+c:ℤ):ℝ)) < 1+ε) :
    ∃ x y : ℤ, (i,x) ∈ U ∧ (n-i,y) ∈ U ∧ x+y=b := by
  obtain ⟨a,c,down,mem,good⟩ := pair
  have le : σ*(b-(a+c)) < 1 := by
    have r : (σ:ℝ)*(b-((a+c:ℤ):ℝ)) < 1 := by linarith only [bad,good]
    exact_mod_cast r
  exact ⟨_,_,down _ (show σ*(b-(a+c)) ≤ 0 by omega),mem,by omega⟩

include h s z in
lemma sharp (coverage : H2) {t C : ℝ} (fit : ∀ p ∈ U, 0 < p.1 →
      (if p.1%3=1 then (p.1:ℝ)*t-p.2 else (p.2:ℝ)-p.1*t) ≤ C)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℤ, 1 ≤ K ∧ ∀ p ∈ U, K ≤ p.1 →
      (if p.1%3=1 then (p.1:ℝ)*t-p.2 else (p.2:ℝ)-p.1*t) ≤ ε := by
  obtain ⟨K,sums⟩ := coverage U l r h s z t ⟨C,fit⟩ ε he
  refine ⟨max K 2,by omega,?_⟩
  rintro ⟨n,b⟩ u gn
  change max K 2 ≤ n at gn
  by_contra! bad
  let σ : ℤ := if n%3=1 then 1 else -1
  have err : ε < (σ:ℝ)*(n*t-b) := by
    unfold σ
    dsimp only at bad
    split_ifs at bad ⊢ <;> push_cast <;> linarith
  obtain ⟨i,j,ne,⟨ip,li,si⟩,⟨jp,lj,sj⟩⟩ := sums n (by omega) (z _ u (by dsimp; omega))
  obtain ⟨x,y,ux,uy,ex⟩ := reach err si
  obtain ⟨v,w,uv,uw,ev⟩ := reach err sj
  have hn : 1 < n := by omega
  obtain ⟨p,_,uniq⟩ := ((h.2.2 _ (.inl hn)).mp u).1.2
  have a := uniq ((i,x),(n-i,y)) ⟨ux,uy,.inl li,Prod.ext (by dsimp; omega) ex⟩
  have c := uniq ((j,v),(n-j,w)) ⟨uv,uw,.inl lj,Prod.ext (by dsimp; omega) ev⟩
  exact ne (congrArg (fun q : LinearForm × LinearForm => q.1.1) (a.trans c.symm))

theorem main : H1 → H2 → OMA.R_arxiv_1910_00109_R1.H2 := by
  intro occ coverage U l r h s z k hk
  obtain ⟨t,C,fit⟩ := rough_fit h s z occ
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨K,hK,bd⟩ := sharp h s z coverage fit (1/k) (by positivity)
  refine ⟨K,?_⟩
  intro p hp q hq gp gq ep eq _ _
  have lo := bd p hp gp
  have hi := bd q hq gq
  rw [if_pos ep] at lo
  rw [if_neg (show q.1%3 ≠ 1 by omega)] at hi
  have pp : (0:ℝ) ≤ p.1 := by exact_mod_cast (show 0 ≤ p.1 by omega)
  have qp : (0:ℝ) ≤ q.1 := by exact_mod_cast (show 0 ≤ q.1 by omega)
  have l1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ kp).mp lo) qp
  have l2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ kp).mp hi) pp
  have ans : (k:ℝ)*(p.1*(q.2:ℝ)-q.1*(p.2:ℝ)) ≤ p.1+(q.1:ℝ) := by
    linarith only [l1,l2]
  exact_mod_cast ans

end OMA.R_arxiv_1910_00109_R1_H2_R1
