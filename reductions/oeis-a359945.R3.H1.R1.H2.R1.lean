import OMAReductions.R_oeis_a359945_R3_H1_R1
namespace OMA.R_oeis_a359945_R3_H1_R1_H2_R1
open Filter Real
open scoped Classical
def H1 : Prop :=
 (¬∀A D:ℕ,0<D→∃C:ℕ,∀ᶠ w:ℕ in atTop,
 let L:=Fin (2^w);
 ∃(r:ℕ)(u v:Fin r→ℕ)(e:Fin r→ℤ)(f:∀i,Fin 4→L→Fin (2^u i)→Fin (2^v i)→ℤ),r≤2^(w/D)∧
 (∀i,u i+v i≤w∧|e i|≤(C*w:ℕ)∧∀j x a b,|f i j x a b|≤2^(C*w))∧
 ∀x y z t:L,∃p:ℤ,|(if x=z∧y=t then (1:ℝ) else 0)-(∑i,(2:ℝ)^e i*↑(∑a,∑b,∑c,∑d,f i 0 x a d*f i 1 y a c*f i 2 z b c*f i 3 t b d))-2^(A*w)*p|≤(2^(A*w))⁻¹) → ∀(K:Subfield ℂ)[NumberField K],Complex.I∈K→
  let P:=EuclideanSpace ℝ (Fin 2)
  let R:=fun (A X:Type)=>A→X→X→Prop
  let L:=fun {A X}(r:R A X)=>(∀a,Equivalence (r a))∧(∀x y,(∀a,r a x y)→x=y)∧∀ _:X,∀f:A→X,∃x,∀a,r a x (f a)
  let D:=fun {A X}(r:R A X)=>Finite X∧Nonempty X∧L r
  ∃v:∀{X},R P X→(X→ℂ)→ℝ,
  (∀{X}(r:R P X),D r→v r 0=0∧∀t,0≤v r t)∧
  (∀{X Y}(r:R P X)(s:R P Y),D r→D s→∀(t:X→ℂ)(a:Finset P)(c:ℂ)(f:P→X→Y→ℂ),
  (∀i x y z w,r i x y→s i z w→f i x z=f i y w)→v s (fun y=>∑ᶠ x,t x*(c*∏i∈a,f i x y))≤v r t)∧
  (∀{I}[Fintype I]{X:I→Type}(r:∀i,R P (X i)),(∀i,D (r i))→∀t:(∀i,X i→ℂ),v (X:=∀i,X i) (fun p x y=>∀i,r i p (x i) (y i)) (fun x=>∏i,t i (x i))=∏i,v (r i) (t i))∧
  (∀s:Finset P,∃c:ℝ,0≤c∧∀{X}(r:R P X),D r→(∀a x y,¬r a x y→a∈s)→∀{I:Type}[Fintype I][Nonempty I](t:I→X→ℂ),∃i,v r (∑i,t i)≤v r (t i)*2^(c*logb 2 (Nat.card I)))∧
  (∀a b:P,let S:Finset P:={a,b};logb 2 (v (X:=S→Bool) (fun p x y=>∀i,p=i.val→x i=y i) (fun x=>if ∀i j,x i=x j then 1 else 0))=dist a b)∧
  (∀{A X}(r:R A X),D r→∀t:X→ℂ,let f:=fun p:A→P=>logb 2 (v (fun i x y=>∀j,p j=i→ r j x y) t);
  ∀p q(a b:ℝ),0≤a→0≤b→f (a•p+b•q)≤a*f p+b*f q)∧
  ∀{X}[Fintype X](r:R P X),D r→∀t:X→K,t≠0→(∀x,IsIntegral ℤ (t x))→∀(a:(K→+*ℂ)→ℝ)(b d:ℝ),0<d→(∑i,(a i+b))<0→
   ¬∀ᶠ n:ℕ in atTop,
  let F:=Fin n→X;let C:=fun E:F→K=>v (X:=F) (fun i x y=>∀j,r i (x j) (y j)) (fun x=>↑((∏j,t (x j))-E x))≤exp (n*(log (v r (K.subtype∘t))-d));
  (∀i:K→+*ℂ,∃E,C E∧‖WithLp.toLp 2 (i∘E)‖≤exp (n*a i))∧∃E,C E∧∃(k:ℤ)(m:ℕ),Odd m∧(2:ℝ)^(-k)≤exp (n*b)∧∀x,IsIntegral ℤ (E x*2^(-k)*m)
def H2 : Prop :=
 (∀(K:Subfield ℂ)[NumberField K],Complex.I∈K→
  let P:=EuclideanSpace ℝ (Fin 2)
  let R:=fun (A X:Type)=>A→X→X→Prop
  let L:=fun {A X}(r:R A X)=>(∀a,Equivalence (r a))∧(∀x y,(∀a,r a x y)→x=y)∧∀ _:X,∀f:A→X,∃x,∀a,r a x (f a)
  let D:=fun {A X}(r:R A X)=>Finite X∧Nonempty X∧L r
  ∃v:∀{X},R P X→(X→ℂ)→ℝ,
  (∀{X}(r:R P X),D r→v r 0=0∧∀t,0≤v r t)∧
  (∀{X Y}(r:R P X)(s:R P Y),D r→D s→∀(t:X→ℂ)(a:Finset P)(c:ℂ)(f:P→X→Y→ℂ),
  (∀i x y z w,r i x y→s i z w→f i x z=f i y w)→v s (fun y=>∑ᶠ x,t x*(c*∏i∈a,f i x y))≤v r t)∧
  (∀{I}[Fintype I]{X:I→Type}(r:∀i,R P (X i)),(∀i,D (r i))→∀t:(∀i,X i→ℂ),v (X:=∀i,X i) (fun p x y=>∀i,r i p (x i) (y i)) (fun x=>∏i,t i (x i))=∏i,v (r i) (t i))∧
  (∀s:Finset P,∃c:ℝ,0≤c∧∀{X}(r:R P X),D r→(∀a x y,¬r a x y→a∈s)→∀{I:Type}[Fintype I][Nonempty I](t:I→X→ℂ),∃i,v r (∑i,t i)≤v r (t i)*2^(c*logb 2 (Nat.card I)))∧
  (∀a b:P,let S:Finset P:={a,b};logb 2 (v (X:=S→Bool) (fun p x y=>∀i,p=i.val→x i=y i) (fun x=>if ∀i j,x i=x j then 1 else 0))=dist a b)∧
  (∀{A X}(r:R A X),D r→∀t:X→ℂ,let f:=fun p:A→P=>logb 2 (v (fun i x y=>∀j,p j=i→ r j x y) t);
  ∀p q(a b:ℝ),0≤a→0≤b→f (a•p+b•q)≤a*f p+b*f q)∧
  ∀{X}[Fintype X](r:R P X),D r→∀t:X→K,t≠0→(∀x,IsIntegral ℤ (t x))→∀(a:(K→+*ℂ)→ℝ)(b d:ℝ),0<d→(∑i,(a i+b))<0→
   ¬∀ᶠ n:ℕ in atTop,
  let F:=Fin n→X;let C:=fun E:F→K=>v (X:=F) (fun i x y=>∀j,r i (x j) (y j)) (fun x=>↑((∏j,t (x j))-E x))≤exp (n*(log (v r (K.subtype∘t))-d));
  (∀i:K→+*ℂ,∃E,C E∧‖WithLp.toLp 2 (i∘E)‖≤exp (n*a i))∧∃E,C E∧∃(k:ℤ)(m:ℕ),Odd m∧(2:ℝ)^(-k)≤exp (n*b)∧∀x,IsIntegral ℤ (E x*2^(-k)*m)) → ∀a b:ℕ,0<a→0<b→(a+1=b∨b+1=a)→
 let d:=fun (n v:ℕ)=>((n*100000/100000^v%100000:ℕ):ℝ);
 31718*log a+14899*log b-∑p∈(a*b).primeFactors,(d 39000800012300168002150026500318003750043500501005730065100739008360094801076012260140701630019150229502836036870530806343681718 (a.factorization p)+d 30000620009400128001640020200242002850033200381004360049500562006360072000818009320107001239014550174402155028020403302979864899 (b.factorization p))*log p≤100000*(max (log (max a b)/3) 8.8+7)
section

set_option maxHeartbeats 3000000 in
lemma digit0 (v : ℕ) :
    ((39000800012300168002150026500318003750043500501005730065100739008360094801076012260140701630019150229502836036870530806343681718*100000/100000^v%100000:ℕ):ℝ) =
      (100000 : ℝ) * ((match v with | 1 => 0.81718 | 2 => 0.63436 | 3 => 0.5308 | 4 => 0.3687 | 5 => 0.2836 | 6 => 0.2295 | 7 => 0.1915 | 8 => 0.1630 | 9 => 0.1407 | 10 => 0.1226 | 11 => 0.1076 | 12 => 0.0948 | 13 => 0.0836 | 14 => 0.0739 | 15 => 0.0651 | 16 => 0.0573 | 17 => 0.0501 | 18 => 0.0435 | 19 => 0.0375 | 20 => 0.0318 | 21 => 0.0265 | 22 => 0.0215 | 23 => 0.0168 | 24 => 0.0123 | 25 => 0.0080 | 26 => 0.0039 | _ => 0 : ℚ):ℝ) := by
  by_cases h : v ≤ 26
  · interval_cases v <;> norm_num
  have hv : 39000800012300168002150026500318003750043500501005730065100739008360094801076012260140701630019150229502836036870530806343681718*100000 < 100000^v :=
    lt_of_lt_of_le (b := 100000^27) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.div_eq_of_lt hv]
  split <;> first | omega | norm_num

set_option maxHeartbeats 3000000 in
lemma digit1 (v : ℕ) :
    ((30000620009400128001640020200242002850033200381004360049500562006360072000818009320107001239014550174402155028020403302979864899*100000/100000^v%100000:ℕ):ℝ) =
      (100000 : ℝ) * ((match v with | 1 => 0.64899 | 2 => 0.29798 | 3 => 0.4033 | 4 => 0.2802 | 5 => 0.2155 | 6 => 0.1744 | 7 => 0.1455 | 8 => 0.1239 | 9 => 0.1070 | 10 => 0.0932 | 11 => 0.0818 | 12 => 0.0720 | 13 => 0.0636 | 14 => 0.0562 | 15 => 0.0495 | 16 => 0.0436 | 17 => 0.0381 | 18 => 0.0332 | 19 => 0.0285 | 20 => 0.0242 | 21 => 0.0202 | 22 => 0.0164 | 23 => 0.0128 | 24 => 0.0094 | 25 => 0.0062 | 26 => 0.0030 | _ => 0 : ℚ):ℝ) := by
  by_cases h : v ≤ 26
  · interval_cases v <;> norm_num
  have hv : 30000620009400128001640020200242002850033200381004360049500562006360072000818009320107001239014550174402155028020403302979864899*100000 < 100000^v :=
    lt_of_lt_of_le (b := 100000^27) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.div_eq_of_lt hv]
  split <;> first | omega | norm_num

end
theorem main : H1 → H2 → OMA.R_oeis_a359945_R3_H1_R1.H2 := by
  intro hh hp hc
  have h := hp (hh (by
    intro hx
    apply hc
    intro A D hD
    obtain ⟨C,hC⟩ := hx A D hD
    refine ⟨C, ?_⟩
    filter_upwards [hC] with w hw
    obtain ⟨r,u,v,e,f,hr,hs,he⟩ := hw
    exact ⟨r,u,v,e,fun i => f i 0,fun i => f i 1,fun i => f i 2,fun i => f i 3,
      hr,fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2 0,(hs i).2.2 1,(hs i).2.2 2,(hs i).2.2 3⟩,he⟩))
  intro B C s hBC hB
  have hC : 0 < C := by omega
  have hm : max (B:ℝ) (C:ℝ) = C := max_eq_right (by exact_mod_cast (show B ≤ C by omega))
  cases s
  · have h' := h B C hB hC (Or.inl (by omega))
    dsimp only at h'
    rw [hm] at h'
    simp only [digit0, digit1, ← mul_add, mul_assoc, ← Finset.mul_sum] at h'
    dsimp
    norm_num only [Nat.cast_ofNat, Rat.cast_ofNat] at h'
    linarith! only [h']
  · have h' := h C B hC hB (Or.inr (by omega))
    dsimp only at h'
    rw [max_comm (C:ℝ) (B:ℝ), hm, Nat.mul_comm C B] at h'
    simp only [digit0, digit1] at h'
    simp_rw [show ∀ x y : ℝ, 100000*x+100000*y=100000*(y+x) by intros; ring,
      mul_assoc (100000:ℝ), ← Finset.mul_sum] at h'
    dsimp
    norm_num only [Nat.cast_ofNat, Rat.cast_ofNat] at h'
    linarith! only [h']
end OMA.R_oeis_a359945_R3_H1_R1_H2_R1
