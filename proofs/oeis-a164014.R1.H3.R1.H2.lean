import OMAReductions.R_oeis_a164014_R1_H3_R1
import Mathlib

/-!
# A164014, dimensions congruent to 24 modulo 64 and 2 modulo 3

Following the padded tuple construction of @Value-DD and the mixed
congruences of @kimihiro64, exclude one residue modulo each tuple product.
Every sieve step lifts only the surviving residues of the preceding step.
The bound 5000000 exceeds all the tuple lengths, excesses and sieve primes.
-/

open OMA.S_oeis_a164014
open OMA.R_oeis_a164014_R1 (kill)

private def Eligible (k : ℕ) : Prop :=
  5000000 < k ∧ (k-1).Prime ∧ ∀ z : ℕ, HasSolution k z → z = k

private theorem primeTest (k p : ℕ) (g : Eligible k) (hp : 1 < p) (hb : p < 5000000) :
    k % p ≠ 1 := by
  obtain ⟨hk,pr,_⟩ := g
  intro he
  have hd : p ∣ k - 1 := by
    refine ⟨k / p, ?_⟩
    have := Nat.mod_add_div k p
    omega
  rcases pr.eq_one_or_self_of_dvd p hd with e | e <;> omega

private theorem avoid (k : ℕ) (g : Eligible k) (m P A r : ℕ) (v : Fin m → ℕ)
    (hv : ∀ i, 0 < v i) (hs : ∑ i, v i ^ 2 = A + m) (hp : ∏ i, v i = P)
    (h : m ≤ 5000000 ∧ A ≤ 5000000 ∧ 2 ≤ P ∧ (r+A) % P = 0) :
    k % P ≠ r := by
  obtain ⟨hk,_,ht⟩ := g
  obtain ⟨hm,ha,hp2,hr⟩ := h
  intro he
  have hd : P ∣ k + A := by
    apply Nat.dvd_of_mod_eq_zero
    have hrlt : r < P := he ▸ Nat.mod_lt k (by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hrlt] at hr
    rw [Nat.add_mod, he, hr]
  have hz : (k+A) / P < k := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < P)).mpr
    have := Nat.mul_le_mul_left k hp2
    omega
  apply kill k ((k+A)/P) v hv (by omega) _ hz.ne ht
  rw [hs, hp, Nat.div_mul_cancel hd]
  omega

private theorem startClass (k : ℕ) (h64 : k % 64 = 24) (h3 : k % 3 = 2)
    (h9 : k % 9 ≠ 2) (h288 : k % 288 ≠ 248) : k % 576 ∈ ([152] : List ℕ) := by
  have chk : ∀ i : Fin 9, let z : ℕ := 64*i.val + 24
                         z % 3 = 2 → z % 9 ≠ 2 → z % 288 ≠ 248 →
                         z ∈ ([152] : List ℕ) := by decide +kernel
  have h := (Nat.mod_mod_of_dvd k (by decide : 64 ∣ 576)).trans h64
  let i : Fin 9 := ⟨k % 576 / 64, by omega⟩
  have he : 64*i.val + 24 = k % 576 := by dsimp [i]; omega
  specialize chk i
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 3 ∣ 576),
    Nat.mod_mod_of_dvd k (by decide : 9 ∣ 576),
    Nat.mod_mod_of_dvd k (by decide : 288 ∣ 576)] at chk
  exact chk h3 h9 h288

private theorem tuple1 (k : ℕ) (g : Eligible k) : k % 864 ≠ 728 :=
  avoid k g 5 864 136 728 ![2, 2, 4, 6, 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple2 (k : ℕ) (g : Eligible k) : k % 1728 ≠ 1304 :=
  avoid k g 4 1728 424 1304 ![2, 6, 8, 18]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift1 (k : ℕ) (g : Eligible k)
    (prev : k % 576 ∈ ([152] : List ℕ)) :
    k % 1728 ∈ ([152] : List ℕ) := by
  have chk : ∀ t : Fin 3, ∀ r ∈ ([152] : List ℕ),
      let z : ℕ := 576*t.val + r
      z % 3 ≠ 1 →
      (z % 864 ≠ 728 ∧
       z % 1728 ≠ 1304) →
      z ∈ ([152] : List ℕ) := by decide +kernel
  let t : Fin 3 := ⟨k % 1728 / 576, by omega⟩
  have he : 576*t.val + k % 576 = k % 1728 := by
    have hh := Nat.mod_add_div (k % 1728) 576
    rw [Nat.mod_mod_of_dvd k (by decide : 576 ∣ 1728)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 576) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 3 ∣ 1728),
    Nat.mod_mod_of_dvd k (by decide : 864 ∣ 1728),
    Nat.mod_mod_of_dvd k (by decide : 1728 ∣ 1728)] at chk
  exact chk (primeTest k 3 g (by decide) (by decide))
    ⟨tuple1 k g,
     tuple2 k g⟩

private theorem tuple3 (k : ℕ) (g : Eligible k) : k % 320 ≠ 152 :=
  avoid k g 4 320 168 152 ![2, 2, 8, 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple4 (k : ℕ) (g : Eligible k) : k % 1440 ≠ 1304 :=
  avoid k g 6 1440 136 1304 ![2, 2, 3, 3, 4, 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple5 (k : ℕ) (g : Eligible k) : k % 2880 ≠ 1880 :=
  avoid k g 4 2880 1000 1880 ![2, 6, 8, 30]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift2 (k : ℕ) (g : Eligible k)
    (prev : k % 1728 ∈ ([152] : List ℕ)) :
    k % 8640 ∈ ([3608] : List ℕ) := by
  have chk : ∀ t : Fin 5, ∀ r ∈ ([152] : List ℕ),
      let z : ℕ := 1728*t.val + r
      z % 5 ≠ 1 →
      (z % 320 ≠ 152 ∧
       (z % 1440 ≠ 1304 ∧
       z % 2880 ≠ 1880)) →
      z ∈ ([3608] : List ℕ) := by decide +kernel
  let t : Fin 5 := ⟨k % 8640 / 1728, by omega⟩
  have he : 1728*t.val + k % 1728 = k % 8640 := by
    have hh := Nat.mod_add_div (k % 8640) 1728
    rw [Nat.mod_mod_of_dvd k (by decide : 1728 ∣ 8640)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 1728) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 5 ∣ 8640),
    Nat.mod_mod_of_dvd k (by decide : 320 ∣ 8640),
    Nat.mod_mod_of_dvd k (by decide : 1440 ∣ 8640),
    Nat.mod_mod_of_dvd k (by decide : 2880 ∣ 8640)] at chk
  exact chk (primeTest k 5 g (by decide) (by decide))
    ⟨tuple3 k g,
     ⟨tuple4 k g,
     tuple5 k g⟩⟩

private theorem tuple6 (k : ℕ) (g : Eligible k) : k % 35 ≠ 33 :=
  avoid k g 2 35 72 33 ![5, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple7 (k : ℕ) (g : Eligible k) : k % 63 ≠ 62 :=
  avoid k g 3 63 64 62 ![3, 3, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple8 (k : ℕ) (g : Eligible k) : k % 2016 ≠ 1880 :=
  avoid k g 5 2016 136 1880 ![2, 4, 6, 6, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple9 (k : ℕ) (g : Eligible k) : k % 30240 ≠ 29528 :=
  avoid k g 5 30240 712 29528 ![2, 6, 9, 14, 20]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift3 (k : ℕ) (g : Eligible k)
    (prev : k % 8640 ∈ ([3608] : List ℕ)) :
    k % 60480 ∈ ([3608, 20888] : List ℕ) := by
  have chk : ∀ t : Fin 7, ∀ r ∈ ([3608] : List ℕ),
      let z : ℕ := 8640*t.val + r
      z % 7 ≠ 1 →
      ((z % 35 ≠ 33 ∧
       z % 63 ≠ 62) ∧
       (z % 2016 ≠ 1880 ∧
       z % 30240 ≠ 29528)) →
      z ∈ ([3608, 20888] : List ℕ) := by decide +kernel
  let t : Fin 7 := ⟨k % 60480 / 8640, by omega⟩
  have he : 8640*t.val + k % 8640 = k % 60480 := by
    have hh := Nat.mod_add_div (k % 60480) 8640
    rw [Nat.mod_mod_of_dvd k (by decide : 8640 ∣ 60480)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 8640) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 7 ∣ 60480),
    Nat.mod_mod_of_dvd k (by decide : 35 ∣ 60480),
    Nat.mod_mod_of_dvd k (by decide : 63 ∣ 60480),
    Nat.mod_mod_of_dvd k (by decide : 2016 ∣ 60480),
    Nat.mod_mod_of_dvd k (by decide : 30240 ∣ 60480)] at chk
  exact chk (primeTest k 7 g (by decide) (by decide))
    ⟨⟨tuple6 k g,
     tuple7 k g⟩,
     ⟨tuple8 k g,
     tuple9 k g⟩⟩

private theorem tuple10 (k : ℕ) (g : Eligible k) : k % 77 ≠ 63 :=
  avoid k g 2 77 168 63 ![7, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple11 (k : ℕ) (g : Eligible k) : k % 99 ≠ 62 :=
  avoid k g 3 99 136 62 ![3, 3, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple12 (k : ℕ) (g : Eligible k) : k % 495 ≠ 143 :=
  avoid k g 3 495 352 143 ![3, 11, 15]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple13 (k : ℕ) (g : Eligible k) : k % 704 ≠ 152 :=
  avoid k g 4 704 552 152 ![2, 2, 8, 22]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple14 (k : ℕ) (g : Eligible k) : k % 2464 ≠ 472 :=
  avoid k g 5 2464 1992 472 ![2, 2, 2, 7, 44]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple15 (k : ℕ) (g : Eligible k) : k % 6336 ≠ 1880 :=
  avoid k g 4 6336 4456 1880 ![2, 6, 8, 66]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple16 (k : ℕ) (g : Eligible k) : k % 9504 ≠ 8792 :=
  avoid k g 5 9504 712 8792 ![2, 2, 9, 12, 22]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple17 (k : ℕ) (g : Eligible k) : k % 31680 ≠ 26648 :=
  avoid k g 4 31680 5032 26648 ![2, 10, 24, 66]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple18 (k : ℕ) (g : Eligible k) : k % 31680 ≠ 23768 :=
  avoid k g 4 31680 7912 23768 ![6, 6, 10, 88]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple19 (k : ℕ) (g : Eligible k) : k % 31680 ≠ 29528 :=
  avoid k g 4 31680 2152 29528 ![6, 6, 22, 40]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple20 (k : ℕ) (g : Eligible k) : k % 44352 ≠ 43928 :=
  avoid k g 6 44352 424 43928 ![2, 3, 6, 8, 11, 14]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple21 (k : ℕ) (g : Eligible k) : k % 66528 ≠ 64088 :=
  avoid k g 6 66528 2440 64088 ![2, 2, 2, 7, 33, 36]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift4 (k : ℕ) (g : Eligible k)
    (prev : k % 60480 ∈ ([3608, 20888] : List ℕ)) :
    k % 665280 ∈ ([202328, 444248] : List ℕ) := by
  have chk : ∀ t : Fin 11, ∀ r ∈ ([3608, 20888] : List ℕ),
      let z : ℕ := 60480*t.val + r
      z % 11 ≠ 1 →
      (((z % 77 ≠ 63 ∧
       (z % 99 ≠ 62 ∧
       z % 495 ≠ 143)) ∧
       (z % 704 ≠ 152 ∧
       (z % 2464 ≠ 472 ∧
       z % 6336 ≠ 1880))) ∧
       ((z % 9504 ≠ 8792 ∧
       (z % 31680 ≠ 26648 ∧
       z % 31680 ≠ 23768)) ∧
       (z % 31680 ≠ 29528 ∧
       (z % 44352 ≠ 43928 ∧
       z % 66528 ≠ 64088)))) →
      z ∈ ([202328, 444248] : List ℕ) := by decide +kernel
  let t : Fin 11 := ⟨k % 665280 / 60480, by omega⟩
  have he : 60480*t.val + k % 60480 = k % 665280 := by
    have hh := Nat.mod_add_div (k % 665280) 60480
    rw [Nat.mod_mod_of_dvd k (by decide : 60480 ∣ 665280)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 60480) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 11 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 77 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 99 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 495 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 704 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 2464 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 6336 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 9504 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 31680 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 44352 ∣ 665280),
    Nat.mod_mod_of_dvd k (by decide : 66528 ∣ 665280)] at chk
  exact chk (primeTest k 11 g (by decide) (by decide))
    ⟨⟨⟨tuple10 k g,
     ⟨tuple11 k g,
     tuple12 k g⟩⟩,
     ⟨tuple13 k g,
     ⟨tuple14 k g,
     tuple15 k g⟩⟩⟩,
     ⟨⟨tuple16 k g,
     ⟨tuple17 k g,
     tuple18 k g⟩⟩,
     ⟨tuple19 k g,
     ⟨tuple20 k g,
     tuple21 k g⟩⟩⟩⟩

private theorem tuple22 (k : ℕ) (g : Eligible k) : k % 12672 ≠ 12248 :=
  avoid k g 6 12672 424 12248 ![2, 2, 3, 6, 11, 16]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift5 (k : ℕ) (g : Eligible k)
    (prev : k % 665280 ∈ ([202328, 444248] : List ℕ)) :
    k % 1330560 ∈ ([444248, 867608, 1109528] : List ℕ) := by
  have chk : ∀ t : Fin 2, ∀ r ∈ ([202328, 444248] : List ℕ),
      let z : ℕ := 665280*t.val + r
      z % 2 ≠ 1 →
      z % 12672 ≠ 12248 →
      z ∈ ([444248, 867608, 1109528] : List ℕ) := by decide +kernel
  let t : Fin 2 := ⟨k % 1330560 / 665280, by omega⟩
  have he : 665280*t.val + k % 665280 = k % 1330560 := by
    have hh := Nat.mod_add_div (k % 1330560) 665280
    rw [Nat.mod_mod_of_dvd k (by decide : 665280 ∣ 1330560)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 665280) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 2 ∣ 1330560),
    Nat.mod_mod_of_dvd k (by decide : 12672 ∣ 1330560)] at chk
  exact chk (primeTest k 2 g (by decide) (by decide)) (tuple22 k g)

private theorem tuple23 (k : ℕ) (g : Eligible k) : k % 175 ≠ 28 :=
  avoid k g 2 175 672 28 ![7, 25]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple24 (k : ℕ) (g : Eligible k) : k % 675 ≠ 638 :=
  avoid k g 3 675 712 638 ![3, 9, 25]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple25 (k : ℕ) (g : Eligible k) : k % 61600 ≠ 13048 :=
  avoid k g 5 61600 48552 13048 ![2, 2, 7, 10, 220]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple26 (k : ℕ) (g : Eligible k) : k % 151200 ≠ 141848 :=
  avoid k g 6 151200 9352 141848 ![2, 2, 3, 4, 35, 90]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple27 (k : ℕ) (g : Eligible k) : k % 1108800 ≠ 1089368 :=
  avoid k g 6 1108800 19432 1089368 ![2, 2, 3, 11, 70, 120]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift6 (k : ℕ) (g : Eligible k)
    (prev : k % 1330560 ∈ ([444248, 867608, 1109528] : List ℕ)) :
    k % 6652800 ∈ ([867608, 1774808, 3105368, 5101208, 6431768] : List ℕ) := by
  have chk : ∀ t : Fin 5, ∀ r ∈ ([444248, 867608, 1109528] : List ℕ),
      let z : ℕ := 1330560*t.val + r
      z % 5 ≠ 1 →
      ((z % 175 ≠ 28 ∧
       z % 675 ≠ 638) ∧
       (z % 61600 ≠ 13048 ∧
       (z % 151200 ≠ 141848 ∧
       z % 1108800 ≠ 1089368))) →
      z ∈ ([867608, 1774808, 3105368, 5101208, 6431768] : List ℕ) := by decide +kernel
  let t : Fin 5 := ⟨k % 6652800 / 1330560, by omega⟩
  have he : 1330560*t.val + k % 1330560 = k % 6652800 := by
    have hh := Nat.mod_add_div (k % 6652800) 1330560
    rw [Nat.mod_mod_of_dvd k (by decide : 1330560 ∣ 6652800)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 1330560) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 5 ∣ 6652800),
    Nat.mod_mod_of_dvd k (by decide : 175 ∣ 6652800),
    Nat.mod_mod_of_dvd k (by decide : 675 ∣ 6652800),
    Nat.mod_mod_of_dvd k (by decide : 61600 ∣ 6652800),
    Nat.mod_mod_of_dvd k (by decide : 151200 ∣ 6652800),
    Nat.mod_mod_of_dvd k (by decide : 1108800 ∣ 6652800)] at chk
  exact chk (primeTest k 5 g (by decide) (by decide))
    ⟨⟨tuple23 k g,
     tuple24 k g⟩,
     ⟨tuple25 k g,
     ⟨tuple26 k g,
     tuple27 k g⟩⟩⟩

private theorem tuple28 (k : ℕ) (g : Eligible k) : k % 65 ≠ 3 :=
  avoid k g 2 65 192 3 ![5, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple29 (k : ℕ) (g : Eligible k) : k % 832 ≠ 88 :=
  avoid k g 4 832 744 88 ![2, 2, 8, 26]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple30 (k : ℕ) (g : Eligible k) : k % 1001 ≠ 665 :=
  avoid k g 3 1001 336 665 ![7, 11, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple31 (k : ℕ) (g : Eligible k) : k % 1664 ≠ 728 :=
  avoid k g 4 1664 936 728 ![2, 2, 16, 26]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple32 (k : ℕ) (g : Eligible k) : k % 3744 ≠ 1016 :=
  avoid k g 6 3744 2728 1016 ![2, 2, 2, 3, 3, 52]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple33 (k : ℕ) (g : Eligible k) : k % 7488 ≠ 1304 :=
  avoid k g 4 7488 6184 1304 ![2, 6, 8, 78]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple34 (k : ℕ) (g : Eligible k) : k % 9152 ≠ 728 :=
  avoid k g 4 9152 8424 728 ![2, 2, 26, 88]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple35 (k : ℕ) (g : Eligible k) : k % 18304 ≠ 4952 :=
  avoid k g 4 18304 31656 4952 ![2, 2, 26, 176]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple36 (k : ℕ) (g : Eligible k) : k % 26208 ≠ 22904 :=
  avoid k g 5 26208 3304 22904 ![2, 2, 4, 39, 42]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple37 (k : ℕ) (g : Eligible k) : k % 32175 ≠ 28943 :=
  avoid k g 5 32175 3232 28943 ![3, 3, 5, 13, 55]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple38 (k : ℕ) (g : Eligible k) : k % 37440 ≠ 35288 :=
  avoid k g 4 37440 2152 35288 ![2, 24, 26, 30]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple39 (k : ℕ) (g : Eligible k) : k % 45045 ≠ 15218 :=
  avoid k g 3 45045 74872 15218 ![11, 15, 273]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple40 (k : ℕ) (g : Eligible k) : k % 58240 ≠ 56728 :=
  avoid k g 5 58240 1512 56728 ![4, 4, 5, 26, 28]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple41 (k : ℕ) (g : Eligible k) : k % 82368 ≠ 81944 :=
  avoid k g 6 82368 424 81944 ![2, 6, 6, 8, 11, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple42 (k : ℕ) (g : Eligible k) : k % 82368 ≠ 76760 :=
  avoid k g 4 82368 5608 76760 ![2, 24, 26, 66]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple43 (k : ℕ) (g : Eligible k) : k % 187200 ≠ 182168 :=
  avoid k g 6 187200 5032 182168 ![2, 2, 2, 15, 24, 65]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple44 (k : ℕ) (g : Eligible k) : k % 224640 ≠ 202328 :=
  avoid k g 4 224640 22312 202328 ![2, 26, 30, 144]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple45 (k : ℕ) (g : Eligible k) : k % 1235520 ≠ 254168 :=
  avoid k g 4 1235520 981352 254168 ![2, 24, 26, 990]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple46 (k : ℕ) (g : Eligible k) : k % 2471040 ≠ 2250008 :=
  avoid k g 5 2471040 221032 2250008 ![4, 5, 6, 44, 468]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple47 (k : ℕ) (g : Eligible k) : k % 21621600 ≠ 21400568 :=
  avoid k g 6 21621600 221032 21400568 ![2, 5, 10, 11, 42, 468]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift7 (k : ℕ) (g : Eligible k)
    (prev : k % 6652800 ∈ ([867608, 1774808, 3105368, 5101208, 6431768] : List ℕ)) :
    k % 86486400 ∈ ([7520408, 8427608, 47437208, 67395608, 78282008] : List ℕ) := by
  have chk : ∀ t : Fin 13, ∀ r ∈ ([867608, 1774808, 3105368, 5101208, 6431768] : List ℕ),
      let z : ℕ := 6652800*t.val + r
      z % 13 ≠ 1 →
      ((((z % 65 ≠ 3 ∧
       z % 832 ≠ 88) ∧
       (z % 1001 ≠ 665 ∧
       (z % 1664 ≠ 728 ∧
       z % 3744 ≠ 1016))) ∧
       ((z % 7488 ≠ 1304 ∧
       z % 9152 ≠ 728) ∧
       (z % 18304 ≠ 4952 ∧
       (z % 26208 ≠ 22904 ∧
       z % 32175 ≠ 28943)))) ∧
       (((z % 37440 ≠ 35288 ∧
       z % 45045 ≠ 15218) ∧
       (z % 58240 ≠ 56728 ∧
       (z % 82368 ≠ 81944 ∧
       z % 82368 ≠ 76760))) ∧
       ((z % 187200 ≠ 182168 ∧
       z % 224640 ≠ 202328) ∧
       (z % 1235520 ≠ 254168 ∧
       (z % 2471040 ≠ 2250008 ∧
       z % 21621600 ≠ 21400568))))) →
      z ∈ ([7520408, 8427608, 47437208, 67395608, 78282008] : List ℕ) := by decide +kernel
  let t : Fin 13 := ⟨k % 86486400 / 6652800, by omega⟩
  have he : 6652800*t.val + k % 6652800 = k % 86486400 := by
    have hh := Nat.mod_add_div (k % 86486400) 6652800
    rw [Nat.mod_mod_of_dvd k (by decide : 6652800 ∣ 86486400)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 6652800) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 13 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 65 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 832 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 1001 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 1664 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 3744 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 7488 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 9152 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 18304 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 26208 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 32175 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 37440 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 45045 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 58240 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 82368 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 187200 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 224640 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 1235520 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 2471040 ∣ 86486400),
    Nat.mod_mod_of_dvd k (by decide : 21621600 ∣ 86486400)] at chk
  exact chk (primeTest k 13 g (by decide) (by decide))
    ⟨⟨⟨⟨tuple28 k g,
     tuple29 k g⟩,
     ⟨tuple30 k g,
     ⟨tuple31 k g,
     tuple32 k g⟩⟩⟩,
     ⟨⟨tuple33 k g,
     tuple34 k g⟩,
     ⟨tuple35 k g,
     ⟨tuple36 k g,
     tuple37 k g⟩⟩⟩⟩,
     ⟨⟨⟨tuple38 k g,
     tuple39 k g⟩,
     ⟨tuple40 k g,
     ⟨tuple41 k g,
     tuple42 k g⟩⟩⟩,
     ⟨⟨tuple43 k g,
     tuple44 k g⟩,
     ⟨tuple45 k g,
     ⟨tuple46 k g,
     tuple47 k g⟩⟩⟩⟩⟩

private theorem tuple48 (k : ℕ) (g : Eligible k) : k % 14175 ≠ 12383 :=
  avoid k g 3 14175 1792 12383 ![21, 25, 27]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple49 (k : ℕ) (g : Eligible k) : k % 36288 ≠ 32984 :=
  avoid k g 6 36288 3304 32984 ![2, 2, 2, 9, 9, 56]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple50 (k : ℕ) (g : Eligible k) : k % 114048 ≠ 102104 :=
  avoid k g 5 114048 11944 102104 ![2, 4, 11, 12, 108]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple51 (k : ℕ) (g : Eligible k) : k % 336960 ≠ 262808 :=
  avoid k g 4 336960 74152 262808 ![2, 24, 26, 270]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift8 (k : ℕ) (g : Eligible k)
    (prev : k % 86486400 ∈ ([7520408, 8427608, 47437208, 67395608, 78282008] : List ℕ)) :
    k % 259459200 ∈ ([7520408, 67395608, 78282008] : List ℕ) := by
  have chk : ∀ t : Fin 3, ∀ r ∈ ([7520408, 8427608, 47437208, 67395608, 78282008] : List ℕ),
      let z : ℕ := 86486400*t.val + r
      z % 3 ≠ 1 →
      ((z % 14175 ≠ 12383 ∧
       z % 36288 ≠ 32984) ∧
       (z % 114048 ≠ 102104 ∧
       z % 336960 ≠ 262808)) →
      z ∈ ([7520408, 67395608, 78282008] : List ℕ) := by decide +kernel
  let t : Fin 3 := ⟨k % 259459200 / 86486400, by omega⟩
  have he : 86486400*t.val + k % 86486400 = k % 259459200 := by
    have hh := Nat.mod_add_div (k % 259459200) 86486400
    rw [Nat.mod_mod_of_dvd k (by decide : 86486400 ∣ 259459200)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 86486400) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 3 ∣ 259459200),
    Nat.mod_mod_of_dvd k (by decide : 14175 ∣ 259459200),
    Nat.mod_mod_of_dvd k (by decide : 36288 ∣ 259459200),
    Nat.mod_mod_of_dvd k (by decide : 114048 ∣ 259459200),
    Nat.mod_mod_of_dvd k (by decide : 336960 ∣ 259459200)] at chk
  exact chk (primeTest k 3 g (by decide) (by decide))
    ⟨⟨tuple48 k g,
     tuple49 k g⟩,
     ⟨tuple50 k g,
     tuple51 k g⟩⟩

private theorem tuple52 (k : ℕ) (g : Eligible k) : k % 16128 ≠ 12824 :=
  avoid k g 5 16128 3304 12824 ![2, 3, 4, 12, 56]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple53 (k : ℕ) (g : Eligible k) : k % 209664 ≠ 182168 :=
  avoid k g 5 209664 27496 182168 ![2, 3, 4, 56, 156]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift9 (k : ℕ) (g : Eligible k)
    (prev : k % 259459200 ∈ ([7520408, 67395608, 78282008] : List ℕ)) :
    k % 518918400 ∈ ([326854808] : List ℕ) := by
  have chk : ∀ t : Fin 2, ∀ r ∈ ([7520408, 67395608, 78282008] : List ℕ),
      let z : ℕ := 259459200*t.val + r
      z % 2 ≠ 1 →
      (z % 16128 ≠ 12824 ∧
       z % 209664 ≠ 182168) →
      z ∈ ([326854808] : List ℕ) := by decide +kernel
  let t : Fin 2 := ⟨k % 518918400 / 259459200, by omega⟩
  have he : 259459200*t.val + k % 259459200 = k % 518918400 := by
    have hh := Nat.mod_add_div (k % 518918400) 259459200
    rw [Nat.mod_mod_of_dvd k (by decide : 259459200 ∣ 518918400)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 259459200) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 2 ∣ 518918400),
    Nat.mod_mod_of_dvd k (by decide : 16128 ∣ 518918400),
    Nat.mod_mod_of_dvd k (by decide : 209664 ∣ 518918400)] at chk
  exact chk (primeTest k 2 g (by decide) (by decide))
    ⟨tuple52 k g,
     tuple53 k g⟩

private theorem tuple54 (k : ℕ) (g : Eligible k) : k % 85 ≠ 28 :=
  avoid k g 2 85 312 28 ![5, 17]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple55 (k : ℕ) (g : Eligible k) : k % 119 ≠ 21 :=
  avoid k g 2 119 336 21 ![7, 17]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple56 (k : ℕ) (g : Eligible k) : k % 1088 ≠ 728 :=
  avoid k g 5 1088 360 728 ![2, 2, 2, 8, 17]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple57 (k : ℕ) (g : Eligible k) : k % 5355 ≠ 1673 :=
  avoid k g 3 5355 14392 1673 ![3, 15, 119]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple58 (k : ℕ) (g : Eligible k) : k % 24480 ≠ 23768 :=
  avoid k g 7 24480 712 23768 ![2, 2, 2, 3, 3, 17, 20]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple59 (k : ℕ) (g : Eligible k) : k % 25245 ≠ 15218 :=
  avoid k g 3 25245 35272 15218 ![9, 15, 187]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple60 (k : ℕ) (g : Eligible k) : k % 29376 ≠ 27800 :=
  avoid k g 4 29376 1576 27800 ![6, 8, 18, 34]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple61 (k : ℕ) (g : Eligible k) : k % 48960 ≠ 29528 :=
  avoid k g 4 48960 19432 29528 ![2, 6, 30, 136]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple62 (k : ℕ) (g : Eligible k) : k % 63648 ≠ 59768 :=
  avoid k g 6 63648 3880 59768 ![2, 2, 3, 3, 34, 52]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple63 (k : ℕ) (g : Eligible k) : k % 65637 ≠ 63629 :=
  avoid k g 4 65637 2008 63629 ![9, 11, 17, 39]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple64 (k : ℕ) (g : Eligible k) : k % 70720 ≠ 70168 :=
  avoid k g 7 70720 552 70168 ![2, 2, 2, 5, 8, 13, 17]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple65 (k : ℕ) (g : Eligible k) : k % 376992 ≠ 313208 :=
  avoid k g 5 376992 63784 313208 ![2, 2, 4, 102, 231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple66 (k : ℕ) (g : Eligible k) : k % 777920 ≠ 677528 :=
  avoid k g 4 777920 100392 677528 ![2, 10, 136, 286]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple67 (k : ℕ) (g : Eligible k) : k % 1346400 ≠ 1342808 :=
  avoid k g 7 1346400 3592 1342808 ![2, 2, 4, 6, 15, 17, 55]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple68 (k : ℕ) (g : Eligible k) : k % 3182400 ≠ 2998808 :=
  avoid k g 5 3182400 183592 2998808 ![2, 2, 15, 130, 408]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift10 (k : ℕ) (g : Eligible k)
    (prev : k % 518918400 ∈ ([326854808] : List ℕ)) :
    k % 8821612800 ∈ ([7072794008] : List ℕ) := by
  have chk : ∀ t : Fin 17, ∀ r ∈ ([326854808] : List ℕ),
      let z : ℕ := 518918400*t.val + r
      z % 17 ≠ 1 →
      (((z % 85 ≠ 28 ∧
       (z % 119 ≠ 21 ∧
       z % 1088 ≠ 728)) ∧
       ((z % 5355 ≠ 1673 ∧
       z % 24480 ≠ 23768) ∧
       (z % 25245 ≠ 15218 ∧
       z % 29376 ≠ 27800))) ∧
       (((z % 48960 ≠ 29528 ∧
       z % 63648 ≠ 59768) ∧
       (z % 65637 ≠ 63629 ∧
       z % 70720 ≠ 70168)) ∧
       ((z % 376992 ≠ 313208 ∧
       z % 777920 ≠ 677528) ∧
       (z % 1346400 ≠ 1342808 ∧
       z % 3182400 ≠ 2998808)))) →
      z ∈ ([7072794008] : List ℕ) := by decide +kernel
  let t : Fin 17 := ⟨k % 8821612800 / 518918400, by omega⟩
  have he : 518918400*t.val + k % 518918400 = k % 8821612800 := by
    have hh := Nat.mod_add_div (k % 8821612800) 518918400
    rw [Nat.mod_mod_of_dvd k (by decide : 518918400 ∣ 8821612800)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 518918400) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 17 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 85 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 119 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 1088 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 5355 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 24480 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 25245 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 29376 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 48960 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 63648 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 65637 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 70720 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 376992 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 777920 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 1346400 ∣ 8821612800),
    Nat.mod_mod_of_dvd k (by decide : 3182400 ∣ 8821612800)] at chk
  exact chk (primeTest k 17 g (by decide) (by decide))
    ⟨⟨⟨tuple54 k g,
     ⟨tuple55 k g,
     tuple56 k g⟩⟩,
     ⟨⟨tuple57 k g,
     tuple58 k g⟩,
     ⟨tuple59 k g,
     tuple60 k g⟩⟩⟩,
     ⟨⟨⟨tuple61 k g,
     tuple62 k g⟩,
     ⟨tuple63 k g,
     tuple64 k g⟩⟩,
     ⟨⟨tuple65 k g,
     tuple66 k g⟩,
     ⟨tuple67 k g,
     tuple68 k g⟩⟩⟩⟩

private theorem tuple69 (k : ℕ) (g : Eligible k) : k % 665 ≠ 238 :=
  avoid k g 2 665 9072 238 ![7, 95]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple70 (k : ℕ) (g : Eligible k) : k % 1197 ≠ 287 :=
  avoid k g 3 1197 3304 287 ![3, 7, 57]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple71 (k : ℕ) (g : Eligible k) : k % 1216 ≠ 920 :=
  avoid k g 4 1216 1512 920 ![2, 2, 8, 38]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple72 (k : ℕ) (g : Eligible k) : k % 1235 ≠ 683 :=
  avoid k g 3 1235 552 683 ![5, 13, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple73 (k : ℕ) (g : Eligible k) : k % 5472 ≠ 5048 :=
  avoid k g 6 5472 424 5048 ![2, 2, 3, 4, 6, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple74 (k : ℕ) (g : Eligible k) : k % 10773 ≠ 3122 :=
  avoid k g 3 10773 18424 3122 ![3, 27, 133]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple75 (k : ℕ) (g : Eligible k) : k % 10944 ≠ 8792 :=
  avoid k g 4 10944 13096 8792 ![2, 6, 8, 114]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple76 (k : ℕ) (g : Eligible k) : k % 30400 ≠ 21208 :=
  avoid k g 5 30400 9192 21208 ![2, 2, 8, 10, 95]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple77 (k : ℕ) (g : Eligible k) : k % 54720 ≠ 18008 :=
  avoid k g 4 54720 36712 18008 ![2, 6, 24, 190]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple78 (k : ℕ) (g : Eligible k) : k % 109440 ≠ 90008 :=
  avoid k g 4 109440 19432 90008 ![2, 6, 80, 114]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple79 (k : ℕ) (g : Eligible k) : k % 109440 ≠ 101528 :=
  avoid k g 4 109440 7912 101528 ![6, 6, 38, 80]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple80 (k : ℕ) (g : Eligible k) : k % 492480 ≠ 444248 :=
  avoid k g 4 492480 48232 444248 ![6, 10, 38, 216]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple81 (k : ℕ) (g : Eligible k) : k % 1094400 ≠ 723608 :=
  avoid k g 5 1094400 370792 723608 ![2, 2, 15, 30, 608]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple82 (k : ℕ) (g : Eligible k) : k % 1422720 ≠ 1351448 :=
  avoid k g 4 1422720 71272 1351448 ![2, 26, 114, 240]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple83 (k : ℕ) (g : Eligible k) : k % 3370752 ≠ 3085208 :=
  avoid k g 5 3370752 285544 3085208 ![2, 3, 24, 44, 532]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple84 (k : ℕ) (g : Eligible k) : k % 5581440 ≠ 5515928 :=
  avoid k g 7 5581440 65512 5515928 ![2, 4, 4, 4, 9, 19, 255]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift11 (k : ℕ) (g : Eligible k)
    (prev : k % 8821612800 ∈ ([7072794008] : List ℕ)) :
    k % 167610643200 ∈ ([68824083608, 157040211608] : List ℕ) := by
  have chk : ∀ t : Fin 19, ∀ r ∈ ([7072794008] : List ℕ),
      let z : ℕ := 8821612800*t.val + r
      z % 19 ≠ 1 →
      ((((z % 665 ≠ 238 ∧
       z % 1197 ≠ 287) ∧
       (z % 1216 ≠ 920 ∧
       z % 1235 ≠ 683)) ∧
       ((z % 5472 ≠ 5048 ∧
       z % 10773 ≠ 3122) ∧
       (z % 10944 ≠ 8792 ∧
       z % 30400 ≠ 21208))) ∧
       (((z % 54720 ≠ 18008 ∧
       z % 109440 ≠ 90008) ∧
       (z % 109440 ≠ 101528 ∧
       z % 492480 ≠ 444248)) ∧
       ((z % 1094400 ≠ 723608 ∧
       z % 1422720 ≠ 1351448) ∧
       (z % 3370752 ≠ 3085208 ∧
       z % 5581440 ≠ 5515928)))) →
      z ∈ ([68824083608, 157040211608] : List ℕ) := by decide +kernel
  let t : Fin 19 := ⟨k % 167610643200 / 8821612800, by omega⟩
  have he : 8821612800*t.val + k % 8821612800 = k % 167610643200 := by
    have hh := Nat.mod_add_div (k % 167610643200) 8821612800
    rw [Nat.mod_mod_of_dvd k (by decide : 8821612800 ∣ 167610643200)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 8821612800) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 19 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 665 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 1197 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 1216 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 1235 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 5472 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 10773 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 10944 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 30400 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 54720 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 109440 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 492480 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 1094400 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 1422720 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 3370752 ∣ 167610643200),
    Nat.mod_mod_of_dvd k (by decide : 5581440 ∣ 167610643200)] at chk
  exact chk (primeTest k 19 g (by decide) (by decide))
    ⟨⟨⟨⟨tuple69 k g,
     tuple70 k g⟩,
     ⟨tuple71 k g,
     tuple72 k g⟩⟩,
     ⟨⟨tuple73 k g,
     tuple74 k g⟩,
     ⟨tuple75 k g,
     tuple76 k g⟩⟩⟩,
     ⟨⟨⟨tuple77 k g,
     tuple78 k g⟩,
     ⟨tuple79 k g,
     tuple80 k g⟩⟩,
     ⟨⟨tuple81 k g,
     tuple82 k g⟩,
     ⟨tuple83 k g,
     tuple84 k g⟩⟩⟩⟩

private theorem tuple85 (k : ℕ) (g : Eligible k) : k % 115 ≠ 23 :=
  avoid k g 2 115 552 23 ![5, 23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple86 (k : ℕ) (g : Eligible k) : k % 805 ≠ 413 :=
  avoid k g 2 805 13272 413 ![7, 115]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple87 (k : ℕ) (g : Eligible k) : k % 1449 ≠ 980 :=
  avoid k g 3 1449 4816 980 ![3, 7, 69]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple88 (k : ℕ) (g : Eligible k) : k % 2737 ≠ 1162 :=
  avoid k g 2 2737 26208 1162 ![17, 161]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple89 (k : ℕ) (g : Eligible k) : k % 5175 ≠ 4958 :=
  avoid k g 3 5175 5392 4958 ![3, 25, 69]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple90 (k : ℕ) (g : Eligible k) : k % 6624 ≠ 4472 :=
  avoid k g 6 6624 2152 4472 ![2, 2, 3, 3, 4, 46]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple91 (k : ℕ) (g : Eligible k) : k % 13248 ≠ 10520 :=
  avoid k g 4 13248 2728 10520 ![2, 6, 24, 46]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple92 (k : ℕ) (g : Eligible k) : k % 26496 ≠ 22040 :=
  avoid k g 4 26496 4456 22040 ![2, 6, 46, 48]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple93 (k : ℕ) (g : Eligible k) : k % 36225 ≠ 34433 :=
  avoid k g 5 36225 1792 34433 ![3, 3, 5, 23, 35]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple94 (k : ℕ) (g : Eligible k) : k % 38272 ≠ 35224 :=
  avoid k g 4 38272 3048 35224 ![2, 16, 26, 46]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple95 (k : ℕ) (g : Eligible k) : k % 52992 ≠ 43928 :=
  avoid k g 5 52992 9064 43928 ![2, 3, 4, 24, 92]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple96 (k : ℕ) (g : Eligible k) : k % 52992 ≠ 41624 :=
  avoid k g 4 52992 11368 41624 ![2, 6, 46, 96]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple97 (k : ℕ) (g : Eligible k) : k % 56925 ≠ 53333 :=
  avoid k g 5 56925 3592 53333 ![3, 3, 5, 23, 55]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple98 (k : ℕ) (g : Eligible k) : k % 66240 ≠ 49688 :=
  avoid k g 4 66240 16552 49688 ![2, 6, 46, 120]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple99 (k : ℕ) (g : Eligible k) : k % 132480 ≠ 113048 :=
  avoid k g 4 132480 19432 113048 ![6, 10, 16, 138]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple100 (k : ℕ) (g : Eligible k) : k % 137655 ≠ 120743 :=
  avoid k g 3 137655 16912 120743 ![21, 57, 115]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple101 (k : ℕ) (g : Eligible k) : k % 251712 ≠ 60632 :=
  avoid k g 6 251712 191080 60632 ![2, 2, 3, 6, 8, 437]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple102 (k : ℕ) (g : Eligible k) : k % 263925 ≠ 235133 :=
  avoid k g 3 263925 28792 235133 ![25, 69, 153]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple103 (k : ℕ) (g : Eligible k) : k % 331200 ≠ 306008 :=
  avoid k g 4 331200 25192 306008 ![2, 24, 46, 150]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple104 (k : ℕ) (g : Eligible k) : k % 602784 ≠ 512792 :=
  avoid k g 6 602784 89992 512792 ![2, 2, 2, 12, 21, 299]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple105 (k : ℕ) (g : Eligible k) : k % 1258560 ≠ 1253528 :=
  avoid k g 4 1258560 5032 1253528 ![24, 30, 38, 46]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple106 (k : ℕ) (g : Eligible k) : k % 3845600 ≠ 3798008 :=
  avoid k g 5 3845600 47592 3798008 ![2, 2, 55, 92, 190]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple107 (k : ℕ) (g : Eligible k) : k % 4754560 ≠ 4743448 :=
  avoid k g 4 4754560 11112 4743448 ![34, 38, 46, 80]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple108 (k : ℕ) (g : Eligible k) : k % 6557760 ≠ 2388248 :=
  avoid k g 4 6557760 4169512 2388248 ![2, 6, 270, 2024]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple109 (k : ℕ) (g : Eligible k) : k % 7928928 ≠ 7883288 :=
  avoid k g 6 7928928 45640 7883288 ![2, 2, 3, 38, 92, 189]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple110 (k : ℕ) (g : Eligible k) : k % 8525088 ≠ 8461304 :=
  avoid k g 5 8525088 63784 8461304 ![2, 9, 22, 92, 234]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple111 (k : ℕ) (g : Eligible k) : k % 13214880 ≠ 10665368 :=
  avoid k g 5 13214880 2549512 10665368 ![2, 9, 10, 46, 1596]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem tuple112 (k : ℕ) (g : Eligible k) : k % 19381824 ≠ 18608408 :=
  avoid k g 4 19381824 773416 18608408 ![6, 42, 88, 874]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem lift12 (k : ℕ) (g : Eligible k)
    (prev : k % 167610643200 ∈ ([68824083608, 157040211608] : List ℕ)) :
    k % 3855044793600 ∈ ([] : List ℕ) := by
  have chk : ∀ t : Fin 23, ∀ r ∈ ([68824083608, 157040211608] : List ℕ),
      let z : ℕ := 167610643200*t.val + r
      z % 23 ≠ 1 →
      ((((z % 115 ≠ 23 ∧
       (z % 805 ≠ 413 ∧
       z % 1449 ≠ 980)) ∧
       ((z % 2737 ≠ 1162 ∧
       z % 5175 ≠ 4958) ∧
       (z % 6624 ≠ 4472 ∧
       z % 13248 ≠ 10520))) ∧
       ((z % 26496 ≠ 22040 ∧
       (z % 36225 ≠ 34433 ∧
       z % 38272 ≠ 35224)) ∧
       ((z % 52992 ≠ 43928 ∧
       z % 52992 ≠ 41624) ∧
       (z % 56925 ≠ 53333 ∧
       z % 66240 ≠ 49688)))) ∧
       (((z % 132480 ≠ 113048 ∧
       (z % 137655 ≠ 120743 ∧
       z % 251712 ≠ 60632)) ∧
       ((z % 263925 ≠ 235133 ∧
       z % 331200 ≠ 306008) ∧
       (z % 602784 ≠ 512792 ∧
       z % 1258560 ≠ 1253528))) ∧
       ((z % 3845600 ≠ 3798008 ∧
       (z % 4754560 ≠ 4743448 ∧
       z % 6557760 ≠ 2388248)) ∧
       ((z % 7928928 ≠ 7883288 ∧
       z % 8525088 ≠ 8461304) ∧
       (z % 13214880 ≠ 10665368 ∧
       z % 19381824 ≠ 18608408))))) →
      z ∈ ([] : List ℕ) := by decide +kernel
  let t : Fin 23 := ⟨k % 3855044793600 / 167610643200, by omega⟩
  have he : 167610643200*t.val + k % 167610643200 = k % 3855044793600 := by
    have hh := Nat.mod_add_div (k % 3855044793600) 167610643200
    rw [Nat.mod_mod_of_dvd k (by decide : 167610643200 ∣ 3855044793600)] at hh
    exact (Nat.add_comm _ _).trans hh
  specialize chk t (k % 167610643200) prev
  dsimp only at chk
  rw [he, Nat.mod_mod_of_dvd k (by decide : 23 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 115 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 805 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 1449 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 2737 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 5175 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 6624 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 13248 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 26496 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 36225 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 38272 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 52992 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 56925 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 66240 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 132480 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 137655 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 251712 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 263925 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 331200 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 602784 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 1258560 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 3845600 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 4754560 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 6557760 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 7928928 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 8525088 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 13214880 ∣ 3855044793600),
    Nat.mod_mod_of_dvd k (by decide : 19381824 ∣ 3855044793600)] at chk
  exact chk (primeTest k 23 g (by decide) (by decide))
    ⟨⟨⟨⟨tuple85 k g,
     ⟨tuple86 k g,
     tuple87 k g⟩⟩,
     ⟨⟨tuple88 k g,
     tuple89 k g⟩,
     ⟨tuple90 k g,
     tuple91 k g⟩⟩⟩,
     ⟨⟨tuple92 k g,
     ⟨tuple93 k g,
     tuple94 k g⟩⟩,
     ⟨⟨tuple95 k g,
     tuple96 k g⟩,
     ⟨tuple97 k g,
     tuple98 k g⟩⟩⟩⟩,
     ⟨⟨⟨tuple99 k g,
     ⟨tuple100 k g,
     tuple101 k g⟩⟩,
     ⟨⟨tuple102 k g,
     tuple103 k g⟩,
     ⟨tuple104 k g,
     tuple105 k g⟩⟩⟩,
     ⟨⟨tuple106 k g,
     ⟨tuple107 k g,
     tuple108 k g⟩⟩,
     ⟨⟨tuple109 k g,
     tuple110 k g⟩,
     ⟨tuple111 k g,
     tuple112 k g⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_oeis_a164014_R1_H3_R1.H2 := by
  refine (Set.finite_Iic (5000000 : ℕ)).subset ?_
  rintro k ⟨⟨pr,h64,h9,hx,ht⟩,h3⟩
  change k ≤ 5000000
  by_contra! hk
  have g : Eligible k := ⟨hk,pr,ht⟩
  have h0 := startClass k h64 h3 h9 hx.2.2.1
  have h1 := lift1 k g h0
  have h2 := lift2 k g h1
  have h3 := lift3 k g h2
  have h4 := lift4 k g h3
  have h5 := lift5 k g h4
  have h6 := lift6 k g h5
  have h7 := lift7 k g h6
  have h8 := lift8 k g h7
  have h9 := lift9 k g h8
  have h10 := lift10 k g h9
  have h11 := lift11 k g h10
  have h12 := lift12 k g h11
  exact List.not_mem_nil h12
