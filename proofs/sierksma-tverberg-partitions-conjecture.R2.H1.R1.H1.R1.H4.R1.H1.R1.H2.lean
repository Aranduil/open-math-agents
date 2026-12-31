import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of Sierksma conjecture for d = 2, r = 3 (seven points in the plane have at least
-- four Tverberg 3-partitions) via chirotope and 3-line determinant Grassmann-Plucker identities.

namespace OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H2

private def D (q : Fin 7 → ℚ × ℚ) (i j k : Fin 7) : ℚ :=
  ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
    ((q j).2 - (q i).2) * ((q k).1 - (q i).1)

private def L (q : Fin 7 → ℚ × ℚ) (a b c d u v : Fin 7) : ℚ :=
  D q c d b * D q u v a - D q c d a * D q u v b

private def regular (q : Fin 7 → ℚ × ℚ) : Prop :=
  (∀ e : Fin 3 ↪ Fin 7, D q (e 0) (e 1) (e 2) ≠ 0) ∧
  (∀ e : Fin 6 ↪ Fin 7, L q (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) ≠ 0)

private def turns (q : Fin 7 → ℚ × ℚ) : Fin 7 → Fin 7 → Fin 7 → Bool :=
  fun i j k => decide (0 < D q i j k)

private def sides (q : Fin 7 → ℚ × ℚ) : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Bool :=
  fun a b c d u v => decide (0 < L q a b c d u v)

private def triangle (f : Fin 7 → Fin 7 → Bool) (b : Finset (Fin 7)) : Prop :=
  ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i

private def covers (t : Fin 7 → Fin 7 → Fin 7 → Bool)
    (s : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Bool) :
    Set (Finset (Finset (Fin 7))) :=
  {B | B.card = 3 ∧ (∀ u : Fin 7, ∃! b, b ∈ B ∧ u ∈ b) ∧
    ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
     (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
        t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
        ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}

private def tEntry (v : Nat) : Fin 7 × Fin 7 × Fin 7 :=
  if v < 17 then
    if v < 8 then
      if v < 4 then
        if v < 2 then
          if v < 1 then
            (0, 1, 2)
          else
            (0, 1, 3)
        else
          if v < 3 then
            (0, 1, 4)
          else
            (0, 1, 5)
      else
        if v < 6 then
          if v < 5 then
            (0, 1, 6)
          else
            (0, 2, 3)
        else
          if v < 7 then
            (0, 2, 4)
          else
            (0, 2, 5)
    else
      if v < 12 then
        if v < 10 then
          if v < 9 then
            (0, 2, 6)
          else
            (0, 3, 4)
        else
          if v < 11 then
            (0, 3, 5)
          else
            (0, 3, 6)
      else
        if v < 14 then
          if v < 13 then
            (0, 4, 5)
          else
            (0, 4, 6)
        else
          if v < 15 then
            (0, 5, 6)
          else
            if v < 16 then
              (1, 2, 3)
            else
              (1, 2, 4)
  else
    if v < 26 then
      if v < 21 then
        if v < 19 then
          if v < 18 then
            (1, 2, 5)
          else
            (1, 2, 6)
        else
          if v < 20 then
            (1, 3, 4)
          else
            (1, 3, 5)
      else
        if v < 23 then
          if v < 22 then
            (1, 3, 6)
          else
            (1, 4, 5)
        else
          if v < 24 then
            (1, 4, 6)
          else
            if v < 25 then
              (1, 5, 6)
            else
              (2, 3, 4)
    else
      if v < 30 then
        if v < 28 then
          if v < 27 then
            (2, 3, 5)
          else
            (2, 3, 6)
        else
          if v < 29 then
            (2, 4, 5)
          else
            (2, 4, 6)
      else
        if v < 32 then
          if v < 31 then
            (2, 5, 6)
          else
            (3, 4, 5)
        else
          if v < 33 then
            (3, 4, 6)
          else
            if v < 34 then
              (3, 5, 6)
            else
              (4, 5, 6)

private def idxTKey (k : Nat) : Nat :=
  if k < 85 then
    if k < 22 then
      if k < 14 then
        if k < 12 then
          if k < 11 then
            0
          else
            1
        else
          if k < 13 then
            2
          else
            3
      else
        if k < 20 then
          if k < 19 then
            4
          else
            5
        else
          if k < 21 then
            6
          else
            7
    else
      if k < 37 then
        if k < 29 then
          if k < 28 then
            8
          else
            9
        else
          if k < 30 then
            10
          else
            11
      else
        if k < 46 then
          if k < 38 then
            12
          else
            13
        else
          if k < 83 then
            14
          else
            if k < 84 then
              15
            else
              16
  else
    if k < 157 then
      if k < 94 then
        if k < 92 then
          if k < 86 then
            17
          else
            18
        else
          if k < 93 then
            19
          else
            20
      else
        if k < 102 then
          if k < 101 then
            21
          else
            22
        else
          if k < 110 then
            23
          else
            if k < 156 then
              24
            else
              25
    else
      if k < 174 then
        if k < 165 then
          if k < 158 then
            26
          else
            27
        else
          if k < 166 then
            28
          else
            29
      else
        if k < 230 then
          if k < 229 then
            30
          else
            31
        else
          if k < 238 then
            32
          else
            if k < 302 then
              33
            else
              34

private def idxT (i j k : Nat) : Nat :=
  idxTKey (i * 64 + j * 8 + k)

private def lEntry (v : Nat) : Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 :=
  if v < 52 then
    if v < 26 then
      if v < 13 then
        if v < 6 then
          if v < 3 then
            if v < 1 then
              (0, 1, 2, 3, 4, 5)
            else
              if v < 2 then
                (0, 1, 2, 4, 3, 5)
              else
                (0, 1, 2, 5, 3, 4)
          else
            if v < 4 then
              (0, 2, 1, 3, 4, 5)
            else
              if v < 5 then
                (0, 2, 1, 4, 3, 5)
              else
                (0, 2, 1, 5, 3, 4)
        else
          if v < 9 then
            if v < 7 then
              (0, 3, 1, 2, 4, 5)
            else
              if v < 8 then
                (0, 3, 1, 4, 2, 5)
              else
                (0, 3, 1, 5, 2, 4)
          else
            if v < 11 then
              if v < 10 then
                (0, 4, 1, 2, 3, 5)
              else
                (0, 4, 1, 3, 2, 5)
            else
              if v < 12 then
                (0, 4, 1, 5, 2, 3)
              else
                (0, 5, 1, 2, 3, 4)
      else
        if v < 19 then
          if v < 16 then
            if v < 14 then
              (0, 5, 1, 3, 2, 4)
            else
              if v < 15 then
                (0, 5, 1, 4, 2, 3)
              else
                (0, 1, 2, 3, 4, 6)
          else
            if v < 17 then
              (0, 1, 2, 4, 3, 6)
            else
              if v < 18 then
                (0, 1, 2, 6, 3, 4)
              else
                (0, 2, 1, 3, 4, 6)
        else
          if v < 22 then
            if v < 20 then
              (0, 2, 1, 4, 3, 6)
            else
              if v < 21 then
                (0, 2, 1, 6, 3, 4)
              else
                (0, 3, 1, 2, 4, 6)
          else
            if v < 24 then
              if v < 23 then
                (0, 3, 1, 4, 2, 6)
              else
                (0, 3, 1, 6, 2, 4)
            else
              if v < 25 then
                (0, 4, 1, 2, 3, 6)
              else
                (0, 4, 1, 3, 2, 6)
    else
      if v < 39 then
        if v < 32 then
          if v < 29 then
            if v < 27 then
              (0, 4, 1, 6, 2, 3)
            else
              if v < 28 then
                (0, 6, 1, 2, 3, 4)
              else
                (0, 6, 1, 3, 2, 4)
          else
            if v < 30 then
              (0, 6, 1, 4, 2, 3)
            else
              if v < 31 then
                (0, 1, 2, 3, 5, 6)
              else
                (0, 1, 2, 5, 3, 6)
        else
          if v < 35 then
            if v < 33 then
              (0, 1, 2, 6, 3, 5)
            else
              if v < 34 then
                (0, 2, 1, 3, 5, 6)
              else
                (0, 2, 1, 5, 3, 6)
          else
            if v < 37 then
              if v < 36 then
                (0, 2, 1, 6, 3, 5)
              else
                (0, 3, 1, 2, 5, 6)
            else
              if v < 38 then
                (0, 3, 1, 5, 2, 6)
              else
                (0, 3, 1, 6, 2, 5)
      else
        if v < 45 then
          if v < 42 then
            if v < 40 then
              (0, 5, 1, 2, 3, 6)
            else
              if v < 41 then
                (0, 5, 1, 3, 2, 6)
              else
                (0, 5, 1, 6, 2, 3)
          else
            if v < 43 then
              (0, 6, 1, 2, 3, 5)
            else
              if v < 44 then
                (0, 6, 1, 3, 2, 5)
              else
                (0, 6, 1, 5, 2, 3)
        else
          if v < 48 then
            if v < 46 then
              (0, 1, 2, 4, 5, 6)
            else
              if v < 47 then
                (0, 1, 2, 5, 4, 6)
              else
                (0, 1, 2, 6, 4, 5)
          else
            if v < 50 then
              if v < 49 then
                (0, 2, 1, 4, 5, 6)
              else
                (0, 2, 1, 5, 4, 6)
            else
              if v < 51 then
                (0, 2, 1, 6, 4, 5)
              else
                (0, 4, 1, 2, 5, 6)
  else
    if v < 78 then
      if v < 65 then
        if v < 58 then
          if v < 55 then
            if v < 53 then
              (0, 4, 1, 5, 2, 6)
            else
              if v < 54 then
                (0, 4, 1, 6, 2, 5)
              else
                (0, 5, 1, 2, 4, 6)
          else
            if v < 56 then
              (0, 5, 1, 4, 2, 6)
            else
              if v < 57 then
                (0, 5, 1, 6, 2, 4)
              else
                (0, 6, 1, 2, 4, 5)
        else
          if v < 61 then
            if v < 59 then
              (0, 6, 1, 4, 2, 5)
            else
              if v < 60 then
                (0, 6, 1, 5, 2, 4)
              else
                (0, 1, 3, 4, 5, 6)
          else
            if v < 63 then
              if v < 62 then
                (0, 1, 3, 5, 4, 6)
              else
                (0, 1, 3, 6, 4, 5)
            else
              if v < 64 then
                (0, 3, 1, 4, 5, 6)
              else
                (0, 3, 1, 5, 4, 6)
      else
        if v < 71 then
          if v < 68 then
            if v < 66 then
              (0, 3, 1, 6, 4, 5)
            else
              if v < 67 then
                (0, 4, 1, 3, 5, 6)
              else
                (0, 4, 1, 5, 3, 6)
          else
            if v < 69 then
              (0, 4, 1, 6, 3, 5)
            else
              if v < 70 then
                (0, 5, 1, 3, 4, 6)
              else
                (0, 5, 1, 4, 3, 6)
        else
          if v < 74 then
            if v < 72 then
              (0, 5, 1, 6, 3, 4)
            else
              if v < 73 then
                (0, 6, 1, 3, 4, 5)
              else
                (0, 6, 1, 4, 3, 5)
          else
            if v < 76 then
              if v < 75 then
                (0, 6, 1, 5, 3, 4)
              else
                (0, 2, 3, 4, 5, 6)
            else
              if v < 77 then
                (0, 2, 3, 5, 4, 6)
              else
                (0, 2, 3, 6, 4, 5)
    else
      if v < 91 then
        if v < 84 then
          if v < 81 then
            if v < 79 then
              (0, 3, 2, 4, 5, 6)
            else
              if v < 80 then
                (0, 3, 2, 5, 4, 6)
              else
                (0, 3, 2, 6, 4, 5)
          else
            if v < 82 then
              (0, 4, 2, 3, 5, 6)
            else
              if v < 83 then
                (0, 4, 2, 5, 3, 6)
              else
                (0, 4, 2, 6, 3, 5)
        else
          if v < 87 then
            if v < 85 then
              (0, 5, 2, 3, 4, 6)
            else
              if v < 86 then
                (0, 5, 2, 4, 3, 6)
              else
                (0, 5, 2, 6, 3, 4)
          else
            if v < 89 then
              if v < 88 then
                (0, 6, 2, 3, 4, 5)
              else
                (0, 6, 2, 4, 3, 5)
            else
              if v < 90 then
                (0, 6, 2, 5, 3, 4)
              else
                (1, 2, 3, 4, 5, 6)
      else
        if v < 98 then
          if v < 94 then
            if v < 92 then
              (1, 2, 3, 5, 4, 6)
            else
              if v < 93 then
                (1, 2, 3, 6, 4, 5)
              else
                (1, 3, 2, 4, 5, 6)
          else
            if v < 96 then
              if v < 95 then
                (1, 3, 2, 5, 4, 6)
              else
                (1, 3, 2, 6, 4, 5)
            else
              if v < 97 then
                (1, 4, 2, 3, 5, 6)
              else
                (1, 4, 2, 5, 3, 6)
        else
          if v < 101 then
            if v < 99 then
              (1, 4, 2, 6, 3, 5)
            else
              if v < 100 then
                (1, 5, 2, 3, 4, 6)
              else
                (1, 5, 2, 4, 3, 6)
          else
            if v < 103 then
              if v < 102 then
                (1, 5, 2, 6, 3, 4)
              else
                (1, 6, 2, 3, 4, 5)
            else
              if v < 104 then
                (1, 6, 2, 4, 3, 5)
              else
                (1, 6, 2, 5, 3, 4)

private def idxLKey (k : Nat) : Nat :=
  if k < 17238 then
    if k < 9125 then
      if k < 5990 then
        if k < 5468 then
          if k < 5405 then
            if k < 5350 then
              0
            else
              if k < 5358 then
                15
              else
                30
          else
            if k < 5406 then
              1
            else
              if k < 5422 then
                16
              else
                45
        else
          if k < 5532 then
            if k < 5470 then
              2
            else
              if k < 5478 then
                31
              else
                46
          else
            if k < 5541 then
              if k < 5533 then
                17
              else
                32
            else
              if k < 5934 then
                47
              else
                60
      else
        if k < 8990 then
          if k < 8934 then
            if k < 6053 then
              61
            else
              if k < 8933 then
                62
              else
                3
          else
            if k < 8942 then
              18
            else
              if k < 8989 then
                33
              else
                4
        else
          if k < 9054 then
            if k < 9006 then
              19
            else
              if k < 9052 then
                48
              else
                5
          else
            if k < 9116 then
              if k < 9062 then
                34
              else
                49
            else
              if k < 9117 then
                20
              else
                35
    else
      if k < 13204 then
        if k < 12974 then
          if k < 10149 then
            if k < 10030 then
              50
            else
              if k < 10086 then
                75
              else
                76
          else
            if k < 12965 then
              77
            else
              if k < 12966 then
                6
              else
                21
        else
          if k < 13102 then
            if k < 13077 then
              36
            else
              if k < 13078 then
                7
              else
                22
          else
            if k < 13142 then
              if k < 13140 then
                63
              else
                8
            else
              if k < 13158 then
                37
              else
                64
      else
        if k < 17053 then
          if k < 13614 then
            if k < 13205 then
              23
            else
              if k < 13221 then
                38
              else
                65
          else
            if k < 13670 then
              78
            else
              if k < 13733 then
                79
              else
                80
        else
          if k < 17109 then
            if k < 17054 then
              9
            else
              if k < 17070 then
                24
              else
                51
          else
            if k < 17134 then
              if k < 17110 then
                10
              else
                25
            else
              if k < 17235 then
                66
              else
                11
  else
    if k < 25300 then
      if k < 21222 then
        if k < 17758 then
          if k < 17301 then
            if k < 17246 then
              52
            else
              if k < 17299 then
                67
              else
                26
          else
            if k < 17309 then
              53
            else
              if k < 17646 then
                68
              else
                81
        else
          if k < 21150 then
            if k < 17821 then
              82
            else
              if k < 21148 then
                83
              else
                12
          else
            if k < 21204 then
              if k < 21158 then
                39
              else
                54
            else
              if k < 21206 then
                13
              else
                40
      else
        if k < 21404 then
          if k < 21278 then
            if k < 21267 then
              69
            else
              if k < 21270 then
                14
              else
                55
          else
            if k < 21395 then
              70
            else
              if k < 21396 then
                41
              else
                56
        else
          if k < 21916 then
            if k < 21734 then
              71
            else
              if k < 21790 then
                84
              else
                85
          else
            if k < 25245 then
              if k < 25244 then
                86
              else
                27
            else
              if k < 25253 then
                42
              else
                57
    else
      if k < 42854 then
        if k < 25427 then
          if k < 25363 then
            if k < 25301 then
              28
            else
              if k < 25317 then
                43
              else
                72
          else
            if k < 25365 then
              29
            else
              if k < 25373 then
                58
              else
                73
        else
          if k < 25829 then
            if k < 25428 then
              44
            else
              if k < 25436 then
                59
              else
                74
          else
            if k < 25948 then
              if k < 25885 then
                87
              else
                88
            else
              if k < 42798 then
                89
              else
                90
      else
        if k < 50589 then
          if k < 46438 then
            if k < 42917 then
              91
            else
              if k < 46382 then
                92
              else
                93
          else
            if k < 50414 then
              if k < 46501 then
                94
              else
                95
            else
              if k < 50526 then
                96
              else
                97
        else
          if k < 54684 then
            if k < 54502 then
              98
            else
              if k < 54558 then
                99
              else
                100
          else
            if k < 58653 then
              if k < 58597 then
                101
              else
                102
            else
              if k < 58716 then
                103
              else
                104

private def idxL (a b c d u w : Nat) : Nat :=
  idxLKey (((((a * 8 + b) * 8 + c) * 8 + d) * 8 + u) * 8 + w)

private def coverEntry (c : Nat) : Bool × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 :=
  if c < 87 then
    if c < 43 then
      if c < 21 then
        if c < 10 then
          if c < 5 then
            if c < 2 then
              if c < 1 then
                (true, 0, 1, 2, 3, 4, 5, 6)
              else
                (true, 0, 1, 2, 4, 3, 5, 6)
            else
              if c < 3 then
                (true, 0, 1, 2, 5, 3, 4, 6)
              else
                if c < 4 then
                  (true, 0, 1, 2, 6, 3, 4, 5)
                else
                  (true, 0, 1, 3, 4, 2, 5, 6)
          else
            if c < 7 then
              if c < 6 then
                (true, 0, 1, 3, 5, 2, 4, 6)
              else
                (true, 0, 1, 3, 6, 2, 4, 5)
            else
              if c < 8 then
                (true, 0, 1, 4, 5, 2, 3, 6)
              else
                if c < 9 then
                  (true, 0, 1, 4, 6, 2, 3, 5)
                else
                  (true, 0, 1, 5, 6, 2, 3, 4)
        else
          if c < 15 then
            if c < 12 then
              if c < 11 then
                (true, 1, 0, 2, 3, 4, 5, 6)
              else
                (true, 1, 0, 2, 4, 3, 5, 6)
            else
              if c < 13 then
                (true, 1, 0, 2, 5, 3, 4, 6)
              else
                if c < 14 then
                  (true, 1, 0, 2, 6, 3, 4, 5)
                else
                  (true, 1, 0, 3, 4, 2, 5, 6)
          else
            if c < 18 then
              if c < 16 then
                (true, 1, 0, 3, 5, 2, 4, 6)
              else
                if c < 17 then
                  (true, 1, 0, 3, 6, 2, 4, 5)
                else
                  (true, 1, 0, 4, 5, 2, 3, 6)
            else
              if c < 19 then
                (true, 1, 0, 4, 6, 2, 3, 5)
              else
                if c < 20 then
                  (true, 1, 0, 5, 6, 2, 3, 4)
                else
                  (true, 2, 0, 1, 3, 4, 5, 6)
      else
        if c < 32 then
          if c < 26 then
            if c < 23 then
              if c < 22 then
                (true, 2, 0, 1, 4, 3, 5, 6)
              else
                (true, 2, 0, 1, 5, 3, 4, 6)
            else
              if c < 24 then
                (true, 2, 0, 1, 6, 3, 4, 5)
              else
                if c < 25 then
                  (true, 2, 0, 3, 4, 1, 5, 6)
                else
                  (true, 2, 0, 3, 5, 1, 4, 6)
          else
            if c < 29 then
              if c < 27 then
                (true, 2, 0, 3, 6, 1, 4, 5)
              else
                if c < 28 then
                  (true, 2, 0, 4, 5, 1, 3, 6)
                else
                  (true, 2, 0, 4, 6, 1, 3, 5)
            else
              if c < 30 then
                (true, 2, 0, 5, 6, 1, 3, 4)
              else
                if c < 31 then
                  (true, 3, 0, 1, 2, 4, 5, 6)
                else
                  (true, 3, 0, 1, 4, 2, 5, 6)
        else
          if c < 37 then
            if c < 34 then
              if c < 33 then
                (true, 3, 0, 1, 5, 2, 4, 6)
              else
                (true, 3, 0, 1, 6, 2, 4, 5)
            else
              if c < 35 then
                (true, 3, 0, 2, 4, 1, 5, 6)
              else
                if c < 36 then
                  (true, 3, 0, 2, 5, 1, 4, 6)
                else
                  (true, 3, 0, 2, 6, 1, 4, 5)
          else
            if c < 40 then
              if c < 38 then
                (true, 3, 0, 4, 5, 1, 2, 6)
              else
                if c < 39 then
                  (true, 3, 0, 4, 6, 1, 2, 5)
                else
                  (true, 3, 0, 5, 6, 1, 2, 4)
            else
              if c < 41 then
                (true, 4, 0, 1, 2, 3, 5, 6)
              else
                if c < 42 then
                  (true, 4, 0, 1, 3, 2, 5, 6)
                else
                  (true, 4, 0, 1, 5, 2, 3, 6)
    else
      if c < 65 then
        if c < 54 then
          if c < 48 then
            if c < 45 then
              if c < 44 then
                (true, 4, 0, 1, 6, 2, 3, 5)
              else
                (true, 4, 0, 2, 3, 1, 5, 6)
            else
              if c < 46 then
                (true, 4, 0, 2, 5, 1, 3, 6)
              else
                if c < 47 then
                  (true, 4, 0, 2, 6, 1, 3, 5)
                else
                  (true, 4, 0, 3, 5, 1, 2, 6)
          else
            if c < 51 then
              if c < 49 then
                (true, 4, 0, 3, 6, 1, 2, 5)
              else
                if c < 50 then
                  (true, 4, 0, 5, 6, 1, 2, 3)
                else
                  (true, 5, 0, 1, 2, 3, 4, 6)
            else
              if c < 52 then
                (true, 5, 0, 1, 3, 2, 4, 6)
              else
                if c < 53 then
                  (true, 5, 0, 1, 4, 2, 3, 6)
                else
                  (true, 5, 0, 1, 6, 2, 3, 4)
        else
          if c < 59 then
            if c < 56 then
              if c < 55 then
                (true, 5, 0, 2, 3, 1, 4, 6)
              else
                (true, 5, 0, 2, 4, 1, 3, 6)
            else
              if c < 57 then
                (true, 5, 0, 2, 6, 1, 3, 4)
              else
                if c < 58 then
                  (true, 5, 0, 3, 4, 1, 2, 6)
                else
                  (true, 5, 0, 3, 6, 1, 2, 4)
          else
            if c < 62 then
              if c < 60 then
                (true, 5, 0, 4, 6, 1, 2, 3)
              else
                if c < 61 then
                  (true, 6, 0, 1, 2, 3, 4, 5)
                else
                  (true, 6, 0, 1, 3, 2, 4, 5)
            else
              if c < 63 then
                (true, 6, 0, 1, 4, 2, 3, 5)
              else
                if c < 64 then
                  (true, 6, 0, 1, 5, 2, 3, 4)
                else
                  (true, 6, 0, 2, 3, 1, 4, 5)
      else
        if c < 76 then
          if c < 70 then
            if c < 67 then
              if c < 66 then
                (true, 6, 0, 2, 4, 1, 3, 5)
              else
                (true, 6, 0, 2, 5, 1, 3, 4)
            else
              if c < 68 then
                (true, 6, 0, 3, 4, 1, 2, 5)
              else
                if c < 69 then
                  (true, 6, 0, 3, 5, 1, 2, 4)
                else
                  (true, 6, 0, 4, 5, 1, 2, 3)
          else
            if c < 73 then
              if c < 71 then
                (false, 0, 1, 2, 3, 4, 5, 6)
              else
                if c < 72 then
                  (false, 0, 1, 2, 4, 3, 5, 6)
                else
                  (false, 0, 1, 2, 5, 3, 4, 6)
            else
              if c < 74 then
                (false, 0, 1, 2, 6, 3, 4, 5)
              else
                if c < 75 then
                  (false, 0, 1, 3, 4, 2, 5, 6)
                else
                  (false, 0, 1, 3, 5, 2, 4, 6)
        else
          if c < 81 then
            if c < 78 then
              if c < 77 then
                (false, 0, 1, 3, 6, 2, 4, 5)
              else
                (false, 0, 1, 4, 5, 2, 3, 6)
            else
              if c < 79 then
                (false, 0, 1, 4, 6, 2, 3, 5)
              else
                if c < 80 then
                  (false, 0, 1, 5, 6, 2, 3, 4)
                else
                  (false, 0, 2, 1, 3, 4, 5, 6)
          else
            if c < 84 then
              if c < 82 then
                (false, 0, 2, 1, 4, 3, 5, 6)
              else
                if c < 83 then
                  (false, 0, 2, 1, 5, 3, 4, 6)
                else
                  (false, 0, 2, 1, 6, 3, 4, 5)
            else
              if c < 85 then
                (false, 0, 2, 3, 4, 1, 5, 6)
              else
                if c < 86 then
                  (false, 0, 2, 3, 5, 1, 4, 6)
                else
                  (false, 0, 2, 3, 6, 1, 4, 5)
  else
    if c < 131 then
      if c < 109 then
        if c < 98 then
          if c < 92 then
            if c < 89 then
              if c < 88 then
                (false, 0, 2, 4, 5, 1, 3, 6)
              else
                (false, 0, 2, 4, 6, 1, 3, 5)
            else
              if c < 90 then
                (false, 0, 2, 5, 6, 1, 3, 4)
              else
                if c < 91 then
                  (false, 0, 3, 1, 2, 4, 5, 6)
                else
                  (false, 0, 3, 1, 4, 2, 5, 6)
          else
            if c < 95 then
              if c < 93 then
                (false, 0, 3, 1, 5, 2, 4, 6)
              else
                if c < 94 then
                  (false, 0, 3, 1, 6, 2, 4, 5)
                else
                  (false, 0, 3, 2, 4, 1, 5, 6)
            else
              if c < 96 then
                (false, 0, 3, 2, 5, 1, 4, 6)
              else
                if c < 97 then
                  (false, 0, 3, 2, 6, 1, 4, 5)
                else
                  (false, 0, 3, 4, 5, 1, 2, 6)
        else
          if c < 103 then
            if c < 100 then
              if c < 99 then
                (false, 0, 3, 4, 6, 1, 2, 5)
              else
                (false, 0, 3, 5, 6, 1, 2, 4)
            else
              if c < 101 then
                (false, 0, 4, 1, 2, 3, 5, 6)
              else
                if c < 102 then
                  (false, 0, 4, 1, 3, 2, 5, 6)
                else
                  (false, 0, 4, 1, 5, 2, 3, 6)
          else
            if c < 106 then
              if c < 104 then
                (false, 0, 4, 1, 6, 2, 3, 5)
              else
                if c < 105 then
                  (false, 0, 4, 2, 3, 1, 5, 6)
                else
                  (false, 0, 4, 2, 5, 1, 3, 6)
            else
              if c < 107 then
                (false, 0, 4, 2, 6, 1, 3, 5)
              else
                if c < 108 then
                  (false, 0, 4, 3, 5, 1, 2, 6)
                else
                  (false, 0, 4, 3, 6, 1, 2, 5)
      else
        if c < 120 then
          if c < 114 then
            if c < 111 then
              if c < 110 then
                (false, 0, 4, 5, 6, 1, 2, 3)
              else
                (false, 0, 5, 1, 2, 3, 4, 6)
            else
              if c < 112 then
                (false, 0, 5, 1, 3, 2, 4, 6)
              else
                if c < 113 then
                  (false, 0, 5, 1, 4, 2, 3, 6)
                else
                  (false, 0, 5, 1, 6, 2, 3, 4)
          else
            if c < 117 then
              if c < 115 then
                (false, 0, 5, 2, 3, 1, 4, 6)
              else
                if c < 116 then
                  (false, 0, 5, 2, 4, 1, 3, 6)
                else
                  (false, 0, 5, 2, 6, 1, 3, 4)
            else
              if c < 118 then
                (false, 0, 5, 3, 4, 1, 2, 6)
              else
                if c < 119 then
                  (false, 0, 5, 3, 6, 1, 2, 4)
                else
                  (false, 0, 5, 4, 6, 1, 2, 3)
        else
          if c < 125 then
            if c < 122 then
              if c < 121 then
                (false, 0, 6, 1, 2, 3, 4, 5)
              else
                (false, 0, 6, 1, 3, 2, 4, 5)
            else
              if c < 123 then
                (false, 0, 6, 1, 4, 2, 3, 5)
              else
                if c < 124 then
                  (false, 0, 6, 1, 5, 2, 3, 4)
                else
                  (false, 0, 6, 2, 3, 1, 4, 5)
          else
            if c < 128 then
              if c < 126 then
                (false, 0, 6, 2, 4, 1, 3, 5)
              else
                if c < 127 then
                  (false, 0, 6, 2, 5, 1, 3, 4)
                else
                  (false, 0, 6, 3, 4, 1, 2, 5)
            else
              if c < 129 then
                (false, 0, 6, 3, 5, 1, 2, 4)
              else
                if c < 130 then
                  (false, 0, 6, 4, 5, 1, 2, 3)
                else
                  (false, 1, 2, 3, 4, 0, 5, 6)
    else
      if c < 153 then
        if c < 142 then
          if c < 136 then
            if c < 133 then
              if c < 132 then
                (false, 1, 2, 3, 5, 0, 4, 6)
              else
                (false, 1, 2, 3, 6, 0, 4, 5)
            else
              if c < 134 then
                (false, 1, 2, 4, 5, 0, 3, 6)
              else
                if c < 135 then
                  (false, 1, 2, 4, 6, 0, 3, 5)
                else
                  (false, 1, 2, 5, 6, 0, 3, 4)
          else
            if c < 139 then
              if c < 137 then
                (false, 1, 3, 2, 4, 0, 5, 6)
              else
                if c < 138 then
                  (false, 1, 3, 2, 5, 0, 4, 6)
                else
                  (false, 1, 3, 2, 6, 0, 4, 5)
            else
              if c < 140 then
                (false, 1, 3, 4, 5, 0, 2, 6)
              else
                if c < 141 then
                  (false, 1, 3, 4, 6, 0, 2, 5)
                else
                  (false, 1, 3, 5, 6, 0, 2, 4)
        else
          if c < 147 then
            if c < 144 then
              if c < 143 then
                (false, 1, 4, 2, 3, 0, 5, 6)
              else
                (false, 1, 4, 2, 5, 0, 3, 6)
            else
              if c < 145 then
                (false, 1, 4, 2, 6, 0, 3, 5)
              else
                if c < 146 then
                  (false, 1, 4, 3, 5, 0, 2, 6)
                else
                  (false, 1, 4, 3, 6, 0, 2, 5)
          else
            if c < 150 then
              if c < 148 then
                (false, 1, 4, 5, 6, 0, 2, 3)
              else
                if c < 149 then
                  (false, 1, 5, 2, 3, 0, 4, 6)
                else
                  (false, 1, 5, 2, 4, 0, 3, 6)
            else
              if c < 151 then
                (false, 1, 5, 2, 6, 0, 3, 4)
              else
                if c < 152 then
                  (false, 1, 5, 3, 4, 0, 2, 6)
                else
                  (false, 1, 5, 3, 6, 0, 2, 4)
      else
        if c < 164 then
          if c < 158 then
            if c < 155 then
              if c < 154 then
                (false, 1, 5, 4, 6, 0, 2, 3)
              else
                (false, 1, 6, 2, 3, 0, 4, 5)
            else
              if c < 156 then
                (false, 1, 6, 2, 4, 0, 3, 5)
              else
                if c < 157 then
                  (false, 1, 6, 2, 5, 0, 3, 4)
                else
                  (false, 1, 6, 3, 4, 0, 2, 5)
          else
            if c < 161 then
              if c < 159 then
                (false, 1, 6, 3, 5, 0, 2, 4)
              else
                if c < 160 then
                  (false, 1, 6, 4, 5, 0, 2, 3)
                else
                  (false, 2, 3, 4, 5, 0, 1, 6)
            else
              if c < 162 then
                (false, 2, 3, 4, 6, 0, 1, 5)
              else
                if c < 163 then
                  (false, 2, 3, 5, 6, 0, 1, 4)
                else
                  (false, 2, 4, 3, 5, 0, 1, 6)
        else
          if c < 169 then
            if c < 166 then
              if c < 165 then
                (false, 2, 4, 3, 6, 0, 1, 5)
              else
                (false, 2, 4, 5, 6, 0, 1, 3)
            else
              if c < 167 then
                (false, 2, 5, 3, 4, 0, 1, 6)
              else
                if c < 168 then
                  (false, 2, 5, 3, 6, 0, 1, 4)
                else
                  (false, 2, 5, 4, 6, 0, 1, 3)
          else
            if c < 172 then
              if c < 170 then
                (false, 2, 6, 3, 4, 0, 1, 5)
              else
                if c < 171 then
                  (false, 2, 6, 3, 5, 0, 1, 4)
                else
                  (false, 2, 6, 4, 5, 0, 1, 3)
            else
              if c < 173 then
                (false, 3, 4, 5, 6, 0, 1, 2)
              else
                if c < 174 then
                  (false, 3, 5, 4, 6, 0, 1, 2)
                else
                  (false, 3, 6, 4, 5, 0, 1, 2)

private def chunkMeta (idx : Nat) : Nat × Nat :=
  if idx < 91 then
    if idx < 45 then
      if idx < 22 then
        if idx < 11 then
          if idx < 5 then
            if idx < 2 then
              if idx < 1 then
                (0x3ffffff, 0x7fff)
              else
                (0x3ffffff, 0x2007fff)
            else
              if idx < 3 then
                (0x1ffffff, 0x1007fff)
              else
                if idx < 4 then
                  (0xffffff, 0x807fff)
                else
                  (0x107fffff, 0x407fff)
          else
            if idx < 8 then
              if idx < 6 then
                (0x907fffff, 0x10407fff)
              else
                if idx < 7 then
                  (0x493ffffff, 0x90407fff)
                else
                  (0x493ffffff, 0x92407fff)
            else
              if idx < 9 then
                (0x491ffffff, 0x490407fff)
              else
                if idx < 10 then
                  (0x91ffffff, 0x91407fff)
                else
                  (0xb0ffffff, 0x90c07fff)
        else
          if idx < 16 then
            if idx < 13 then
              if idx < 12 then
                (0x1b0ffffff, 0xb0c07fff)
              else
                (0x1b1ffffff, 0x1b0c07fff)
            else
              if idx < 14 then
                (0x1b1ffffff, 0x1b1c07fff)
              else
                if idx < 15 then
                  (0x3fffff, 0x207fff)
                else
                  (0x5fffff, 0x107fff)
          else
            if idx < 19 then
              if idx < 17 then
                (0x45fffff, 0x507fff)
              else
                if idx < 18 then
                  (0x845fffff, 0x4507fff)
                else
                  (0x945fffff, 0x84507fff)
            else
              if idx < 20 then
                (0x947fffff, 0x94507fff)
              else
                if idx < 21 then
                  (0x94ffffff, 0x94707fff)
                else
                  (0x9cffffff, 0x94f07fff)
      else
        if idx < 33 then
          if idx < 27 then
            if idx < 24 then
              if idx < 23 then
                (0x19cffffff, 0x9cf07fff)
              else
                (0x1bcffffff, 0x19cf07fff)
            else
              if idx < 25 then
                (0x1bdffffff, 0x1bcf07fff)
              else
                if idx < 26 then
                  (0x1bdffffff, 0x1bdf07fff)
                else
                  (0x20fffff, 0x87fff)
          else
            if idx < 30 then
              if idx < 28 then
                (0x827fffff, 0x2087fff)
              else
                if idx < 29 then
                  (0x827fffff, 0x2287fff)
                else
                  (0x825fffff, 0x82087fff)
            else
              if idx < 31 then
                (0x25fffff, 0x2487fff)
              else
                if idx < 32 then
                  (0x61fffff, 0x2187fff)
                else
                  (0x307ffffff, 0x6187fff)
        else
          if idx < 39 then
            if idx < 36 then
              if idx < 34 then
                (0x307ffffff, 0x6587fff)
              else
                if idx < 35 then
                  (0x307bfffff, 0x206187fff)
                else
                  (0x107bfffff, 0x106187fff)
            else
              if idx < 37 then
                (0x7bfffff, 0x7187fff)
              else
                if idx < 38 then
                  (0x6bfffff, 0x6987fff)
                else
                  (0xe3fffff, 0x6387fff)
          else
            if idx < 42 then
              if idx < 40 then
                (0x8effffff, 0xe387fff)
              else
                if idx < 41 then
                  (0x8effffff, 0xeb87fff)
                else
                  (0x8e7fffff, 0x8e387fff)
            else
              if idx < 43 then
                (0x1e7fffff, 0xe787fff)
              else
                if idx < 44 then
                  (0x1effffff, 0x1e787fff)
                else
                  (0x3effffff, 0x1ef87fff)
    else
      if idx < 68 then
        if idx < 56 then
          if idx < 50 then
            if idx < 47 then
              if idx < 46 then
                (0x3fffffff, 0x3ef87fff)
              else
                (0x7fffffff, 0x3ff87fff)
            else
              if idx < 48 then
                (0xffffffff, 0x7ff87fff)
              else
                if idx < 49 then
                  (0xffffffff, 0xfff87fff)
                else
                  (0x27ffff, 0x47fff)
          else
            if idx < 53 then
              if idx < 51 then
                (0xa7ffff, 0x247fff)
              else
                if idx < 52 then
                  (0x1a7ffff, 0xa47fff)
                else
                  (0x9a7ffff, 0x1a47fff)
            else
              if idx < 54 then
                (0x29a7ffff, 0x9a47fff)
              else
                if idx < 55 then
                  (0x69a7ffff, 0x29a47fff)
                else
                  (0x69afffff, 0x69a47fff)
        else
          if idx < 62 then
            if idx < 59 then
              if idx < 57 then
                (0x6bafffff, 0x69ac7fff)
              else
                if idx < 58 then
                  (0x6bbfffff, 0x6bac7fff)
                else
                  (0x6bbfffff, 0x6bbc7fff)
            else
              if idx < 60 then
                (0x13ffff, 0x27fff)
              else
                if idx < 61 then
                  (0x53ffff, 0x127fff)
                else
                  (0x453ffff, 0x527fff)
          else
            if idx < 65 then
              if idx < 63 then
                (0x1453ffff, 0x4527fff)
              else
                if idx < 64 then
                  (0x6555fffff, 0x14527fff)
                else
                  (0x6555fffff, 0x145a7fff)
            else
              if idx < 66 then
                (0x65557ffff, 0x414527fff)
              else
                if idx < 67 then
                  (0x25557ffff, 0x214527fff)
                else
                  (0x5557ffff, 0x54527fff)
      else
        if idx < 79 then
          if idx < 73 then
            if idx < 70 then
              if idx < 69 then
                (0x1557ffff, 0x15527fff)
              else
                (0x1477ffff, 0x14567fff)
            else
              if idx < 71 then
                (0x14f7ffff, 0x14767fff)
              else
                if idx < 72 then
                  (0x1cf7ffff, 0x14f67fff)
                else
                  (0x3cf7ffff, 0x1cf67fff)
          else
            if idx < 76 then
              if idx < 74 then
                (0x3cffffff, 0x3cf67fff)
              else
                if idx < 75 then
                  (0x3effffff, 0x3cfe7fff)
                else
                  (0x3fffffff, 0x3efe7fff)
            else
              if idx < 77 then
                (0x3fffffff, 0x3ffe7fff)
              else
                if idx < 78 then
                  (0x9ffff, 0x17fff)
                else
                  (0x209ffff, 0x97fff)
        else
          if idx < 85 then
            if idx < 82 then
              if idx < 80 then
                (0x1b2dfffff, 0x2097fff)
              else
                if idx < 81 then
                  (0x1b2dfffff, 0x2197fff)
                else
                  (0x1b2cfffff, 0x102097fff)
            else
              if idx < 83 then
                (0xb2cfffff, 0x22097fff)
              else
                if idx < 84 then
                  (0x92cfffff, 0x2897fff)
                else
                  (0x924fffff, 0x20d7fff)
          else
            if idx < 88 then
              if idx < 86 then
                (0x924bffff, 0x82097fff)
              else
                if idx < 87 then
                  (0x124bffff, 0x12097fff)
                else
                  (0x24bffff, 0x2497fff)
            else
              if idx < 89 then
                (0x21bffff, 0x20b7fff)
              else
                if idx < 90 then
                  (0x61bffff, 0x21b7fff)
                else
                  (0x61fffff, 0x61b7fff)
  else
    if idx < 137 then
      if idx < 114 then
        if idx < 102 then
          if idx < 96 then
            if idx < 93 then
              if idx < 92 then
                (0x63fffff, 0x61f7fff)
              else
                (0xe3fffff, 0x63f7fff)
            else
              if idx < 94 then
                (0x9effffff, 0xe3f7fff)
              else
                if idx < 95 then
                  (0x9effffff, 0xebf7fff)
                else
                  (0x9e7fffff, 0x8e3f7fff)
          else
            if idx < 99 then
              if idx < 97 then
                (0x1e7fffff, 0x1e3f7fff)
              else
                if idx < 98 then
                  (0xeffffff, 0xe7f7fff)
                else
                  (0xfffffff, 0xeff7fff)
            else
              if idx < 100 then
                (0x1fffffff, 0xfff7fff)
              else
                if idx < 101 then
                  (0x3fffffff, 0x1fff7fff)
                else
                  (0x7fffffff, 0x3fff7fff)
        else
          if idx < 108 then
            if idx < 105 then
              if idx < 103 then
                (0x7fffffff, 0x7fff7fff)
              else
                if idx < 104 then
                  (0xeffffff, 0xffff)
                else
                  (0xeffffff, 0x80ffff)
            else
              if idx < 106 then
                (0xe7fffff, 0x40ffff)
              else
                if idx < 107 then
                  (0xe3fffff, 0x800ffff)
                else
                  (0x63fffff, 0x20ffff)
          else
            if idx < 111 then
              if idx < 109 then
                (0x61fffff, 0x4ffff)
              else
                if idx < 110 then
                  (0x61bffff, 0x400ffff)
                else
                  (0x21bffff, 0x10ffff)
            else
              if idx < 112 then
                (0x24bffff, 0x2ffff)
              else
                if idx < 113 then
                  (0x124bffff, 0x42ffff)
                else
                  (0x924bffff, 0x1042ffff)
      else
        if idx < 125 then
          if idx < 119 then
            if idx < 116 then
              if idx < 115 then
                (0x924fffff, 0x9042ffff)
              else
                (0x92cfffff, 0x9046ffff)
            else
              if idx < 117 then
                (0xb2cfffff, 0x90c6ffff)
              else
                if idx < 118 then
                  (0x1b2cfffff, 0xb0c6ffff)
                else
                  (0x1b2dfffff, 0x1b0c6ffff)
          else
            if idx < 122 then
              if idx < 120 then
                (0x1b2dfffff, 0x1b0d6ffff)
              else
                if idx < 121 then
                  (0x209ffff, 0x200ffff)
                else
                  (0x9ffff, 0x8ffff)
            else
              if idx < 123 then
                (0x1457ffff, 0x1ffff)
              else
                if idx < 124 then
                  (0x1457ffff, 0x5ffff)
                else
                  (0x1453ffff, 0x1001ffff)
        else
          if idx < 131 then
            if idx < 128 then
              if idx < 126 then
                (0x453ffff, 0x401ffff)
              else
                if idx < 127 then
                  (0x53ffff, 0x41ffff)
                else
                  (0x13ffff, 0x11ffff)
            else
              if idx < 129 then
                (0x69afffff, 0x3ffff)
              else
                if idx < 130 then
                  (0x69afffff, 0xbffff)
                else
                  (0x69a7ffff, 0x4003ffff)
          else
            if idx < 134 then
              if idx < 132 then
                (0x29a7ffff, 0x2003ffff)
              else
                if idx < 133 then
                  (0x9a7ffff, 0x803ffff)
                else
                  (0x1a7ffff, 0x103ffff)
            else
              if idx < 135 then
                (0xa7ffff, 0x83ffff)
              else
                if idx < 136 then
                  (0x27ffff, 0x23ffff)
                else
                  (0xe7fffff, 0x7ffff)
    else
      if idx < 160 then
        if idx < 148 then
          if idx < 142 then
            if idx < 139 then
              if idx < 138 then
                (0x8e7fffff, 0x47ffff)
              else
                (0x8effffff, 0x8047ffff)
            else
              if idx < 140 then
                (0x8effffff, 0x80c7ffff)
              else
                if idx < 141 then
                  (0xe3fffff, 0x807ffff)
                else
                  (0x63fffff, 0x27ffff)
          else
            if idx < 145 then
              if idx < 143 then
                (0x61fffff, 0x407ffff)
              else
                if idx < 144 then
                  (0x25fffff, 0x17ffff)
                else
                  (0x825fffff, 0x57ffff)
            else
              if idx < 146 then
                (0x827fffff, 0x8057ffff)
              else
                if idx < 147 then
                  (0x82ffffff, 0x8077ffff)
                else
                  (0x182ffffff, 0x80f7ffff)
        else
          if idx < 154 then
            if idx < 151 then
              if idx < 149 then
                (0x183ffffff, 0x180f7ffff)
              else
                if idx < 150 then
                  (0x183ffffff, 0x181f7ffff)
                else
                  (0x20fffff, 0x207ffff)
            else
              if idx < 152 then
                (0x1fffff, 0xfffff)
              else
                if idx < 153 then
                  (0x3fffff, 0x1fffff)
                else
                  (0x1b1ffffff, 0x3fffff)
          else
            if idx < 157 then
              if idx < 155 then
                (0x5b1ffffff, 0x13fffff)
              else
                if idx < 156 then
                  (0x5b3ffffff, 0x4013fffff)
                else
                  (0x5b3ffffff, 0x4033fffff)
            else
              if idx < 158 then
                (0x1b0ffffff, 0x1003fffff)
              else
                if idx < 159 then
                  (0xb0ffffff, 0x203fffff)
                else
                  (0x91ffffff, 0xbfffff)
      else
        if idx < 171 then
          if idx < 165 then
            if idx < 162 then
              if idx < 161 then
                (0x491ffffff, 0x1bfffff)
              else
                (0x493ffffff, 0x401bfffff)
            else
              if idx < 163 then
                (0x493ffffff, 0x403bfffff)
              else
                if idx < 164 then
                  (0x907fffff, 0x803fffff)
                else
                  (0x107fffff, 0x103fffff)
          else
            if idx < 168 then
              if idx < 166 then
                (0xffffff, 0x7fffff)
              else
                if idx < 167 then
                  (0x647ffffff, 0xffffff)
                else
                  (0x647ffffff, 0x4ffffff)
            else
              if idx < 169 then
                (0x647ffffff, 0x2ffffff)
              else
                if idx < 170 then
                  (0x64fffffff, 0x6ffffff)
                else
                  (0x64fffffff, 0xeffffff)
        else
          if idx < 177 then
            if idx < 174 then
              if idx < 172 then
                (0x641ffffff, 0x400ffffff)
              else
                if idx < 173 then
                  (0x241ffffff, 0x200ffffff)
                else
                  (0x41ffffff, 0x40ffffff)
            else
              if idx < 175 then
                (0xfffffff, 0x1ffffff)
              else
                if idx < 176 then
                  (0xfffffff, 0x9ffffff)
                else
                  (0x7ffffff, 0x5ffffff)
          else
            if idx < 180 then
              if idx < 178 then
                (0x7ffffff, 0x3ffffff)
              else
                if idx < 179 then
                  (0xfffffff, 0x7ffffff)
                else
                  (0x1fffffff, 0xfffffff)
            else
              if idx < 181 then
                (0x3fffffff, 0x1fffffff)
              else
                if idx < 182 then
                  (0x7fffffff, 0x3fffffff)
                else
                  (0x7fffffff, 0x7fffffff)

private def checkTTable : Bool :=
  (List.finRange 7).all fun i =>
  (List.finRange 7).all fun j => !(i < j) ||
  (List.finRange 7).all fun k => !(j < k) ||
    (decide (idxT i.val j.val k.val < 35) &&
     decide (tEntry (idxT i.val j.val k.val) = (i, j, k)))

private theorem checkTTable_ok : checkTTable = true := by decide +kernel

private theorem tTable_inv {i j k : Fin 7} (hij : i < j) (hjk : j < k) :
    idxT i.val j.val k.val < 35 ∧ tEntry (idxT i.val j.val k.val) = (i, j, k) := by
  have h1 := List.all_eq_true.mp checkTTable_ok i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rw [decide_eq_true hij, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 k (List.mem_finRange k)
  rw [decide_eq_true hjk, Bool.not_true, Bool.false_or] at h3
  simpa using h3

private def checkLTable : Bool :=
  (List.finRange 7).all fun a =>
  (List.finRange 7).all fun b => !(a < b) ||
  (List.finRange 7).all fun c => !(a < c) ||
  (List.finRange 7).all fun d => !(c < d) ||
  (List.finRange 7).all fun u => !(c < u) ||
  (List.finRange 7).all fun w => !(u < w) ||
    !(b != c && b != d && b != u && b != w && d != u && d != w) ||
    (decide (idxL a.val b.val c.val d.val u.val w.val < 105) &&
     decide (lEntry (idxL a.val b.val c.val d.val u.val w.val) = (a, b, c, d, u, w)))

private theorem checkLTable_ok : checkLTable = true := by decide +kernel

private theorem lTable_inv {a b c d u w : Fin 7}
    (hab : a < b) (hac : a < c) (hcd : c < d) (hcu : c < u) (huw : u < w)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbu : b ≠ u) (hbw : b ≠ w) (hdu : d ≠ u) (hdw : d ≠ w) :
    idxL a.val b.val c.val d.val u.val w.val < 105 ∧
    lEntry (idxL a.val b.val c.val d.val u.val w.val) = (a, b, c, d, u, w) := by
  have h1 := List.all_eq_true.mp checkLTable_ok a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
  rw [decide_eq_true hab, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
  rw [decide_eq_true hac, Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 d (List.mem_finRange d)
  rw [decide_eq_true hcd, Bool.not_true, Bool.false_or] at h4
  have h5 := List.all_eq_true.mp h4 u (List.mem_finRange u)
  rw [decide_eq_true hcu, Bool.not_true, Bool.false_or] at h5
  have h6 := List.all_eq_true.mp h5 w (List.mem_finRange w)
  rw [decide_eq_true huw, Bool.not_true, Bool.false_or] at h6
  simpa [hbc, hbd, hbu, hbw, hdu, hdw] using h6

private def varVal (q : Fin 7 → ℚ × ℚ) (v : Nat) : Bool :=
  if v < 35 then
    let e := tEntry v
    decide (0 < D q e.1 e.2.1 e.2.2)
  else
    let e := lEntry (v - 35)
    decide (0 < L q e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2)

private def sortPair (x y : Nat) (pol : Bool) : Nat × Nat × Bool :=
  if y < x then (y, x, !pol) else (x, y, pol)

private def sort3 (x y z : Nat) : Nat × Nat × Nat × Bool :=
  let (x1, y1, p1) := sortPair x y true
  let (y2, z2, p2) := if z < y1 then (z, y1, !p1) else (y1, z, p1)
  let (x3, y3, p3) := if y2 < x1 then (y2, x1, !p2) else (x1, y2, p2)
  (x3, y3, z2, p3)

private def litT (x y z : Nat) : Nat × Bool :=
  let (a, b, c, pol) := sort3 x y z
  (idxT a b c, pol)

private def litL (a b c d u w : Nat) : Nat × Bool :=
  let (a1, b1, p1) := sortPair a b true
  let (c1, d1, p2) := sortPair c d p1
  let (u1, w1, p3) := sortPair u w p2
  let (a2, b2, c2, d2, p4) := if c1 < a1 then (c1, d1, a1, b1, !p3) else (a1, b1, c1, d1, p3)
  let (c3, d3, u3, w3, p5) := if u1 < c2 then (u1, w1, c2, d2, !p4) else (c2, d2, u1, w1, p4)
  let (a4, b4, c4, d4, p6) := if c3 < a2 then (c3, d3, a2, b2, !p5) else (a2, b2, c3, d3, p5)
  (35 + idxL a4 b4 c4 d4 u3 w3, p6)

private def checkLit (km vm : Nat) (vp : Nat × Bool) (want : Bool) : Bool :=
  km.testBit vp.1 && (vm.testBit vp.1 == (vp.2 == want))

private def dist4 (a b c d : Nat) : Bool :=
  a < b && b < c && c < d && d < 7

private def dist5p (p a b c d : Nat) : Bool :=
  p < 7 && a < b && b < c && c < d && d < 7 &&
    p != a && p != b && p != c && p != d

private def dist6 (a b c d u w : Nat) : Bool :=
  a < 7 && b < 7 && c < 7 && d < 7 && u < 7 && w < 7 &&
    a != b && a != c && a != d && a != u && a != w &&
    b != c && b != d && b != u && b != w &&
    c != d && c != u && c != w &&
    d != u && d != w && u != w

private def dist7 (a b c d i j k : Nat) : Bool :=
  dist6 a b c d i j && k < 7 &&
    k != a && k != b && k != c && k != d && k != i && k != j

private def checkProd3 (km vm : Nat)
    (a1 b1 a2 b2 a3 b3 : Nat × Bool) (s1 s2 s3 pol : Bool) : Bool :=
  checkLit km vm a1 s1 && checkLit km vm b1 (if pol then s1 else !s1) &&
  checkLit km vm a2 s2 && checkLit km vm b2 (if pol then s2 else !s2) &&
  checkLit km vm a3 s3 && checkLit km vm b3 (if pol then s3 else !s3)

private def mkCover (c : Nat) : Finset (Finset (Fin 7)) :=
  let (isSing, x0, x1, x2, x3, x4, x5, x6) := coverEntry c
  if isSing then
    {{x0}, {x1, x2, x3}, {x4, x5, x6}}
  else
    {{x0, x1}, {x2, x3}, {x4, x5, x6}}

private def checkCover (km vm : Nat) (c o : Nat) : Bool :=
  if c < 175 then
    let (isSing, x0, x1, x2, x3, x4, x5, x6) := coverEntry c
    if isSing then
      let p := x0.val
      if o == 0 then
        checkLit km vm (litT x1.val x2.val p) true && checkLit km vm (litT x2.val x3.val p) true && checkLit km vm (litT x3.val x1.val p) true &&
        checkLit km vm (litT x4.val x5.val p) true && checkLit km vm (litT x5.val x6.val p) true && checkLit km vm (litT x6.val x4.val p) true
      else if o == 1 then
        checkLit km vm (litT x1.val x2.val p) true && checkLit km vm (litT x2.val x3.val p) true && checkLit km vm (litT x3.val x1.val p) true &&
        checkLit km vm (litT x4.val x6.val p) true && checkLit km vm (litT x6.val x5.val p) true && checkLit km vm (litT x5.val x4.val p) true
      else if o == 2 then
        checkLit km vm (litT x1.val x3.val p) true && checkLit km vm (litT x3.val x2.val p) true && checkLit km vm (litT x2.val x1.val p) true &&
        checkLit km vm (litT x4.val x5.val p) true && checkLit km vm (litT x5.val x6.val p) true && checkLit km vm (litT x6.val x4.val p) true
      else if o == 3 then
        checkLit km vm (litT x1.val x3.val p) true && checkLit km vm (litT x3.val x2.val p) true && checkLit km vm (litT x2.val x1.val p) true &&
        checkLit km vm (litT x4.val x6.val p) true && checkLit km vm (litT x6.val x5.val p) true && checkLit km vm (litT x5.val x4.val p) true
      else false
    else
      let a0 := x0.val
      let b0 := x1.val
      let i0 := x4.val
      let j0 := x5.val
      let k0 := x6.val
      if o == 0 then
        checkLit km vm (litT x2.val x3.val b0) true && checkLit km vm (litT x3.val x2.val a0) true &&
        checkLit km vm (litT a0 b0 x2.val) true && checkLit km vm (litT b0 a0 x3.val) true &&
        checkLit km vm (litL a0 b0 x2.val x3.val i0 j0) true &&
        checkLit km vm (litL a0 b0 x2.val x3.val j0 k0) true &&
        checkLit km vm (litL a0 b0 x2.val x3.val k0 i0) true
      else if o == 1 then
        checkLit km vm (litT x2.val x3.val b0) true && checkLit km vm (litT x3.val x2.val a0) true &&
        checkLit km vm (litT a0 b0 x2.val) true && checkLit km vm (litT b0 a0 x3.val) true &&
        checkLit km vm (litL a0 b0 x2.val x3.val i0 j0) false &&
        checkLit km vm (litL a0 b0 x2.val x3.val j0 k0) false &&
        checkLit km vm (litL a0 b0 x2.val x3.val k0 i0) false
      else if o == 2 then
        checkLit km vm (litT x3.val x2.val b0) true && checkLit km vm (litT x2.val x3.val a0) true &&
        checkLit km vm (litT a0 b0 x3.val) true && checkLit km vm (litT b0 a0 x2.val) true &&
        checkLit km vm (litL a0 b0 x3.val x2.val i0 j0) true &&
        checkLit km vm (litL a0 b0 x3.val x2.val j0 k0) true &&
        checkLit km vm (litL a0 b0 x3.val x2.val k0 i0) true
      else if o == 3 then
        checkLit km vm (litT x3.val x2.val b0) true && checkLit km vm (litT x2.val x3.val a0) true &&
        checkLit km vm (litT a0 b0 x3.val) true && checkLit km vm (litT b0 a0 x2.val) true &&
        checkLit km vm (litL a0 b0 x3.val x2.val i0 j0) false &&
        checkLit km vm (litL a0 b0 x3.val x2.val j0 k0) false &&
        checkLit km vm (litL a0 b0 x3.val x2.val k0 i0) false
      else false
  else
    false

private def checkStream : Nat → Nat → Nat → Nat → Bool × Nat
  | 0, _, _, _ => (false, 0)
  | fuel + 1, stream, km, vm =>
    let tok := stream &&& 0xFFFFFFFFFFFF
    let rest := stream >>> 48
    let kind := tok &&& 7
    if kind == 0 then
      let v := (tok >>> 3) &&& 0xFF
      if v < 140 && !(km.testBit v) then
        let bit := 1 <<< v
        let (ok1, s1) := checkStream fuel rest (km ||| bit) vm
        if ok1 then checkStream fuel s1 (km ||| bit) (vm ||| bit) else (false, 0)
      else (false, 0)
    else if kind == 1 then
      let x1 := (tok >>> 3) &&& 7
      let x2 := (tok >>> 6) &&& 7
      let x3 := (tok >>> 9) &&& 7
      let x4 := (tok >>> 12) &&& 7
      let pol := ((tok >>> 15) &&& 1) == 1
      let ok := dist4 x1 x2 x3 x4 &&
        checkLit km vm (litT x2 x3 x4) pol &&
        checkLit km vm (litT x3 x1 x4) pol &&
        checkLit km vm (litT x1 x2 x4) pol &&
        checkLit km vm (litT x1 x3 x2) pol
      (ok, rest)
    else if kind == 2 then
      let p := (tok >>> 3) &&& 7
      let x1 := (tok >>> 6) &&& 7
      let x2 := (tok >>> 9) &&& 7
      let x3 := (tok >>> 12) &&& 7
      let x4 := (tok >>> 15) &&& 7
      let s1 := ((tok >>> 18) &&& 1) == 1
      let s2 := ((tok >>> 19) &&& 1) == 1
      let s3 := ((tok >>> 20) &&& 1) == 1
      let pol := ((tok >>> 21) &&& 1) == 1
      let ok := dist5p p x1 x2 x3 x4 &&
        checkProd3 km vm
          (litT p x1 x2) (litT p x3 x4)
          (litT p x3 x1) (litT p x2 x4)
          (litT p x1 x4) (litT p x2 x3)
          s1 s2 s3 pol
      (ok, rest)
    else if kind == 3 then
      let a := (tok >>> 3) &&& 7
      let b := (tok >>> 6) &&& 7
      let c := (tok >>> 9) &&& 7
      let d := (tok >>> 12) &&& 7
      let u := (tok >>> 15) &&& 7
      let w := (tok >>> 18) &&& 7
      let s1 := ((tok >>> 21) &&& 1) == 1
      let s2 := ((tok >>> 22) &&& 1) == 1
      let pol := ((tok >>> 23) &&& 1) == 1
      let ok := dist6 a b c d u w &&
        checkLit km vm (litT c d b) s1 &&
        checkLit km vm (litT u w a) (if pol then s1 else !s1) &&
        checkLit km vm (litT d c a) s2 &&
        checkLit km vm (litT u w b) (if pol then s2 else !s2) &&
        checkLit km vm (litL a b c d u w) (!pol)
      (ok, rest)
    else if kind == 4 then
      let a := (tok >>> 3) &&& 7
      let b := (tok >>> 6) &&& 7
      let c := (tok >>> 9) &&& 7
      let d := (tok >>> 12) &&& 7
      let i := (tok >>> 15) &&& 7
      let j := (tok >>> 18) &&& 7
      let k := (tok >>> 21) &&& 7
      let s1 := ((tok >>> 24) &&& 1) == 1
      let s2 := ((tok >>> 25) &&& 1) == 1
      let s3 := ((tok >>> 26) &&& 1) == 1
      let pol := ((tok >>> 27) &&& 1) == 1
      let ok := dist7 a b c d i j k &&
        checkProd3 km vm
          (litT b a i) (litL a b c d j k)
          (litT a b j) (litL a b c d i k)
          (litT b a k) (litL a b c d i j)
          s1 s2 s3 pol
      (ok, rest)
    else if kind == 5 then
      let a := (tok >>> 3) &&& 7
      let b := (tok >>> 6) &&& 7
      let c := (tok >>> 9) &&& 7
      let d := (tok >>> 12) &&& 7
      let i := (tok >>> 15) &&& 7
      let j := (tok >>> 18) &&& 7
      let k := (tok >>> 21) &&& 7
      let pol := ((tok >>> 24) &&& 1) == 1
      let ok := dist7 a b c d i j k &&
        checkLit km vm (litT c d b) true &&
        checkLit km vm (litT d c a) true &&
        checkLit km vm (litL a b c d j k) pol &&
        checkLit km vm (litL a b c d k i) pol &&
        checkLit km vm (litL a b c d i j) pol &&
        checkLit km vm (litT i k j) pol
      (ok, rest)
    else if kind == 6 then
      let c1 := (tok >>> 3) &&& 0xFF
      let c2 := (tok >>> 11) &&& 0xFF
      let c3 := (tok >>> 19) &&& 0xFF
      let c4 := (tok >>> 27) &&& 0xFF
      let o1 := (tok >>> 35) &&& 3
      let o2 := (tok >>> 37) &&& 3
      let o3 := (tok >>> 39) &&& 3
      let o4 := (tok >>> 41) &&& 3
      let ok := c1 < c2 && c2 < c3 && c3 < c4 && c4 < 175 &&
        checkCover km vm c1 o1 &&
        checkCover km vm c2 o2 &&
        checkCover km vm c3 o3 &&
        checkCover km vm c4 o4
      (ok, rest)
    else
      (false, 0)

private def checkTop : Nat → Nat → Nat → Nat → Bool × Nat
  | 0, _, _, _ => (false, 0)
  | fuel + 1, stream, km, vm =>
    let tok := stream &&& 0xFFFFFFFFFFFF
    let rest := stream >>> 48
    let kind := tok &&& 7
    if kind == 0 then
      let v := (tok >>> 3) &&& 0xFF
      if v < 140 && !(km.testBit v) then
        let bit := 1 <<< v
        let (ok1, s1) := checkTop fuel rest (km ||| bit) vm
        if ok1 then checkTop fuel s1 (km ||| bit) (vm ||| bit) else (false, 0)
      else (false, 0)
    else if kind == 7 then
      let idx := (tok >>> 3) &&& 0xFF
      let m := chunkMeta idx
      let ok := idx < 183 && km == m.1 && vm == m.2
      (ok, rest)
    else
      (false, 0)

private def checkCoversMeta : Bool :=
  (List.range 175).all fun c =>
    let e := coverEntry c
    (mkCover c).card == 3 &&
    dist7 e.2.1.val e.2.2.1.val e.2.2.2.1.val e.2.2.2.2.1.val e.2.2.2.2.2.1.val e.2.2.2.2.2.2.1.val e.2.2.2.2.2.2.2.val &&
    (List.finRange 7).all fun u => ((mkCover c).filter (fun b => u ∈ b)).card == 1

private theorem checkCoversMeta_ok : checkCoversMeta = true := by decide +kernel

private def blockCode (b : Finset (Fin 7)) : Nat :=
  (List.finRange 7).foldl (fun acc u => if u ∈ b then acc ||| (1 <<< u.val) else acc) 0

private def coverCode (B : Finset (Finset (Fin 7))) : Nat :=
  B.sum (fun b => 1 <<< (blockCode b))

private def checkCoversNodup : Bool :=
  decide (((List.range 175).map (fun c => coverCode (mkCover c))).Nodup)

private theorem checkCoversNodup_ok : checkCoversNodup = true := by decide +kernel

private theorem mkCover_ne {c1 c2 : Nat} (h12 : c1 < c2) (h2 : c2 < 175) :
    mkCover c1 ≠ mkCover c2 := by
  intro heq
  have hnodup : ((List.range 175).map (fun c => coverCode (mkCover c))).Nodup :=
    of_decide_eq_true checkCoversNodup_ok
  have h1 : c1 < 175 := Nat.lt_trans h12 h2
  have hlen : ((List.range 175).map (fun c => coverCode (mkCover c))).length = 175 := by simp
  have hget := (List.Nodup.getElem_inj_iff hnodup
    (i := c1) (hi := by rw [hlen]; exact h1)
    (j := c2) (hj := by rw [hlen]; exact h2)).mp
  apply Nat.ne_of_lt h12
  apply hget
  simp [heq]

private def agrees (q : Fin 7 → ℚ × ℚ) (km vm : Nat) : Prop :=
  (∀ u, vm.testBit u = true → km.testBit u = true) ∧
  (∀ v < 140, km.testBit v = true → vm.testBit v = varVal q v)

private def checkInitMeta : Bool :=
  let km : Nat := 0x7fff
  let vm : Nat := 0x7fff
  (List.range 35).all fun v =>
    !(km.testBit v) ||
      (let e := tEntry v
       decide (e.1 = 0) && decide (0 < e.2.1.val) && decide (e.2.1 < e.2.2) && vm.testBit v)

private theorem checkInitMeta_ok : checkInitMeta = true := by decide +kernel

private theorem agrees_init (q : Fin 7 → ℚ × ℚ)
    (hrad : ∀ i j : Fin 7, 0 < i.val → i < j → 0 < D q 0 i j) :
    agrees q 0x7fff 0x7fff := by
  have hall := checkInitMeta_ok
  dsimp [checkInitMeta] at hall
  refine ⟨fun u hu => hu, fun v _ hkm => ?_⟩
  by_cases hv35 : v < 35
  · have hv_mem : v ∈ List.range 35 := List.mem_range.mpr hv35
    have h1 := List.all_eq_true.mp hall v hv_mem
    simp only [hkm, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h1
    rcases h1 with ⟨he1, he2_pos, he23, _⟩
    dsimp [varVal]
    rw [if_pos hv35, hkm, he1]
    have hpos := hrad (tEntry v).2.1 (tEntry v).2.2 he2_pos he23
    simp [hpos]
  · exfalso
    have hge : 35 ≤ v := Nat.not_lt.mp hv35
    have htb : ((0x7fff : Nat) >>> 35).testBit (v - 35) = true := by
      rw [Nat.testBit_shiftRight]
      have : 35 + (v - 35) = v := Nat.add_sub_of_le hge
      rwa [this]
    have hshift : ((0x7fff : Nat) >>> 35) = 0 := rfl
    rw [hshift, Nat.zero_testBit] at htb
    cases htb

private theorem agrees_left {q : Fin 7 → ℚ × ℚ} {km vm v : Nat}
    (hag : agrees q km vm) (hkm : km.testBit v = false)
    (hval : varVal q v = false) :
    agrees q (km ||| (1 <<< v)) vm := by
  have hpow : (1 <<< v) = 2 ^ v := by simp [Nat.shiftLeft_eq]
  have hvm_v : vm.testBit v = false := by
    cases h : vm.testBit v
    · rfl
    · have := hag.1 v h; rw [hkm] at this; cases this
  refine ⟨fun u hu => ?_, fun u hu hku => ?_⟩
  · rw [Nat.testBit_lor, hag.1 u hu, Bool.true_or]
  · rw [hpow, Nat.testBit_lor, Nat.testBit_two_pow] at hku
    by_cases hvu : v = u
    · subst hvu; rw [hvm_v, hval]
    · simp [hvu] at hku; exact hag.2 u hu hku

private theorem agrees_right {q : Fin 7 → ℚ × ℚ} {km vm v : Nat}
    (hag : agrees q km vm)
    (hval : varVal q v = true) :
    agrees q (km ||| (1 <<< v)) (vm ||| (1 <<< v)) := by
  have hpow : (1 <<< v) = 2 ^ v := by simp [Nat.shiftLeft_eq]
  refine ⟨fun u hu => ?_, fun u hu hku => ?_⟩
  · rw [Nat.testBit_lor] at hu ⊢
    rcases Bool.or_eq_true_iff.mp hu with h1 | h2
    · exact Bool.or_eq_true_iff.mpr (Or.inl (hag.1 u h1))
    · exact Bool.or_eq_true_iff.mpr (Or.inr h2)
  · rw [hpow, Nat.testBit_lor, Nat.testBit_two_pow] at hku ⊢
    by_cases hvu : v = u
    · subst hvu; simp [hval]
    · simp [hvu] at hku ⊢; exact hag.2 u hu hku

private theorem checkLit_val {q : Fin 7 → ℚ × ℚ} {km vm : Nat} {vp : Nat × Bool} {want : Bool}
    (hag : agrees q km vm) (hvp : vp.1 < 140) (hchk : checkLit km vm vp want = true) :
    (varVal q vp.1 == vp.2) = want := by
  dsimp [checkLit] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hv := hag.2 vp.1 hvp hchk.1
  rw [hv] at hchk
  cases hvar : varVal q vp.1 <;> cases hpol : vp.2 <;> cases want <;> simp_all

private def Distinct6 (a b c d u w : Fin 7) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ u ∧ a ≠ w ∧
  b ≠ c ∧ b ≠ d ∧ b ≠ u ∧ b ≠ w ∧
  c ≠ d ∧ c ≠ u ∧ c ≠ w ∧
  d ≠ u ∧ d ≠ w ∧ u ≠ w

private theorem distinct6_of_bool {a b c d u w : Fin 7}
    (h : dist6 a.val b.val c.val d.val u.val w.val = true) :
    Distinct6 a b c d u w := by
  simp only [dist6, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Fin.val_ne_iff, and_assoc] at h
  rcases h with ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private theorem distinct6_swap1 {a b c d u w : Fin 7} (h : Distinct6 a b c d u w) :
    Distinct6 b a c d u w := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h1.symm, h6, h7, h8, h9, h2, h3, h4, h5, h10, h11, h12, h13, h14, h15⟩

private theorem distinct6_swap2 {a b c d u w : Fin 7} (h : Distinct6 a b c d u w) :
    Distinct6 a b d c u w := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h1, h3, h2, h4, h5, h7, h6, h8, h9, h10.symm, h13, h14, h11, h12, h15⟩

private theorem distinct6_swap3 {a b c d u w : Fin 7} (h : Distinct6 a b c d u w) :
    Distinct6 a b c d w u := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h1, h2, h3, h5, h4, h6, h7, h9, h8, h10, h12, h11, h14, h13, h15.symm⟩

private theorem distinct6_swapP12 {a b c d u w : Fin 7} (h : Distinct6 a b c d u w) :
    Distinct6 c d a b u w := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h10, h2.symm, h6.symm, h11, h12, h3.symm, h7.symm, h13, h14, h1, h4, h5, h8, h9, h15⟩

private theorem distinct6_swapP23 {a b c d u w : Fin 7} (h : Distinct6 a b c d u w) :
    Distinct6 a b u w c d := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h1, h4, h5, h2, h3, h8, h9, h6, h7, h15, h11.symm, h13.symm, h12.symm, h14.symm, h10⟩

private def Distinct7 (a b c d i j k : Fin 7) : Prop :=
  Distinct6 a b c d i j ∧ k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d ∧ k ≠ i ∧ k ≠ j

private theorem distinct7_of_bool {a b c d i j k : Fin 7}
    (h : dist7 a.val b.val c.val d.val i.val j.val k.val = true) :
    Distinct7 a b c d i j k := by
  unfold dist7 at h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Fin.val_ne_iff, and_assoc] at h
  rcases h with ⟨hd6, _, hka, hkb, hkc, hkd, hki, hkj⟩
  exact ⟨distinct6_of_bool hd6, hka, hkb, hkc, hkd, hki, hkj⟩

private theorem distinct7_jk {a b c d i j k : Fin 7} (h : Distinct7 a b c d i j k) :
    Distinct6 a b c d j k := by
  rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, hka, hkb, hkc, hkd, hki, hkj⟩
  exact ⟨h1, h2, h3, h5, hka.symm, h6, h7, h9, hkb.symm, h10, h12, hkc.symm, h14, hkd.symm, hkj.symm⟩

private theorem distinct7_ik {a b c d i j k : Fin 7} (h : Distinct7 a b c d i j k) :
    Distinct6 a b c d i k := by
  rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, hka, hkb, hkc, hkd, hki, hkj⟩
  exact ⟨h1, h2, h3, h4, hka.symm, h6, h7, h8, hkb.symm, h10, h11, hkc.symm, h13, hkd.symm, hki.symm⟩

private theorem mk_emb3 {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin 3 ↪ Fin 7, e 0 = a ∧ e 1 = b ∧ e 2 = c := by
  refine ⟨⟨![a, b, c], ?_⟩, rfl, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hac.symm, hbc.symm]

private def vec6 (a b c d u w : Fin 7) : Fin 6 → Fin 7
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => u | 5 => w

private theorem mk_emb6 {a b c d u w : Fin 7} (h : Distinct6 a b c d u w) :
    ∃ e : Fin 6 ↪ Fin 7, e 0 = a ∧ e 1 = b ∧ e 2 = c ∧ e 3 = d ∧ e 4 = u ∧ e 5 = w := by
  rcases h with ⟨hab, hac, had, hau, haw, hbc, hbd, hbu, hbw, hcd, hcu, hcw, hdu, hdw, huw⟩
  refine ⟨⟨vec6 a b c d u w, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [vec6] at hij <;>
    first | rfl | exact False.elim (by first
      | exact hab hij | exact hab hij.symm
      | exact hac hij | exact hac hij.symm
      | exact had hij | exact had hij.symm
      | exact hau hij | exact hau hij.symm
      | exact haw hij | exact haw hij.symm
      | exact hbc hij | exact hbc hij.symm
      | exact hbd hij | exact hbd hij.symm
      | exact hbu hij | exact hbu hij.symm
      | exact hbw hij | exact hbw hij.symm
      | exact hcd hij | exact hcd hij.symm
      | exact hcu hij | exact hcu hij.symm
      | exact hcw hij | exact hcw hij.symm
      | exact hdu hij | exact hdu hij.symm
      | exact hdw hij | exact hdw hij.symm
      | exact huw hij | exact huw hij.symm)

private theorem D_ne_zero {q : Fin 7 → ℚ × ℚ} (hreg : regular q) {a b c : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : D q a b c ≠ 0 := by
  obtain ⟨e, rfl, rfl, rfl⟩ := mk_emb3 hab hac hbc
  exact hreg.1 e

private theorem L_ne_zero {q : Fin 7 → ℚ × ℚ} (hreg : regular q) {a b c d u w : Fin 7}
    (h : Distinct6 a b c d u w) : L q a b c d u w ≠ 0 := by
  obtain ⟨e, rfl, rfl, rfl, rfl, rfl, rfl⟩ := mk_emb6 h
  exact hreg.2 e

private theorem D_swap12 (q : Fin 7 → ℚ × ℚ) (a b c : Fin 7) : D q b a c = -D q a b c := by
  unfold D; ring

private theorem D_swap23 (q : Fin 7 → ℚ × ℚ) (a b c : Fin 7) : D q a c b = -D q a b c := by
  unfold D; ring

private theorem L_swap1 (q : Fin 7 → ℚ × ℚ) (a b c d u w : Fin 7) : L q b a c d u w = -L q a b c d u w := by
  unfold L D; ring

private theorem L_swap2 (q : Fin 7 → ℚ × ℚ) (a b c d u w : Fin 7) : L q a b d c u w = -L q a b c d u w := by
  unfold L D; ring

private theorem L_swap3 (q : Fin 7 → ℚ × ℚ) (a b c d u w : Fin 7) : L q a b c d w u = -L q a b c d u w := by
  unfold L D; ring

private theorem L_swapP12 (q : Fin 7 → ℚ × ℚ) (a b c d u w : Fin 7) : L q c d a b u w = -L q a b c d u w := by
  unfold L D; ring

private theorem L_swapP23 (q : Fin 7 → ℚ × ℚ) (a b c d u w : Fin 7) : L q a b u w c d = -L q a b c d u w := by
  unfold L D; ring

private theorem decide_neg_pos {r : ℚ} (hr : r ≠ 0) (p : Bool) :
    (decide (0 < -r) == !p) = (decide (0 < r) == p) := by
  by_cases h : 0 < r
  · have hn : ¬ (0 < -r) := by linarith
    cases p <;> simp [h, hn]
  · have hp : 0 < -r := lt_of_le_of_ne (by linarith) (by intro h0; apply hr; linarith)
    cases p <;> simp [h, hp]

private theorem fin_lt_of_not_lt {a b : Fin 7} (h : ¬ b.val < a.val) (hne : a ≠ b) : a < b := by
  rw [Fin.lt_def]
  have hv : a.val ≠ b.val := fun he => hne (Fin.ext he)
  omega

private theorem litT_sound {q : Fin 7 → ℚ × ℚ} (hreg : regular q)
    {x y z : Fin 7} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (litT x.val y.val z.val).1 < 140 ∧
    (varVal q (litT x.val y.val z.val).1 == (litT x.val y.val z.val).2) =
      decide (0 < D q x y z) := by
  have step1 : ∃ x1 y1 : Fin 7, ∃ p1 : Bool,
      sortPair x.val y.val true = (x1.val, y1.val, p1) ∧
      x1 < y1 ∧ x1 ≠ z ∧ y1 ≠ z ∧
      (decide (0 < D q x1 y1 z) == p1) = decide (0 < D q x y z) := by
    dsimp [sortPair]
    by_cases h : y.val < x.val
    · refine ⟨y, x, false, by simp [h], h, hyz, hxz, ?_⟩
      rw [D_swap12]
      simpa using decide_neg_pos (D_ne_zero hreg hxy hxz hyz) true
    · exact ⟨x, y, true, by simp [h], fin_lt_of_not_lt h hxy, hxz, hyz, by simp⟩
  obtain ⟨x1, y1, p1, hs1, hx1y1, hx1z, hy1z, hd1⟩ := step1
  have step2 : ∃ y2 z2 : Fin 7, ∃ p2 : Bool,
      (if z.val < y1.val then (z.val, y1.val, !p1) else (y1.val, z.val, p1)) = (y2.val, z2.val, p2) ∧
      y2 < z2 ∧ x1 < z2 ∧ x1 ≠ y2 ∧
      (decide (0 < D q x1 y2 z2) == p2) = decide (0 < D q x y z) := by
    by_cases h : z.val < y1.val
    · refine ⟨z, y1, !p1, by simp [h], h, hx1y1, hx1z, ?_⟩
      rw [D_swap23, decide_neg_pos (D_ne_zero hreg (ne_of_lt hx1y1) hx1z hy1z), hd1]
    · have hlt : y1 < z := fin_lt_of_not_lt h hy1z
      exact ⟨y1, z, p1, by simp [h], hlt, lt_trans hx1y1 hlt, ne_of_lt hx1y1, hd1⟩
  obtain ⟨y2, z2, p2, hs2, hy2z2, hx1z2, hx1y2, hd2⟩ := step2
  have step3 : ∃ x3 y3 : Fin 7, ∃ p3 : Bool,
      (if y2.val < x1.val then (y2.val, x1.val, !p2) else (x1.val, y2.val, p2)) = (x3.val, y3.val, p3) ∧
      x3 < y3 ∧ y3 < z2 ∧
      (decide (0 < D q x3 y3 z2) == p3) = decide (0 < D q x y z) := by
    by_cases h : y2.val < x1.val
    · refine ⟨y2, x1, !p2, by simp [h], h, hx1z2, ?_⟩
      rw [D_swap12, decide_neg_pos (D_ne_zero hreg hx1y2 (ne_of_lt hx1z2) (ne_of_lt hy2z2)), hd2]
    · exact ⟨x1, y2, p2, by simp [h], fin_lt_of_not_lt h hx1y2, hy2z2, hd2⟩
  obtain ⟨x3, y3, p3, hs3, hx3y3, hy3z2, hd3⟩ := step3
  have hsort : sort3 x.val y.val z.val = (x3.val, y3.val, z2.val, p3) := by
    dsimp [sort3]
    rw [hs1]; dsimp only
    rw [hs2]; dsimp only
    rw [hs3]
  obtain ⟨hidx_lt, hent⟩ := tTable_inv hx3y3 hy3z2
  have hlit : litT x.val y.val z.val = (idxT x3.val y3.val z2.val, p3) := by
    dsimp [litT]; rw [hsort]
  rw [hlit]
  refine ⟨by dsimp only; omega, ?_⟩
  dsimp only [varVal]
  rw [if_pos hidx_lt, hent]
  exact hd3

private theorem litL_sound {q : Fin 7 → ℚ × ℚ} (hreg : regular q)
    {a b c d u w : Fin 7} (hd0 : Distinct6 a b c d u w) :
    (litL a.val b.val c.val d.val u.val w.val).1 < 140 ∧
    (varVal q (litL a.val b.val c.val d.val u.val w.val).1 ==
      (litL a.val b.val c.val d.val u.val w.val).2) =
      decide (0 < L q a b c d u w) := by
  have s1 : ∃ a1 b1 : Fin 7, ∃ p1 : Bool,
      sortPair a.val b.val true = (a1.val, b1.val, p1) ∧
      a1 < b1 ∧ Distinct6 a1 b1 c d u w ∧
      (decide (0 < L q a1 b1 c d u w) == p1) = decide (0 < L q a b c d u w) := by
    dsimp [sortPair]
    by_cases h : b.val < a.val
    · refine ⟨b, a, false, by simp [h], h, distinct6_swap1 hd0, ?_⟩
      rw [L_swap1]; simpa using decide_neg_pos (L_ne_zero hreg hd0) true
    · exact ⟨a, b, true, by simp [h], fin_lt_of_not_lt h hd0.1, hd0, by simp⟩
  obtain ⟨a1, b1, p1, hs1, ha1b1, hd1, heq1⟩ := s1
  have s2 : ∃ c1 d1 : Fin 7, ∃ p2 : Bool,
      sortPair c.val d.val p1 = (c1.val, d1.val, p2) ∧
      c1 < d1 ∧ Distinct6 a1 b1 c1 d1 u w ∧
      (decide (0 < L q a1 b1 c1 d1 u w) == p2) = decide (0 < L q a b c d u w) := by
    dsimp [sortPair]
    by_cases h : d.val < c.val
    · refine ⟨d, c, !p1, by simp [h], h, distinct6_swap2 hd1, ?_⟩
      rw [L_swap2, decide_neg_pos (L_ne_zero hreg hd1), heq1]
    · exact ⟨c, d, p1, by simp [h], fin_lt_of_not_lt h hd1.2.2.2.2.2.2.2.2.2.1, hd1, heq1⟩
  obtain ⟨c1, d1, p2, hs2, hc1d1, hd2, heq2⟩ := s2
  have s3 : ∃ u1 w1 : Fin 7, ∃ p3 : Bool,
      sortPair u.val w.val p2 = (u1.val, w1.val, p3) ∧
      u1 < w1 ∧ Distinct6 a1 b1 c1 d1 u1 w1 ∧
      (decide (0 < L q a1 b1 c1 d1 u1 w1) == p3) = decide (0 < L q a b c d u w) := by
    dsimp [sortPair]
    by_cases h : w.val < u.val
    · refine ⟨w, u, !p2, by simp [h], h, distinct6_swap3 hd2, ?_⟩
      rw [L_swap3, decide_neg_pos (L_ne_zero hreg hd2), heq2]
    · exact ⟨u, w, p2, by simp [h], fin_lt_of_not_lt h hd2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hd2, heq2⟩
  obtain ⟨u1, w1, p3, hs3, hu1w1, hd3, heq3⟩ := s3
  have s4 : ∃ a2 b2 c2 d2 : Fin 7, ∃ p4 : Bool,
      (if c1.val < a1.val then (c1.val, d1.val, a1.val, b1.val, !p3) else (a1.val, b1.val, c1.val, d1.val, p3)) =
        (a2.val, b2.val, c2.val, d2.val, p4) ∧
      a2 < b2 ∧ c2 < d2 ∧ a2 < c2 ∧ Distinct6 a2 b2 c2 d2 u1 w1 ∧
      (decide (0 < L q a2 b2 c2 d2 u1 w1) == p4) = decide (0 < L q a b c d u w) := by
    by_cases h : c1.val < a1.val
    · refine ⟨c1, d1, a1, b1, !p3, by simp [h], hc1d1, ha1b1, h, distinct6_swapP12 hd3, ?_⟩
      rw [L_swapP12, decide_neg_pos (L_ne_zero hreg hd3), heq3]
    · exact ⟨a1, b1, c1, d1, p3, by simp [h], ha1b1, hc1d1, fin_lt_of_not_lt h hd3.2.1, hd3, heq3⟩
  obtain ⟨a2, b2, c2, d2, p4, hs4, ha2b2, hc2d2, ha2c2, hd4, heq4⟩ := s4
  have s5 : ∃ c3 d3 u3 w3 : Fin 7, ∃ p5 : Bool,
      (if u1.val < c2.val then (u1.val, w1.val, c2.val, d2.val, !p4) else (c2.val, d2.val, u1.val, w1.val, p4)) =
        (c3.val, d3.val, u3.val, w3.val, p5) ∧
      c3 < d3 ∧ u3 < w3 ∧ c3 < u3 ∧ a2 < u3 ∧ Distinct6 a2 b2 c3 d3 u3 w3 ∧
      (decide (0 < L q a2 b2 c3 d3 u3 w3) == p5) = decide (0 < L q a b c d u w) := by
    by_cases h : u1.val < c2.val
    · refine ⟨u1, w1, c2, d2, !p4, by simp [h], hu1w1, hc2d2, h, ha2c2, distinct6_swapP23 hd4, ?_⟩
      rw [L_swapP23, decide_neg_pos (L_ne_zero hreg hd4), heq4]
    · have hlt : c2 < u1 := fin_lt_of_not_lt h hd4.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨c2, d2, u1, w1, p4, by simp [h], hc2d2, hu1w1, hlt, lt_trans ha2c2 hlt, hd4, heq4⟩
  obtain ⟨c3, d3, u3, w3, p5, hs5, hc3d3, hu3w3, hc3u3, ha2u3, hd5, heq5⟩ := s5
  have s6 : ∃ a4 b4 c4 d4 : Fin 7, ∃ p6 : Bool,
      (if c3.val < a2.val then (c3.val, d3.val, a2.val, b2.val, !p5) else (a2.val, b2.val, c3.val, d3.val, p5)) =
        (a4.val, b4.val, c4.val, d4.val, p6) ∧
      a4 < b4 ∧ c4 < d4 ∧ a4 < c4 ∧ c4 < u3 ∧ Distinct6 a4 b4 c4 d4 u3 w3 ∧
      (decide (0 < L q a4 b4 c4 d4 u3 w3) == p6) = decide (0 < L q a b c d u w) := by
    by_cases h : c3.val < a2.val
    · refine ⟨c3, d3, a2, b2, !p5, by simp [h], hc3d3, ha2b2, h, ha2u3, distinct6_swapP12 hd5, ?_⟩
      rw [L_swapP12, decide_neg_pos (L_ne_zero hreg hd5), heq5]
    · exact ⟨a2, b2, c3, d3, p5, by simp [h], ha2b2, hc3d3, fin_lt_of_not_lt h hd5.2.1, hc3u3, hd5, heq5⟩
  obtain ⟨a4, b4, c4, d4, p6, hs6, ha4b4, hc4d4, ha4c4, hc4u3, hd6_f, heq6⟩ := s6
  rcases hd6_f with ⟨_, _, _, _, _, hbc, hbd, hbu, hbw, _, _, _, hdu, hdw, _⟩
  obtain ⟨hidx_lt, hent⟩ := lTable_inv ha4b4 ha4c4 hc4d4 hc4u3 hu3w3 hbc hbd hbu hbw hdu hdw
  have hlit : litL a.val b.val c.val d.val u.val w.val = (35 + idxL a4.val b4.val c4.val d4.val u3.val w3.val, p6) := by
    dsimp [litL]
    rw [hs1]; dsimp only
    rw [hs2]; dsimp only
    rw [hs3]; dsimp only
    rw [hs4]; dsimp only
    rw [hs5]; dsimp only
    rw [hs6]
  rw [hlit]
  refine ⟨by dsimp only; omega, ?_⟩
  dsimp only [varVal]
  rw [if_neg (by omega), Nat.add_sub_cancel_left, hent]
  exact heq6

private def signOf (pol : Bool) (r : ℚ) : Prop :=
  if pol then 0 < r else r < 0

private theorem signOf_of_decide {r : ℚ} (hr : r ≠ 0) {b : Bool} (h : decide (0 < r) = b) :
    signOf b r := by
  cases b
  · dsimp [signOf]
    have hle : r ≤ 0 := not_lt.mp (of_decide_eq_false h)
    exact lt_of_le_of_ne hle hr
  · dsimp [signOf]
    exact of_decide_eq_true h

private theorem checkLit_T_sign {q : Fin 7 → ℚ × ℚ} (hreg : regular q) {km vm : Nat}
    (hag : agrees q km vm) {x y z : Fin 7} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {want : Bool} (hchk : checkLit km vm (litT x.val y.val z.val) want = true) :
    signOf want (D q x y z) := by
  obtain ⟨hlt, heq⟩ := litT_sound hreg hxy hxz hyz
  have hv := checkLit_val hag hlt hchk
  rw [heq] at hv
  exact signOf_of_decide (D_ne_zero hreg hxy hxz hyz) hv

private theorem checkLit_L_sign {q : Fin 7 → ℚ × ℚ} (hreg : regular q) {km vm : Nat}
    (hag : agrees q km vm) {a b c d u w : Fin 7} (hd6 : Distinct6 a b c d u w)
    {want : Bool} (hchk : checkLit km vm (litL a.val b.val c.val d.val u.val w.val) want = true) :
    signOf want (L q a b c d u w) := by
  obtain ⟨hlt, heq⟩ := litL_sound hreg hd6
  have hv := checkLit_val hag hlt hchk
  rw [heq] at hv
  exact signOf_of_decide (L_ne_zero hreg hd6) hv

private theorem signOf_mul {r1 r2 : ℚ} {s pol : Bool}
    (h1 : signOf s r1) (h2 : signOf (if pol then s else !s) r2) :
    signOf pol (r1 * r2) := by
  cases s <;> cases pol <;> simp [signOf] at h1 h2 ⊢
  · exact mul_neg_of_neg_of_pos h1 h2
  · exact mul_pos_of_neg_of_neg h1 h2
  · exact mul_neg_of_pos_of_neg h1 h2
  · exact mul_pos h1 h2

private theorem false_of_sum4 {r1 r2 r3 r4 : ℚ} {pol : Bool}
    (hsum : r1 + r2 + r3 + r4 = 0)
    (h1 : signOf pol r1) (h2 : signOf pol r2) (h3 : signOf pol r3) (h4 : signOf pol r4) :
    False := by
  cases pol <;> simp [signOf] at h1 h2 h3 h4 <;> linarith

private theorem false_of_sum3 {r1 r2 r3 : ℚ} {pol : Bool}
    (hsum : r1 + r2 + r3 = 0)
    (h1 : signOf pol r1) (h2 : signOf pol r2) (h3 : signOf pol r3) :
    False := by
  cases pol <;> simp [signOf] at h1 h2 h3 <;> linarith

private theorem false_of_dl {p1 p2 lv : ℚ} {pol : Bool}
    (heq : lv = p1 + p2)
    (h1 : signOf pol p1) (h2 : signOf pol p2) (hL : signOf (!pol) lv) :
    False := by
  cases pol <;> simp [signOf] at h1 h2 hL <;> linarith

private theorem false_of_rl {d1 d2 r1 r2 r3 r4 : ℚ} {pol : Bool}
    (hsum : r1 + r2 + r3 + (d1 + d2) * r4 = 0)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h1 : signOf pol r1) (h2 : signOf pol r2) (h3 : signOf pol r3) (h4 : signOf pol r4) :
    False := by
  have hd : 0 < d1 + d2 := add_pos hd1 hd2
  cases pol <;> simp [signOf] at h1 h2 h3 h4
  · have h4m : (d1 + d2) * r4 < 0 := mul_neg_of_pos_of_neg hd h4
    linarith
  · have h4m : 0 < (d1 + d2) * r4 := mul_pos hd h4
    linarith

private theorem turn_of_pos {q : Fin 7 → ℚ × ℚ} {a b c : Fin 7} (h : signOf true (D q a b c)) :
    turns q a b c = true :=
  decide_eq_true h

private theorem side_of_pos {q : Fin 7 → ℚ × ℚ} {a b c d u w : Fin 7} (h : signOf true (L q a b c d u w)) :
    sides q a b c d u w = true :=
  decide_eq_true h

private theorem side_of_neg {q : Fin 7 → ℚ × ℚ} {a b c d u w : Fin 7} (h : signOf false (L q a b c d u w)) :
    sides q a b c d w u = true := by
  dsimp [signOf] at h
  apply decide_eq_true
  rw [L_swap3]
  linarith

private theorem tri_swap (a b c : Fin 7) : ({a, b, c} : Finset (Fin 7)) = {a, c, b} := by
  ext z; simp; tauto

private theorem checkCover_sound {q : Fin 7 → ℚ × ℚ} (hreg : regular q) {km vm c o : Nat}
    (hag : agrees q km vm) (hchk : checkCover km vm c o = true) :
    mkCover c ∈ covers (turns q) (sides q) := by
  dsimp only [checkCover] at hchk
  by_cases hc175 : c < 175
  · rw [if_pos hc175] at hchk
    have hmeta := List.all_eq_true.mp checkCoversMeta_ok c (List.mem_range.mpr hc175)
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hmeta
    rcases hmeta with ⟨hcard, hd7, hpart⟩
    have hunique : ∀ u : Fin 7, ∃! b, b ∈ mkCover c ∧ u ∈ b := by
      intro u
      have hu := List.all_eq_true.mp hpart u (List.mem_finRange u)
      rw [beq_iff_eq, Finset.card_eq_one] at hu
      rcases hu with ⟨b0, hb0⟩
      have hb0_mem : b0 ∈ (mkCover c).filter (fun b => u ∈ b) := by rw [hb0]; simp
      refine ⟨b0, Finset.mem_filter.mp hb0_mem, fun b1 hb1 => ?_⟩
      have hb1_mem : b1 ∈ (mkCover c).filter (fun b => u ∈ b) := Finset.mem_filter.mpr hb1
      rw [hb0, Finset.mem_singleton] at hb1_mem
      exact hb1_mem
    refine ⟨hcard, hunique, ?_⟩
    rcases hce : coverEntry c with ⟨isSing, x0, x1, x2, x3, x4, x5, x6⟩
    rw [hce] at hchk hd7
    dsimp only [mkCover]
    rw [hce]
    dsimp only at hchk hd7 ⊢
    have hd7_p := distinct7_of_bool hd7
    have hd_ij := hd7_p.1
    have hd_jk := distinct7_jk hd7_p
    have hd_ik := distinct7_ik hd7_p
    rcases hd7_p with ⟨⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩,
      hk0, hk1, hk2, hk3, hk4, hk5⟩
    cases isSing
    · rw [if_neg Bool.false_ne_true] at hchk ⊢
      right
      by_cases ho0 : (o == 0) = true
      · rw [if_pos ho0] at hchk
        simp only [Bool.and_eq_true, and_assoc] at hchk
        rcases hchk with ⟨hc1, hc2, hc3, hc4, hs1, hs2, hs3⟩
        refine ⟨x0, x1, x2, x3, by simp, by simp,
          turn_of_pos (checkLit_T_sign hreg hag h23 h12.symm h13.symm hc1),
          turn_of_pos (checkLit_T_sign hreg hag h23.symm h03.symm h02.symm hc2),
          turn_of_pos (checkLit_T_sign hreg hag h01 h02 h12 hc3),
          turn_of_pos (checkLit_T_sign hreg hag h01.symm h13 h03 hc4), ?_⟩
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right
          exact ⟨x4, x5, x6, rfl,
            side_of_pos (checkLit_L_sign hreg hag hd_ij hs1),
            side_of_pos (checkLit_L_sign hreg hag hd_jk hs2),
            side_of_pos (checkLit_L_sign hreg hag (distinct6_swap3 hd_ik) hs3)⟩
      · rw [if_neg ho0] at hchk
        by_cases ho1 : (o == 1) = true
        · rw [if_pos ho1] at hchk
          simp only [Bool.and_eq_true, and_assoc] at hchk
          rcases hchk with ⟨hc1, hc2, hc3, hc4, hs1, hs2, hs3⟩
          refine ⟨x0, x1, x2, x3, by simp, by simp,
            turn_of_pos (checkLit_T_sign hreg hag h23 h12.symm h13.symm hc1),
            turn_of_pos (checkLit_T_sign hreg hag h23.symm h03.symm h02.symm hc2),
            turn_of_pos (checkLit_T_sign hreg hag h01 h02 h12 hc3),
            turn_of_pos (checkLit_T_sign hreg hag h01.symm h13 h03 hc4), ?_⟩
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · right; right
            refine ⟨x4, x6, x5, tri_swap x4 x5 x6,
              side_of_neg (checkLit_L_sign hreg hag (distinct6_swap3 hd_ik) hs3),
              side_of_neg (checkLit_L_sign hreg hag hd_jk hs2),
              side_of_neg (checkLit_L_sign hreg hag hd_ij hs1)⟩
        · rw [if_neg ho1] at hchk
          by_cases ho2 : (o == 2) = true
          · rw [if_pos ho2] at hchk
            simp only [Bool.and_eq_true, and_assoc] at hchk
            rcases hchk with ⟨hc1, hc2, hc3, hc4, hs1, hs2, hs3⟩
            refine ⟨x0, x1, x3, x2, by simp, by simp [Finset.pair_comm],
              turn_of_pos (checkLit_T_sign hreg hag h23.symm h13.symm h12.symm hc1),
              turn_of_pos (checkLit_T_sign hreg hag h23 h02.symm h03.symm hc2),
              turn_of_pos (checkLit_T_sign hreg hag h01 h03 h13 hc3),
              turn_of_pos (checkLit_T_sign hreg hag h01.symm h12 h02 hc4), ?_⟩
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · left; rfl
            · right; left; exact Finset.pair_comm x2 x3
            · right; right
              exact ⟨x4, x5, x6, rfl,
                side_of_pos (checkLit_L_sign hreg hag (distinct6_swap2 hd_ij) hs1),
                side_of_pos (checkLit_L_sign hreg hag (distinct6_swap2 hd_jk) hs2),
                side_of_pos (checkLit_L_sign hreg hag (distinct6_swap2 (distinct6_swap3 hd_ik)) hs3)⟩
          · rw [if_neg ho2] at hchk
            by_cases ho3 : (o == 3) = true
            · rw [if_pos ho3] at hchk
              simp only [Bool.and_eq_true, and_assoc] at hchk
              rcases hchk with ⟨hc1, hc2, hc3, hc4, hs1, hs2, hs3⟩
              refine ⟨x0, x1, x3, x2, by simp, by simp [Finset.pair_comm],
                turn_of_pos (checkLit_T_sign hreg hag h23.symm h13.symm h12.symm hc1),
                turn_of_pos (checkLit_T_sign hreg hag h23 h02.symm h03.symm hc2),
                turn_of_pos (checkLit_T_sign hreg hag h01 h03 h13 hc3),
                turn_of_pos (checkLit_T_sign hreg hag h01.symm h12 h02 hc4), ?_⟩
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · left; rfl
              · right; left; exact Finset.pair_comm x2 x3
              · right; right
                refine ⟨x4, x6, x5, tri_swap x4 x5 x6,
                  side_of_neg (checkLit_L_sign hreg hag (distinct6_swap2 (distinct6_swap3 hd_ik)) hs3),
                  side_of_neg (checkLit_L_sign hreg hag (distinct6_swap2 hd_jk) hs2),
                  side_of_neg (checkLit_L_sign hreg hag (distinct6_swap2 hd_ij) hs1)⟩
            · rw [if_neg ho3] at hchk
              cases hchk
    · rw [if_pos rfl] at hchk ⊢
      left
      refine ⟨x0, by simp, ?_⟩
      intro b hb
      have hb_cases : b = {x0} ∨ b = {x1, x2, x3} ∨ b = {x4, x5, x6} := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hb
      by_cases ho0 : (o == 0) = true
      · rw [if_pos ho0] at hchk
        simp only [Bool.and_eq_true, and_assoc] at hchk
        rcases hchk with ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩
        rcases hb_cases with rfl | rfl | rfl
        · left; rfl
        · right; exact ⟨x1, x2, x3, rfl,
            turn_of_pos (checkLit_T_sign hreg hag h12 h01.symm h02.symm ht1),
            turn_of_pos (checkLit_T_sign hreg hag h23 h02.symm h03.symm ht2),
            turn_of_pos (checkLit_T_sign hreg hag h13.symm h03.symm h01.symm ht3)⟩
        · right; exact ⟨x4, x5, x6, rfl,
            turn_of_pos (checkLit_T_sign hreg hag h45 h04.symm h05.symm ht4),
            turn_of_pos (checkLit_T_sign hreg hag hk5.symm h05.symm hk0 ht5),
            turn_of_pos (checkLit_T_sign hreg hag hk4 hk0 h04.symm ht6)⟩
      · rw [if_neg ho0] at hchk
        by_cases ho1 : (o == 1) = true
        · rw [if_pos ho1] at hchk
          simp only [Bool.and_eq_true, and_assoc] at hchk
          rcases hchk with ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩
          rcases hb_cases with rfl | rfl | rfl
          · left; rfl
          · right; exact ⟨x1, x2, x3, rfl,
              turn_of_pos (checkLit_T_sign hreg hag h12 h01.symm h02.symm ht1),
              turn_of_pos (checkLit_T_sign hreg hag h23 h02.symm h03.symm ht2),
              turn_of_pos (checkLit_T_sign hreg hag h13.symm h03.symm h01.symm ht3)⟩
          · right; exact ⟨x4, x6, x5, tri_swap x4 x5 x6,
              turn_of_pos (checkLit_T_sign hreg hag hk4.symm h04.symm hk0 ht4),
              turn_of_pos (checkLit_T_sign hreg hag hk5 hk0 h05.symm ht5),
              turn_of_pos (checkLit_T_sign hreg hag h45.symm h05.symm h04.symm ht6)⟩
        · rw [if_neg ho1] at hchk
          by_cases ho2 : (o == 2) = true
          · rw [if_pos ho2] at hchk
            simp only [Bool.and_eq_true, and_assoc] at hchk
            rcases hchk with ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩
            rcases hb_cases with rfl | rfl | rfl
            · left; rfl
            · right; exact ⟨x1, x3, x2, tri_swap x1 x2 x3,
                turn_of_pos (checkLit_T_sign hreg hag h13 h01.symm h03.symm ht1),
                turn_of_pos (checkLit_T_sign hreg hag h23.symm h03.symm h02.symm ht2),
                turn_of_pos (checkLit_T_sign hreg hag h12.symm h02.symm h01.symm ht3)⟩
            · right; exact ⟨x4, x5, x6, rfl,
                turn_of_pos (checkLit_T_sign hreg hag h45 h04.symm h05.symm ht4),
                turn_of_pos (checkLit_T_sign hreg hag hk5.symm h05.symm hk0 ht5),
                turn_of_pos (checkLit_T_sign hreg hag hk4 hk0 h04.symm ht6)⟩
          · rw [if_neg ho2] at hchk
            by_cases ho3 : (o == 3) = true
            · rw [if_pos ho3] at hchk
              simp only [Bool.and_eq_true, and_assoc] at hchk
              rcases hchk with ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩
              rcases hb_cases with rfl | rfl | rfl
              · left; rfl
              · right; exact ⟨x1, x3, x2, tri_swap x1 x2 x3,
                  turn_of_pos (checkLit_T_sign hreg hag h13 h01.symm h03.symm ht1),
                  turn_of_pos (checkLit_T_sign hreg hag h23.symm h03.symm h02.symm ht2),
                  turn_of_pos (checkLit_T_sign hreg hag h12.symm h02.symm h01.symm ht3)⟩
              · right; exact ⟨x4, x6, x5, tri_swap x4 x5 x6,
                  turn_of_pos (checkLit_T_sign hreg hag hk4.symm h04.symm hk0 ht4),
                  turn_of_pos (checkLit_T_sign hreg hag hk5 hk0 h05.symm ht5),
                  turn_of_pos (checkLit_T_sign hreg hag h45.symm h05.symm h04.symm ht6)⟩
            · rw [if_neg ho3] at hchk
              cases hchk
  · rw [if_neg hc175] at hchk
    cases hchk

private theorem four_covers_le {S : Set (Finset (Finset (Fin 7)))} {c1 c2 c3 c4 : Nat}
    (h12 : c1 < c2) (h23 : c2 < c3) (h34 : c3 < c4) (h4 : c4 < 175)
    (hm1 : mkCover c1 ∈ S) (hm2 : mkCover c2 ∈ S) (hm3 : mkCover c3 ∈ S) (hm4 : mkCover c4 ∈ S) :
    4 ≤ Set.ncard S := by
  classical
  let F : Finset (Finset (Finset (Fin 7))) := {mkCover c1, mkCover c2, mkCover c3, mkCover c4}
  have hn12 : mkCover c1 ≠ mkCover c2 := mkCover_ne h12 (lt_trans h23 (lt_trans h34 h4))
  have hn13 : mkCover c1 ≠ mkCover c3 := mkCover_ne (lt_trans h12 h23) (lt_trans h34 h4)
  have hn14 : mkCover c1 ≠ mkCover c4 := mkCover_ne (lt_trans h12 (lt_trans h23 h34)) h4
  have hn23 : mkCover c2 ≠ mkCover c3 := mkCover_ne h23 (lt_trans h34 h4)
  have hn24 : mkCover c2 ≠ mkCover c4 := mkCover_ne (lt_trans h23 h34) h4
  have hn34 : mkCover c3 ≠ mkCover c4 := mkCover_ne h34 h4
  have hcard : F.card = 4 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simp [hn12, hn13, hn14]),
        Finset.card_insert_of_notMem (by simp [hn23, hn24]),
        Finset.card_insert_of_notMem (by simp [hn34]),
        Finset.card_singleton]
  have hsub : (F : Set (Finset (Finset (Fin 7)))) ⊆ S := by
    intro x hx
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
  rwa [Set.ncard_coe_finset, hcard] at hle

private theorem checkStream_sound {fuel stream km vm : Nat} {q : Fin 7 → ℚ × ℚ}
    (hreg : regular q)
    (h : (checkStream fuel stream km vm).1 = true)
    (hag : agrees q km vm) :
    4 ≤ Set.ncard (covers (turns q) (sides q)) := by
  induction fuel generalizing stream km vm with
  | zero => simp [checkStream] at h
  | succ fuel ih =>
    dsimp only [checkStream] at h
    let tok := stream &&& 0xFFFFFFFFFFFF
    let rest := stream >>> 48
    let kind := tok &&& 7
    by_cases hk0 : (kind == 0) = true
    · rw [if_pos hk0] at h
      by_cases hv_ok : (decide (((tok >>> 3) &&& 0xFF) < 140) && !(km.testBit ((tok >>> 3) &&& 0xFF))) = true
      · rw [if_pos hv_ok] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv_ok
        rcases hv_ok with ⟨_, hkm_f⟩
        set res1 := checkStream fuel rest (km ||| (1 <<< ((tok >>> 3) &&& 0xFF))) vm
        have h1_split : (if res1.1 = true then checkStream fuel res1.2 (km ||| (1 <<< ((tok >>> 3) &&& 0xFF))) (vm ||| (1 <<< ((tok >>> 3) &&& 0xFF))) else (false, 0)).1 = true := h
        by_cases hr1 : res1.1 = true
        · rw [if_pos hr1] at h1_split
          cases hval : varVal q ((tok >>> 3) &&& 0xFF)
          · exact ih hr1 (agrees_left hag hkm_f hval)
          · exact ih h1_split (agrees_right hag hval)
        · rw [if_neg hr1] at h1_split
          cases h1_split
      · rw [if_neg hv_ok] at h
        cases h
    · rw [if_neg hk0] at h
      by_cases hk1 : (kind == 1) = true
      · rw [if_pos hk1] at h
        simp only [Bool.and_eq_true, dist4, decide_eq_true_eq, and_assoc] at h
        rcases h with ⟨hx12, hx23, hx34, hx47, hc1, hc2, hc3, hc4⟩
        have hx37 : ((tok >>> 9) &&& 7) < 7 := Nat.lt_trans hx34 hx47
        have hx27 : ((tok >>> 6) &&& 7) < 7 := Nat.lt_trans hx23 hx37
        have hx17 : ((tok >>> 3) &&& 7) < 7 := Nat.lt_trans hx12 hx27
        let f1 : Fin 7 := ⟨(tok >>> 3) &&& 7, hx17⟩
        let f2 : Fin 7 := ⟨(tok >>> 6) &&& 7, hx27⟩
        let f3 : Fin 7 := ⟨(tok >>> 9) &&& 7, hx37⟩
        let f4 : Fin 7 := ⟨(tok >>> 12) &&& 7, hx47⟩
        have n12 : f1 ≠ f2 := Fin.ne_of_val_ne (Nat.ne_of_lt hx12)
        have n23 : f2 ≠ f3 := Fin.ne_of_val_ne (Nat.ne_of_lt hx23)
        have n34 : f3 ≠ f4 := Fin.ne_of_val_ne (Nat.ne_of_lt hx34)
        have n13 : f1 ≠ f3 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans hx12 hx23))
        have n24 : f2 ≠ f4 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans hx23 hx34))
        have n14 : f1 ≠ f4 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans hx12 hx23) hx34))
        exact False.elim (false_of_sum4 (by unfold D; ring)
          (checkLit_T_sign hreg hag n23 n24 n34 hc1)
          (checkLit_T_sign hreg hag n13.symm n34 n14 hc2)
          (checkLit_T_sign hreg hag n12 n14 n24 hc3)
          (checkLit_T_sign hreg hag n13 n12 n23.symm hc4))
      · rw [if_neg hk1] at h
        by_cases hk2 : (kind == 2) = true
        · rw [if_pos hk2] at h
          simp only [Bool.and_eq_true, dist5p, checkProd3, bne_iff_ne, decide_eq_true_eq, and_assoc] at h
          rcases h with ⟨hp7, hx12, hx23, hx34, hx47, hpx1, hpx2, hpx3, hpx4,
            ha1, hb1, ha2, hb2, ha3, hb3⟩
          have hx37 : ((tok >>> 12) &&& 7) < 7 := Nat.lt_trans hx34 hx47
          have hx27 : ((tok >>> 9) &&& 7) < 7 := Nat.lt_trans hx23 hx37
          have hx17 : ((tok >>> 6) &&& 7) < 7 := Nat.lt_trans hx12 hx27
          let fp : Fin 7 := ⟨(tok >>> 3) &&& 7, hp7⟩
          let f1 : Fin 7 := ⟨(tok >>> 6) &&& 7, hx17⟩
          let f2 : Fin 7 := ⟨(tok >>> 9) &&& 7, hx27⟩
          let f3 : Fin 7 := ⟨(tok >>> 12) &&& 7, hx37⟩
          let f4 : Fin 7 := ⟨(tok >>> 15) &&& 7, hx47⟩
          have np1 : fp ≠ f1 := Fin.ne_of_val_ne hpx1
          have np2 : fp ≠ f2 := Fin.ne_of_val_ne hpx2
          have np3 : fp ≠ f3 := Fin.ne_of_val_ne hpx3
          have np4 : fp ≠ f4 := Fin.ne_of_val_ne hpx4
          have n12 : f1 ≠ f2 := Fin.ne_of_val_ne (Nat.ne_of_lt hx12)
          have n23 : f2 ≠ f3 := Fin.ne_of_val_ne (Nat.ne_of_lt hx23)
          have n34 : f3 ≠ f4 := Fin.ne_of_val_ne (Nat.ne_of_lt hx34)
          have n13 : f1 ≠ f3 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans hx12 hx23))
          have n24 : f2 ≠ f4 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans hx23 hx34))
          have n14 : f1 ≠ f4 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans hx12 hx23) hx34))
          exact False.elim (false_of_sum3 (by unfold D; ring)
            (signOf_mul (checkLit_T_sign hreg hag np1 np2 n12 ha1) (checkLit_T_sign hreg hag np3 np4 n34 hb1))
            (signOf_mul (checkLit_T_sign hreg hag np3 np1 n13.symm ha2) (checkLit_T_sign hreg hag np2 np4 n24 hb2))
            (signOf_mul (checkLit_T_sign hreg hag np1 np4 n14 ha3) (checkLit_T_sign hreg hag np2 np3 n23 hb3)))
        · rw [if_neg hk2] at h
          by_cases hk3 : (kind == 3) = true
          · rw [if_pos hk3] at h
            simp only [Bool.and_eq_true, and_assoc] at h
            rcases h with ⟨hd6_raw, ha1, hb1, ha2, hb2, hL⟩
            have hbounds : ((tok >>> 3) &&& 7) < 7 ∧ ((tok >>> 6) &&& 7) < 7 ∧ ((tok >>> 9) &&& 7) < 7 ∧
                ((tok >>> 12) &&& 7) < 7 ∧ ((tok >>> 15) &&& 7) < 7 ∧ ((tok >>> 18) &&& 7) < 7 := by
              simp only [dist6, Bool.and_eq_true, decide_eq_true_eq] at hd6_raw
              tauto
            let fa : Fin 7 := ⟨(tok >>> 3) &&& 7, hbounds.1⟩
            let fb : Fin 7 := ⟨(tok >>> 6) &&& 7, hbounds.2.1⟩
            let fc : Fin 7 := ⟨(tok >>> 9) &&& 7, hbounds.2.2.1⟩
            let fd : Fin 7 := ⟨(tok >>> 12) &&& 7, hbounds.2.2.2.1⟩
            let fu : Fin 7 := ⟨(tok >>> 15) &&& 7, hbounds.2.2.2.2.1⟩
            let fw : Fin 7 := ⟨(tok >>> 18) &&& 7, hbounds.2.2.2.2.2⟩
            have hd6 : Distinct6 fa fb fc fd fu fw := distinct6_of_bool hd6_raw
            rcases hd6 with ⟨hab, hac, had, hau, haw, hbc, hbd, hbu, hbw, hcd, hcu, hcw, hdu, hdw, huw⟩
            have hd6_full : Distinct6 fa fb fc fd fu fw :=
              ⟨hab, hac, had, hau, haw, hbc, hbd, hbu, hbw, hcd, hcu, hcw, hdu, hdw, huw⟩
            exact False.elim (false_of_dl (by unfold L D; ring)
              (signOf_mul (checkLit_T_sign hreg hag hcd hbc.symm hbd.symm ha1)
                          (checkLit_T_sign hreg hag huw hau.symm haw.symm hb1))
              (signOf_mul (checkLit_T_sign hreg hag hcd.symm had.symm hac.symm ha2)
                          (checkLit_T_sign hreg hag huw hbu.symm hbw.symm hb2))
              (checkLit_L_sign hreg hag hd6_full hL))
          · rw [if_neg hk3] at h
            by_cases hk4 : (kind == 4) = true
            · rw [if_pos hk4] at h
              simp only [Bool.and_eq_true, checkProd3, and_assoc] at h
              rcases h with ⟨hd7_raw, ha1, hb1, ha2, hb2, ha3, hb3⟩
              have hbounds : ((tok >>> 3) &&& 7) < 7 ∧ ((tok >>> 6) &&& 7) < 7 ∧ ((tok >>> 9) &&& 7) < 7 ∧
                  ((tok >>> 12) &&& 7) < 7 ∧ ((tok >>> 15) &&& 7) < 7 ∧ ((tok >>> 18) &&& 7) < 7 ∧
                  ((tok >>> 21) &&& 7) < 7 := by
                simp only [dist7, dist6, Bool.and_eq_true, decide_eq_true_eq] at hd7_raw
                tauto
              let fa : Fin 7 := ⟨(tok >>> 3) &&& 7, hbounds.1⟩
              let fb : Fin 7 := ⟨(tok >>> 6) &&& 7, hbounds.2.1⟩
              let fc : Fin 7 := ⟨(tok >>> 9) &&& 7, hbounds.2.2.1⟩
              let fd : Fin 7 := ⟨(tok >>> 12) &&& 7, hbounds.2.2.2.1⟩
              let fi : Fin 7 := ⟨(tok >>> 15) &&& 7, hbounds.2.2.2.2.1⟩
              let fj : Fin 7 := ⟨(tok >>> 18) &&& 7, hbounds.2.2.2.2.2.1⟩
              let fk : Fin 7 := ⟨(tok >>> 21) &&& 7, hbounds.2.2.2.2.2.2⟩
              have hd7 : Distinct7 fa fb fc fd fi fj fk := distinct7_of_bool hd7_raw
              have hd_ij := hd7.1
              have hd_jk := distinct7_jk hd7
              have hd_ik := distinct7_ik hd7
              rcases hd7 with ⟨⟨hab, hac, had, hai, haj, hbc, hbd, hbi, hbj, hcd, hci, hcj, hdi, hdj, hij⟩,
                hka, hkb, _, _, _, _⟩
              exact False.elim (false_of_sum3 (by unfold L D; ring)
                (signOf_mul (checkLit_T_sign hreg hag hab.symm hbi hai ha1)
                            (checkLit_L_sign hreg hag hd_jk hb1))
                (signOf_mul (checkLit_T_sign hreg hag hab haj hbj ha2)
                            (checkLit_L_sign hreg hag hd_ik hb2))
                (signOf_mul (checkLit_T_sign hreg hag hab.symm hkb.symm hka.symm ha3)
                            (checkLit_L_sign hreg hag hd_ij hb3)))
            · rw [if_neg hk4] at h
              by_cases hk5 : (kind == 5) = true
              · rw [if_pos hk5] at h
                simp only [Bool.and_eq_true, and_assoc] at h
                rcases h with ⟨hd7_raw, hd1, hd2, hr1, hr2, hr3, hr4⟩
                have hbounds : ((tok >>> 3) &&& 7) < 7 ∧ ((tok >>> 6) &&& 7) < 7 ∧ ((tok >>> 9) &&& 7) < 7 ∧
                    ((tok >>> 12) &&& 7) < 7 ∧ ((tok >>> 15) &&& 7) < 7 ∧ ((tok >>> 18) &&& 7) < 7 ∧
                    ((tok >>> 21) &&& 7) < 7 := by
                  simp only [dist7, dist6, Bool.and_eq_true, decide_eq_true_eq] at hd7_raw
                  tauto
                let fa : Fin 7 := ⟨(tok >>> 3) &&& 7, hbounds.1⟩
                let fb : Fin 7 := ⟨(tok >>> 6) &&& 7, hbounds.2.1⟩
                let fc : Fin 7 := ⟨(tok >>> 9) &&& 7, hbounds.2.2.1⟩
                let fd : Fin 7 := ⟨(tok >>> 12) &&& 7, hbounds.2.2.2.1⟩
                let fi : Fin 7 := ⟨(tok >>> 15) &&& 7, hbounds.2.2.2.2.1⟩
                let fj : Fin 7 := ⟨(tok >>> 18) &&& 7, hbounds.2.2.2.2.2.1⟩
                let fk : Fin 7 := ⟨(tok >>> 21) &&& 7, hbounds.2.2.2.2.2.2⟩
                have hd7 : Distinct7 fa fb fc fd fi fj fk := distinct7_of_bool hd7_raw
                have hd_ij := hd7.1
                have hd_jk := distinct7_jk hd7
                have hd_ki := distinct6_swap3 (distinct7_ik hd7)
                rcases hd7 with ⟨⟨hab, hac, had, hai, haj, hbc, hbd, hbi, hbj, hcd, _, _, _, _, hij⟩,
                  _, _, _, _, hki, hkj⟩
                exact False.elim (false_of_rl (by unfold L D; ring)
                  (checkLit_T_sign hreg hag hcd hbc.symm hbd.symm hd1)
                  (checkLit_T_sign hreg hag hcd.symm had.symm hac.symm hd2)
                  (checkLit_L_sign hreg hag hd_jk hr1)
                  (checkLit_L_sign hreg hag hd_ki hr2)
                  (checkLit_L_sign hreg hag hd_ij hr3)
                  (checkLit_T_sign hreg hag hki.symm hij hkj hr4))
              · rw [if_neg hk5] at h
                by_cases hk6 : (kind == 6) = true
                · rw [if_pos hk6] at h
                  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
                  rcases h with ⟨hc12, hc23, hc34, hc4, hm1, hm2, hm3, hm4⟩
                  exact four_covers_le hc12 hc23 hc34 hc4
                    (checkCover_sound hreg hag hm1)
                    (checkCover_sound hreg hag hm2)
                    (checkCover_sound hreg hag hm3)
                    (checkCover_sound hreg hag hm4)
                · rw [if_neg hk6] at h
                  cases h

private theorem checkTop_sound
    (hall : ∀ idx < 183, ∀ {q : Fin 7 → ℚ × ℚ}, regular q →
      agrees q (chunkMeta idx).1 (chunkMeta idx).2 →
      4 ≤ Set.ncard (covers (turns q) (sides q)))
    {fuel stream km vm : Nat} {q : Fin 7 → ℚ × ℚ}
    (hreg : regular q)
    (h : (checkTop fuel stream km vm).1 = true)
    (hag : agrees q km vm) :
    4 ≤ Set.ncard (covers (turns q) (sides q)) := by
  induction fuel generalizing stream km vm with
  | zero => simp [checkTop] at h
  | succ fuel ih =>
    dsimp only [checkTop] at h
    let tok := stream &&& 0xFFFFFFFFFFFF
    let rest := stream >>> 48
    let kind := tok &&& 7
    by_cases hk0 : (kind == 0) = true
    · rw [if_pos hk0] at h
      by_cases hv_ok : (decide (((tok >>> 3) &&& 0xFF) < 140) && !(km.testBit ((tok >>> 3) &&& 0xFF))) = true
      · rw [if_pos hv_ok] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv_ok
        rcases hv_ok with ⟨_, hkm_f⟩
        set res1 := checkTop fuel rest (km ||| (1 <<< ((tok >>> 3) &&& 0xFF))) vm
        have h1_split : (if res1.1 = true then checkTop fuel res1.2 (km ||| (1 <<< ((tok >>> 3) &&& 0xFF))) (vm ||| (1 <<< ((tok >>> 3) &&& 0xFF))) else (false, 0)).1 = true := h
        by_cases hr1 : res1.1 = true
        · rw [if_pos hr1] at h1_split
          cases hval : varVal q ((tok >>> 3) &&& 0xFF)
          · exact ih hr1 (agrees_left hag hkm_f hval)
          · exact ih h1_split (agrees_right hag hval)
        · rw [if_neg hr1] at h1_split
          cases h1_split
      · rw [if_neg hv_ok] at h
        cases h
    · rw [if_neg hk0] at h
      by_cases hk7 : (kind == 7) = true
      · rw [if_pos hk7] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
        rcases h with ⟨hidx, hkm_eq, hvm_eq⟩
        rw [hkm_eq, hvm_eq] at hag
        exact hall ((tok >>> 3) &&& 0xFF) hidx hreg hag
      · rw [if_neg hk7] at h
        cases h


private def stream_0 : Nat := 0x70568b00000070668b000000305793000009ccd50407835b4909060000000001680783635909060000000003a80000000003b0000000b5e303000000000338000000b9d303000000000330000000b563030000000002c00000000001d800000000016000000070568b00000070668b00000030675300000079415b0783635909060000000003b00000000003a8000000b5e303000000000338000000b9d3030000000003300000000001d800000000016000000000010800000007342a00000070568b00000070668b000000306753000009ace5040783635109060000000001e00783635909060000000003b00000000003a8000000b5e303000000000338000000b9d303000000000330000000b953030000000002b80000000001d80000000001600000000001080000000000f00000000f441a0000000001000000002b46120000000000e80000000b56120000002f541a00000068c19b0000007064cb00000075419b078b635108fe000000f9415b0000000003b00000000003a8000000b9d303000000000330000000b953030000000002b80000000001e00000000001d80000002734220000000001000289715108fe0289817108fe0000000001000000000000e80000000001080000000000f00000000000d80000000ec41a0000000000f80000002ac6120000000000e000000068c15b0000007054cb00000079415b07835b4900fe0000000003b0000000f5419b0000000003a8000000b5e303000000000338000000b563030000000002c000000000016800000000016000000026b4220000000000f80281695900fe0281796900fe0000000000f80000000000e00000000f541a0000000001080000000f441a0000000001000000002b56120000000000f00000002b46120000000000e800000068c15b0000007054cb0000007064cb00000011e543000000784753007d4d33534e007d4d335b4e0000000003b0000000f8c753000000000458000000d1e54b0000000004400000000003e00000000003c8000000d067530000000003a8000000b5e303000000000338000000b563030000000002c0000000b953030000000002b80000000001e0000000e447930000000001a0000000000168000000000160000000e4475300000000012800000027342a0000000001080000007054cb0000007064cb00000059511b00000011d583007d4d33534e000000d1d58b000000000458000000b9531b0000000004400000000003e00000000003c8000000f9415b0000000003b0000000d067530000000003a8000000b563030000000002c0000000b953030000000002b80000000001e0000000e447930000000001a0000000000168000000e447530000000001280000007054cb00000068c19b0000007064cb00000059511b00000011d583007d4d33534e007d4d3363560000000003a8000000d1d58b000000000458000000b9531b0000000004400000000003e00000000003c8000000d057930000000003b0000000b9d303000000000330000000b563030000000002c0000000b953030000000002b80000000001e00000000001d8000000e447930000000001a0000000000168000000e447530000000001280000000001080000000000f00000002734220000000001000000000b58120000002f54220000007054cb00000068c19b00000011d58301ad3349715601ad336171560000000003a8000000d1d58b0000000004580000000003e0000000b9d303000000000330000000b563030000000002c00000000001d8000000000168000000e44753000000000128000000006b1900000019d503000000746713002d3d218176000000f4e713000000000438000000d9d50b0000000004200000000003c00000000003a8000000e46753000000000210000000e467130000000001980000000001080000000001000000000001100000000000f00000000000e800000026b4220000000000f800000068c15b0000007064cb00000011e54301ad4b51695e01ad4b59695e0000000003b0000000d1e54b0000000004400000000003c8000000b5e303000000000338000000b953030000000002b80000000001e0000000e447930000000001a000000000016000000015e50300000059511b002d5549796e000000b9531b000000000440000000d5e50b0000000004280000000003c80000000003b0000000e45793000000000218000000e447930000000001a00000000000f800000027342a0000000001080000002734220000000001000000002b58120000000000f002a9716959560000000b581a00000000010000000074650b00000015c38300000015c583002d1c816956000006ac650c0000000001c8002d1c896956000000000428000000d5c58b0000000004500000000003d80000000003600000000002d0000000b5c283000000000138000000e4571300000000012000000074650b00000074670b00000015c38300000074671300000015c58300000050e7530005251c9486000006ac650c0000000001c80005251c948e000000000428000000d5c58b000000000450000000f4e7130000000004380000000004200000000003d80000000003c00000000003600000000003480000000002d0000000b9c2830000000001b0000000e46713000000000198000000b5c283000000000138000000e457130000000001200000000001000000000000f800000027342a00000000010802a9716959560000000b581a00000078550b00000019c34300000019c543002d2479715e000006cc550c000000000150002d2491715e000000000420000000d9c54b0000000004380000000003c00000000003480000000002e8000000b9c2830000000001b0000000e4671300000000019800000000010800000000010000000015c38300000015c58300000019435b002d1c896956000000d5c58b0000000004500000000004280000000003d8000000000360000000b5c283000000000138000000e457130000000001200000002b581a00000000010800000074670b00000015c38300000074671300000015c58300000050e75300000019435b0005251c948e000000d5c58b000000000450000000f4e7130000000004380000000004280000000004200000000003d80000000003c0000000000360000000000348000000b9c2830000000001b0000000e46713000000000198000000b5c283000000000138000000e4571300000000012000000078550b00000019c34300000078570b00000019c54300000078571300000050d7930005251c8c7e000006cc550c0000000001500005251c948e000000000420000000f8d713000000000450000000d9c54b0000000004380000000004280000000003d80000000003c00000000003600000000003480000000002e8000000b9c2830000000001b0000000e46713000000000198000000b5c283000000000138000000e457130000000001200000000001080000000001000000000000f80000000000f00000000000e80000000000e00000000000d80000000000d0
private theorem chunk_ok_0 :
    (checkStream 427 stream_0 0x3ffffff 0x7fff).1 = true := by
  decide +kernel

private def stream_1 : Nat := 0x4571300000070568b00000004671300000070668b00000030579300000079c54b00000018d713000009ccd504057d251b5b4e000000000168057d251b635e0000000003a80000000004500000000004380000009857130000000003d8000000b9c5430000000003c00000000003b0000000b5e303000000000338000000b9d303000000000330000000b563030000000002c00000000001d800000000019800000000016000000000012000000004571300000070568b00000004671300000070668b00000030675300000079415b00000014e71300000075c58b057d251b635e000000000450000000000438000000b5c5830000000003d80000009467130000000003c00000000003b00000000003a8000000b5e303000000000338000000b9d3030000000003300000000001d80000000001980000000001600000000001200000000001080000000b581a00000004571300000070568b00000079415b00000075c58b05a51b598156000000000450000000b5c5830000000003d80000000003b0000000b5e30300000000033800000000016000000000012000000000010800000000010000000004671300000070668b00000079c54b000009ccd50405a52349795e00000000016805a52361795e0000000003a8000000000438000000b9c5430000000003c0000000b9d303000000000330000000b563030000000002c00000000001d80000000001980000002b581a0000000001080281817959560000000001000000000000f800000007342a00000004571300000070568b00000004671300000070668b00000030675300000014e71300000075c58b000009ace504057d251b63560000000001e0057d251b635e0000000003b0000000000450000000000438000000b5c5830000000003d80000009467130000000003c00000000003a8000000b5e303000000000338000000b9d303000000000330000000b953030000000002b80000000001d800000000019800000000016000000000012000000004571300000070568b00000075c58b000009ace50405a51b5181560000000001e005a51b5981560000000003b0000000000450000000b5c5830000000003d8000000b5e303000000000338000000b953030000000002b80000000001600000000001200000000001000000002b581a0281817959560000000001000000000000f80000000001080000000000f00000000b581200000007342200000007342a00000004479300000004579300000075e50b00000039531b052d55498176000000000440000000000428000000d9511b0000000003c8000000b5e5030000000003b00000000002180000000001a000000004479300000019434300000078570b00000071e54b04254c81815e04254c89815e000000000428000000000440000000b1e5430000000003c80000000003600000000002d0000000b942c30000000001c80000000001a0000000b0a15b0000000001380000000000f80000000001080000000001000000000000f00000000000e800000006b42200000004671300000004675300000079d50b00000014e713052d3d21796e0000000004380000000004200000009467130000000003c0000000b9d5030000000003a800000000021000000000019800000000eb1900000000010800000004475300000015438300000074670b00000071d58b042534797956042534917956000000000420000000000458000000b1d5830000000003e00000000003480000000002e8000000b0a19b0000000001b0000000b542c30000000001500000000001280000000001000000000f54220000000001100000002b58120000000000f000000007342200000004475300000004479300000074650b00000015438300000074670b00000039531b00000071d58b05054d34847e05054d349486000000000420000000000458000000000440000000b0d793000000000428000000b1d5830000000003e0000000d9511b0000000003c80000000003480000000002e80000000002d0000000b942c30000000001c8000000b0a19b0000000001b00000000001a0000000b542c300000000015000000000012800000004475300000004479300000074650b00000015438300000039531b00000071d58b05054d34847e00000000045800000000044000000099435b000000000428000000b0e753000000000420000000b1d5830000000003e0000000d9511b0000000003c80000000002e80000000002d0000000b942c30000000001c80000000001a0000000b542c300000000015000000000012800000000010800000007342a00000004475300000004479300000019434300000078550b00000078570b00000071e54b00000018c75305054d34847e05054d348c7e000000000428000000000458000000000440000000b0e7530000000004200000009847530000000003e0000000b1e5430000000003c80000000003600000000002e80000000002d0000000b942c30000000001c80000000001a0000000b542c3000000000150000000b0a15b0000000001380000000001280000000001080000000000f00000000001000000000000e80000000000f80000000000e00000000b46120000000b56120000002f441a0000002f541a02a9817100fe0229815900fe0000000000f800000006b42200000078550b00000078570b00000019435b002c8c7900fe00000000042800000095439b0000000004200000000003600000000002e8000000b542c3000000000150000000b0a15b0000000001380000000000f80000000000e00000000001080000000001000000000000f00000000000e80000000000d80000000ac6120000002ec41a02a1796908fe0221795108fe00000000010000000007342200000074650b00000074670b00000015439b0024948108fe00000099435b0000000004280000000004200000000003480000000002d0000000b942c30000000001c8000000b0a19b0000000001b00000000001000000000000e80000000f541a0000000001080000002b56120000000000f00000000b46120000002f441a00000074650b00000074670b00000015c38300000050e753002c94810906000006ac650c0000000001c8002c948909060000000004280000000004200000000003600000000003480000000002d0000000b9c2830000000001b0000000b5c28300000000013800000027342a00000000010800000074670b00000015c38300000050e75300000019435b002c94890906000000000428000000000420000000000360000000000348000000b9c2830000000001b0000000b5c28300000000013800000078550b00000019c34300000078570b00000050d793002c8c790906000006cc550c000000000150002c948909060000000004200000000004280000000003600000000003480000000002e8000000b9c2830000000001b0000000b5c2830000000001380000000001080000000000f00000000001000000000000e80000000000d80000000000f80000000000e00000000000d0
private theorem chunk_ok_1 :
    (checkStream 427 stream_1 0x3ffffff 0x2007fff).1 = true := by
  decide +kernel

private def stream_2 : Nat := 0x4571300000070568b00000004671300000070668b00000030579300000079c54b00000018d713000009ccd504057d251b5b4e000000000168057d251b635e0000000003a80000000004500000000004380000009857130000000003d8000000b9c5430000000003c00000000003b0000000b5e303000000000338000000b9d303000000000330000000b563030000000002c00000000001d80000000001980000000001600000000001200000000b581a00000000010000000004671300000070668b00000079c54b000009ccd50405a52349795e00000000016805a52361795e0000000003a8000000000438000000b9c5430000000003c0000000b9d303000000000330000000b563030000000002c00000000001d80000000001980281817959560000000001000000000000f80000000b58120000000000e800000006b42200000004671300000004675300000079d50b00000014e713052d3d21796e0000000004380000000004200000009467130000000003c0000000b9d5030000000003a800000000021000000000019800000004475300000015438300000074670b00000071d58b042534797956042534917956000000000420000000000458000000b1d5830000000003e00000000003480000000002e8000000b0a19b0000000001b0000000b542c300000000015000000000012800000000010000000007342200000004475300000004479300000074650b00000015438300000074670b00000014c79300000071d58b05054d34847e05054d349486000000000420000000000458000000000440000000b0d793000000000428000000b1d5830000000003e0000000d9511b0000000003c80000000003480000000002e80000000002d0000000b942c30000000001c8000000b0a19b0000000001b00000000001a0000000b542c30000000001500000000001280000000001000000000000e80000000000f80000000000e00000000b56120000000000d80000000ac6120000002ec41a02a1796908fe0221795108fe00000000010000000007342200000074650b00000074670b00000015439b0024948108fe00000099435b0000000004280000000004200000000003480000000002d0000000b942c30000000001c8000000b0a19b0000000001b00000000001000000000000e80000000b46120000002f441a00000074650b00000074670b00000015c38300000050e753002c94810906000006ac650c0000000001c8002c948909060000000004280000000004200000000003600000000003480000000002d0000000b9c2830000000001b0000000b5c2830000000001380000000001000000000000e80000000000d80000000000f80000000000e00000000000d000000070568b00000070668b000000305793000009ccd50407835b4909060000000001680783635909060000000003a80000000003b0000000b5e303000000000338000000b9d303000000000330000000b563030000000002c00000000001d80000000001600000000f441a0000000001000000000ec41a0000000000f80000000b56120000000000d80000002ac6120000000000e000000068c15b0000007054cb00000079415b07835b4900fe0000000003b0000000f5419b0000000003a8000000b5e303000000000338000000b563030000000002c000000000016800000000016000000026b4220000000000f80281695900fe0281796900fe0000000000f80000000000e00000000f441a0000000001000000002b46120000000000e800000068c15b0000007054cb0000007064cb00000011e543000000784753007d4d33534e007d4d335b4e0000000003b0000000b5631b000000000458000000d1e54b0000000004400000000003e00000000003c8000000d067530000000003a8000000b5e303000000000338000000b563030000000002c0000000b953030000000002b80000000001e0000000e447930000000001a0000000000168000000000160000000e447530000000001280000000b581a00000000010000000026b4220000000000f80000000b58120000000000e800000068c15b0000007064cb00000011e54301ad4b51695e01ad4b59695e0000000003b0000000d1e54b0000000004400000000003c8000000b5e303000000000338000000b953030000000002b80000000001e0000000e447930000000001a000000000016000000015e50300000059511b002d5549796e000000f4c793000000000440000000d5e50b0000000004280000000003c80000000003b0000000e45793000000000218000000e447930000000001a00000000000f800000027342200000000010002a9716959560000000b581a00000000010000000074650b00000015c38300000015c583002d1c816956000006ac650c0000000001c8002d1c896956000000000428000000d5c58b0000000004500000000003d80000000003600000000002d0000000b5c283000000000138000000e4571300000000012000000074650b00000074670b00000015c38300000074671300000015c58300000050e7530005251c9486000006ac650c0000000001c80005251c948e000000000428000000d5c58b000000000450000000f4e7130000000004380000000004200000000003d80000000003c00000000003600000000003480000000002d0000000b9c2830000000001b0000000e46713000000000198000000b5c283000000000138000000e457130000000001200000000001000000000000f80000000000e80000000000e00000000000d80000000000d00000000000c800000027322a00000000010800000027222a0000000000f0
private theorem chunk_ok_2 :
    (checkStream 343 stream_2 0x1ffffff 0x1007fff).1 = true := by
  decide +kernel

private def stream_3 : Nat := 0x4571300000070568b00000004671300000070668b0000000d630300000004675300000011634300000030579300000035439b00000079c54b00000e88578c055d3d251b5e057d251b635e0000000003a8000000000450000009ccd50405753d234b3e000000000168047524db633e047524f3633e0000000004500000000003a8000000000338000009ad630405053d24e4de05053d24f4e6000000000450047524e3634e000001ccd5040000000001680000000003a80000000003380000000002c0000000b8c7530000000004580000000004380000000004200000009857130000000003d8000000b9c5430000000003c00000000003b0000000b9d3030000000003300000000002d8000000b562c3000000000248000000b8a15b0000000002300000000002100000000001e80000000001d8000000b162c30000000001d000000000019800000000016000000000012000000004671300000070668b0000000d630300000004675300000011634300000015e30300000035439b00000079c54b05153d24db3e047524db633e0000000003a805053d24e4de041d24e4db660000000003a80000000002c000000095631b000000000458000000b8d713000000000450000000000438000000000420000000b9c5430000000003c0000000000338000000b9d3030000000003300000000002d8000000b562c30000000002480000000002100000000001e80000000001d8000000b162c30000000001d00000000001980000000000f800000006b42200000004671300000004675300000015630300000058d11300000058d11b00000079d50b00000014e71305053d24e4de05053d24ecde000000000458000000b8d7130000000004500000000004380000000004200000009467130000000003c0000000b9d5030000000003a80000000003500000000002d80000000002c0000000b562c3000000000248000000000210000000b162c30000000001d0000000b8a11b0000000001b80000000001980000000000f80000000000e00000000ac6120000002ec41a00000004671300000058d11300000014e713042524d908fe00000091635b0000000004500000000004380000009467130000000003c00000000002d8000000b162c30000000001d00000000001980000000000f80000000000e00000000000d00000000b46120000000000d800000070568b00000070668b00000004675300000030579300000035439b00000011635b05853b5909060783635909060000000003a8000001ad63040104f33909060000000001e80000000003380184e35909060004f4e109060000000003380000000002c000000095631b0000000004580000000004500000000004200000000003b0000000b9d303000000000330000000b562c3000000000248000000b8a15b0000000002300000000002100000000001d80000000001600000000ec41a0000000000f80000000b56120000000000d80000002ac6120000000000e000000068c15b0000007054cb00000011e34300000079415b00000078475300000058d71307835b4900fe0184f34900fe00000000033807835b3900fe000009ad63040000000001e8000534f100fe0004f4e900fe0000000004580000000003380000000002c00000000004500000000003e00000000003b0000000f5419b0000000003a8000000000350000000b5e283000000000230000000b1e2830000000001b8000000000168000000000160000000e4475300000000012800000026b4220000000000f800000068c15b00000011e34300000079415b00000058d71300000015631b0184eb5900fe0004f4e900fe0000000003380000000004580000000004500000000003b0000000000350000000b5e283000000000230000000b1e2830000000001b800000000016000000015e30300000058d11b00000078571300000058c75300051ce900fe0004f4e900fe0000000004500000000004580000000003d8000000000350000000000338000000b5e283000000000230000000b1e2830000000001b8000000e457130000000001200000000000f80000000000e000000068c15b0000007054cb0000007064cb00000011e34300000011e54300000078475300000058d713007d4d33534e007d4ceb534e000000000458007d554b5b4e0000000003b0000001ad6304000000000338007d4d33533e007d4ceb533e000000000458007d554b5b3e0000000003b0000001c8d7040005554d34f60005554cf4ee0000000004580000000003b00000000003380000000002c0000000000450000000d1e54b000000000440000000f0d7930000000004280000000003e00000000003c8000000d067530000000003a8000000000350000000b953030000000002b8000000b5e283000000000230000000e45793000000000218000000d0358b0000000001e80000000001e0000000b1e2830000000001b8000000e447930000000001a0000000000168000000000160000000e4475300000000012800000026b4220000000000f800000068c15b0000007064cb00000015630300000011e34300000011e54300000058d71300000015631b007d4ceb533e007d4ceb5b3e0000000003b0000001c8d7040005554cf4ee0000000003b0000000000338000000000458000000000450000000d1e54b000000000440000000f0d7930000000004280000000003c80000000003500000000002c0000000b953030000000002b8000000b5e283000000000230000000e45793000000000218000000d0358b0000000001e80000000001e0000000b1e2830000000001b8000000e447930000000001a000000000016000000015e30300000058d11b00000015e50300000059511b00000078571300000058c7530005554d1cee0005554cf4ee000000000450000000000458000000f4c793000000000440000000d5e50b0000000004280000000003d80000000003c80000000003b0000000000350000000000338000000b5e283000000000230000000e45793000000000218000000b1e2830000000001b8000000e447930000000001a0000000e457130000000001200000000000f80000000000e00000000000d80000000000d00000000000c800000027322a00000000010800000027222a0000000000f00000002732220000000001000000002722220000000000e80000002b580a0000000000c0
private theorem chunk_ok_3 :
    (checkStream 387 stream_3 0xffffff 0x807fff).1 = true := by
  decide +kernel

private def stream_4 : Nat := 0x26a222
private theorem chunk_ok_4 :
    (checkStream 1 stream_4 0x107fffff 0x407fff).1 = true := by
  decide +kernel

private def stream_5 : Nat := 0x26b222
private theorem chunk_ok_5 :
    (checkStream 1 stream_5 0x907fffff 0x10407fff).1 = true := by
  decide +kernel

private def stream_6 : Nat := 0x70568b00000070668b00000004675300000030579300000010e75305853b5909060783635909060000000003a80000000004200000000003b0000000b5e303000000000338000000d0674b0000000003300000000002100000000001d800000000016000000070568b00000070668b00000030675300000079415b00000011539b0783635909060184c35909060000000003300000000004380000000003b00000000003a8000000b5e303000000000338000000b4a19b0000000002280000000001d800000000016000000000010800000007342a00000070568b00000070668b00000004579300000030675300000039435b00000011539b0585536109060783635909060000000003b0000001cd53040104c33109060000000001700000000003300184b36109060004c4b109060000000003300000000002b800000099531b0000000004400000000004380000000004280000000003a8000000b5e303000000000338000000b952c3000000000240000000b4a19b0000000002280000000002180000000001d80000000001600000000001080000000000f00000000f441a0000000001000000002b46120000000000e80000000b56120000002f541a00000068c19b0000007064cb00000011d38300000075419b00000059511b00000054e713078b635108fe018cc35108fe000000000330078b633108fe000009cd5304000000000170000d4cc108fe000cc4b908fe0000000004400000000003300000000002b80000000004380000000003c8000000f9415b0000000003b00000000003a8000000000368000000b9d2830000000002280000000001e00000000001d8000000e447930000000001a0000000b1d28300000000014000000027342200000000010000000068c19b00000011d38300000075419b00000054e71300000019531b018cbb6108fe000cc4b908fe0000000003300000000004400000000004380000000003a8000000000368000000b9d2830000000002280000000001d8000000b1d28300000000014000000019d30300000078474b00000074671300000054c793000d24b908fe000cc4b908fe0000000004380000000004400000000003c0000000000368000000000330000000b9d283000000000228000000e46713000000000198000000b1d2830000000001400000000001000000000000e80000000001080000000000f00000000000d800000068c15b0000007054cb00000079415b07835b4900fe0000000003b0000000f5419b0000000003a8000000b5e303000000000338000000b563030000000002c00000000001680000000001600000000f541a0000000001080000000f441a0000000001000000002b56120000000000f000000068c15b0000007054cb0000007064cb00000011e543000000784753007d4d33534e007d4d335b4e0000000003b0000000f8c753000000000458000000d1e54b0000000004400000000003e00000000003c8000000d067530000000003a8000000b5e303000000000338000000b563030000000002c0000000d0654b0000000002b80000000001e0000000e447930000000001a0000000000168000000000160000000e4475300000000012800000027342a0000000001080000007054cb0000007064cb00000011d38300000059511b00000011d583007d4d33534e007d34bb534e000000000440007d4d334b36007d34bb4b360000000004400000000002b8000000d1d58b0000000004580000000003e00000000003c8000000f9415b0000000003b0000000d067530000000003a8000000000368000000d0674b000000000330000000b563030000000002c00000000001e0000000e447930000000001a0000000d0354b000000000170000000000168000000b1d283000000000140000000e447530000000001280000007054cb00000068c19b0000007064cb00000011d38300000059511b00000011d58300000054e713007d4d33534e007d34bb534e000000000440007d3d3363560000000003a8000001cd5304000000000330007d4d334b36007d34bb4b36000000000440007d3d3363360000000003a8000001a8e70400054d3d34c600053d34c4be0000000004400000000003a80000000003300000000002b8000000d1d58b000000000458000000000438000000f0e7530000000004200000000003e00000000003c8000000d057930000000003b0000000000368000000b563030000000002c0000000b9d283000000000228000000e467530000000002100000000001e00000000001d8000000e447930000000001a0000000d0354b000000000170000000000168000000b1d283000000000140000000e447530000000001280000000001080000000000f0000000273422000000000100000000006b110000007054cb00000019530300000011d38300000011d58300000019531b007d34bb4b36000000d1d58b0000000004580000000004400000000003e0000000d067530000000003a8000000000368000000d0674b000000000330000000b563030000000002c00000000002b8000000d0354b000000000170000000000168000000b1d283000000000140000000e447530000000001280000007054cb00000068c19b00000019530300000011d38300000011d58300000054e71300000019531b007d34bb4b36007d34bb63360000000003a8000001a8e70400053d34c4be0000000003a8000000000330000000d1d58b000000000458000000000440000000000438000000f0e7530000000004200000000003e0000000000368000000b563030000000002c00000000002b8000000b9d283000000000228000000e467530000000002100000000001d8000000d0354b000000000170000000000168000000b1d283000000000140000000e44753000000000128000000000108000000006b1900000019d30300000078474b00000019d50300000074671300000078475300000054c79300053d3524be00053d34c4be000000000438000000f8c753000000000458000000000440000000d9d50b0000000004200000000003e00000000003c00000000003a8000000000368000000000330000000b9d283000000000228000000e46753000000000210000000e46713000000000198000000b1d283000000000140000000e447530000000001280000000001080000000001000000000000f00000000000e80000000000d80000000000d0
private theorem chunk_ok_6 :
    (checkStream 389 stream_6 0x493ffffff 0x90407fff).1 = true := by
  decide +kernel

private def stream_7 : Nat := 0x4571300000070568b00000004671300000070668b00000004675300000030579300000010e75300000079c54b00000018d713055d3d251b5e057d251b635e0000000003a80000000004500000000004380000000004200000009857130000000003d8000000b9c5430000000003c00000000003b0000000b5e303000000000338000000d0674b0000000003300000000002100000000001d800000000019800000000016000000000012000000004571300000070568b0000000d530300000004671300000070668b00000011538300000030675300000079415b00000075c58b00000e88674c057d251b635e00000000043804751cab5b3604751cc35b36000000000438000000000330000000000450000000b5c5830000000003d80000009467130000000003c00000000003b00000000003a8000000b5e3030000000003380000000002f0000000d0654b0000000002b8000000b4a19b0000000002280000000001d8000000000198000000000170000000000160000000b152c3000000000158000000000120000000000108000000006b1900000004571300000070568b0000000d530300000011538300000019d30300000079415b00000075c58b04751cab5b36000000000450000000b4e713000000000438000000b5c5830000000003d80000000003b0000000b5e3030000000003380000000003300000000002f0000000d0654b0000000002b8000000000170000000000160000000b152c300000000015800000000012000000000010800000000010000000007342a00000004571300000070568b0000000d530300000004671300000070668b00000004579300000011538300000030675300000039435b00000075c58b00000e88674c055d55251b66057d251b635e0000000003b0000000000438000009ace5040575551b53360000000001e004751cab5b3604751cc35b360000000004380000000003b0000000000330000009cd53040505551cb4ae0505551cc4b600000000043804751cb35b56000001ace5040000000001e00000000003b00000000003300000000002b8000000000450000000b4c793000000000440000000000428000000b5c5830000000003d80000009467130000000003c00000000003a8000000b5e3030000000003380000000002f0000000b952c3000000000240000000b4a19b0000000002280000000002180000000001d8000000000198000000000170000000000160000000b152c300000000015800000000012000000004571300000070568b0000000d530300000004579300000011538300000019d30300000039435b00000075c58b0515551cab3604751cab5b360000000003b00505551cb4ae041d1cb4ab5e0000000003b00000000002b800000000045000000099531b000000000440000000b4e713000000000438000000000428000000b5c5830000000003d8000000b5e3030000000003380000000003300000000002f0000000b952c3000000000240000000000218000000000170000000000160000000b152c30000000001580000000001200000000001000000000001080000000000f0000000006b11000000073422000000006b1900000004571300000004579300000019530300000078454b00000078474b00000075e50b00000018d7130505551cb4ae0505551cbcae000000000440000000000450000000b4e7130000000004380000000004280000009857130000000003d8000000b5e5030000000003b00000000003680000000002f00000000002b8000000b952c3000000000240000000000218000000b152c3000000000158000000b4a11b0000000001400000000001200000000001080000000001000000000000f00000000000e80000000b46120000002f441a000000006b1900000078454b00000078474b00000019531b002cbca900fe00000000044000000091539b0000000004380000000003680000000002f0000000b152c3000000000158000000b4a11b0000000001400000000001080000000001000000000000e80000000000d80000000ac6120000000000d0
private theorem chunk_ok_7 :
    (checkStream 249 stream_7 0x493ffffff 0x92407fff).1 = true := by
  decide +kernel

private def stream_8 : Nat := 0x2f5222
private theorem chunk_ok_8 :
    (checkStream 1 stream_8 0x491ffffff 0x490407fff).1 = true := by
  decide +kernel

private def stream_9 : Nat := 0xb580a
private theorem chunk_ok_9 :
    (checkStream 1 stream_9 0x91ffffff 0x91407fff).1 = true := by
  decide +kernel

private def stream_10 : Nat := 0x272222
private theorem chunk_ok_10 :
    (checkStream 1 stream_10 0xb0ffffff 0x90c07fff).1 = true := by
  decide +kernel

private def stream_11 : Nat := 0x273222
private theorem chunk_ok_11 :
    (checkStream 1 stream_11 0x1b0ffffff 0xb0c07fff).1 = true := by
  decide +kernel

private def stream_12 : Nat := 0x4571300000070568b00000004671300000070668b00000004675300000030579300000010e75300000079c54b00000031635b055d3d251b5e057d251b635e0000000003a80000000004500000000004380000000004200000009857130000000003d8000000b9c5430000000003c00000000003b0000000f8c15b000000000338000000d0674b0000000003300000000002100000000001d800000000019800000000016000000000012000000004571300000070568b0000000d530300000004671300000070668b00000011538300000030675300000079415b00000075c58b00000e88674c057d251b635e00000000043804751cab5b3604751cc35b36000000000438000000000330000000000450000000b5c5830000000003d80000009467130000000003c00000000003b00000000003a8000000d0578b0000000003380000000002f0000000d0654b0000000002b8000000b4a19b0000000002280000000001d8000000000198000000000170000000000160000000b152c300000000015800000000012000000000010800000007342a00000004571300000070568b0000000d530300000004671300000070668b00000004579300000011538300000030675300000010d79300000075c58b00000e88674c055d55251b66057d251b635e0000000003b0000000000438000009ace5040575551b53360000000001e004751cab5b3604751cc35b360000000004380000000003b0000000000330000009cd53040505551cb4ae0505551cc4b600000000043804751cb35b56000001ace5040000000001e00000000003b00000000003300000000002b8000000000450000000b4c793000000000440000000000428000000b5c5830000000003d80000009467130000000003c00000000003a8000000d0578b0000000003380000000002f0000000b952c3000000000240000000b4a19b0000000002280000000002180000000001d8000000000198000000000170000000000160000000b152c30000000001580000000001200000000001080000000000f00000000b46120000000000d80000000ac6120000000000d000000070568b00000070668b00000004675300000030579300000010e75305853b5909060783635909060000000003a80000000004200000000003b0000000f8c15b000000000338000000d0674b0000000003300000000002100000000001d800000000016000000070568b00000070668b00000030675300000079415b00000011539b0783635909060184c35909060000000003300000000004380000000003b00000000003a8000000d0578b000000000338000000b4a19b0000000002280000000001d800000000016000000000010800000007342a00000070568b00000070668b00000004579300000030675300000010d79300000011539b0585536109060783635909060000000003b0000001cd53040104c33109060000000001700000000003300184b36109060004c4b109060000000003300000000002b800000099531b0000000004400000000004380000000004280000000003a8000000d0578b000000000338000000b952c3000000000240000000b4a19b0000000002280000000002180000000001d80000000001600000000001080000000000f00000000b56120000002f541a00000068c19b0000007064cb00000011d38300000075419b00000059511b00000054e713078b635108fe018cc35108fe000000000330078b633108fe000009cd5304000000000170000d4cc108fe000cc4b908fe0000000004400000000003300000000002b80000000004380000000003c8000000f9415b0000000003b00000000003a8000000000368000000b9d2830000000002280000000001e00000000001d8000000e447930000000001a0000000b1d2830000000001400000000001080000000000f00000000000d800000068c15b0000007054cb00000079415b07835b4900fe0000000003b0000000f5419b0000000003a8000000f8c15b000000000338000000f8c1530000000002c00000000001680000000001600000000f541a0000000001080000002b56120000000000f000000068c15b0000007054cb0000007064cb00000011e543000000784753007d4d33534e007d4d335b4e0000000003b0000000f8c753000000000458000000d1e54b0000000004400000000003e00000000003c8000000d067530000000003a8000000f8c15b000000000338000000f8c1530000000002c0000000d0654b0000000002b80000000001e0000000e447930000000001a0000000000168000000000160000000e4475300000000012800000027342a0000000001080000007054cb0000007064cb00000011d38300000059511b00000011d583007d4d33534e007d34bb534e000000000440007d4d334b36007d34bb4b360000000004400000000002b8000000d1d58b0000000004580000000003e00000000003c8000000f9415b0000000003b0000000d067530000000003a8000000000368000000d0674b000000000330000000d0558b0000000002c00000000001e0000000e447930000000001a0000000d0354b000000000170000000000168000000b1d283000000000140000000e447530000000001280000007054cb00000068c19b0000007064cb00000011d38300000059511b00000011d58300000054e713007d4d33534e007d34bb534e000000000440007d3d3363560000000003a8000001cd5304000000000330007d4d334b36007d34bb4b36000000000440007d3d3363360000000003a8000001a8e70400054d3d34c600053d34c4be0000000004400000000003a80000000003300000000002b8000000d1d58b000000000458000000000438000000f0e7530000000004200000000003e00000000003c8000000d057930000000003b0000000000368000000d0558b0000000002c0000000b9d283000000000228000000e467530000000002100000000001e00000000001d8000000e447930000000001a0000000d0354b000000000170000000000168000000b1d283000000000140000000e447530000000001280000000001080000000000f00000000000d80000000000d00000000000c8
private theorem chunk_ok_12 :
    (checkStream 377 stream_12 0x1b1ffffff 0x1b0c07fff).1 = true := by
  decide +kernel

private def stream_13 : Nat := 0x4571300000070568b00000004671300000070668b0000000d630300000004675300000011634300000030579300000010e75300000079c54b00000e88578c055d3d251b5e057d251b635e0000000003a8000000000450000009ccd50405753d234b3e000000000168047524db633e047524f3633e0000000004500000000003a8000000000338000009ad630405053d24e4de05053d24f4e6000000000450047524e3634e000001ccd5040000000001680000000003a80000000003380000000002c0000000b8c7530000000004580000000004380000000004200000009857130000000003d8000000b9c5430000000003c00000000003b0000000d0674b0000000003300000000002d8000000b562c3000000000248000000b8a15b0000000002300000000002100000000001e80000000001d8000000b162c30000000001d00000000001980000000001600000000001200000000b46120000000000d80000000ac6120000000000d000000070568b00000070668b00000004675300000030579300000010e75300000011635b05853b5909060783635909060000000003a8000001ad63040104f33909060000000001e80000000003380184e35909060004f4e109060000000003380000000002c000000095631b0000000004580000000004500000000004200000000003b0000000d0674b000000000330000000b562c3000000000248000000b8a15b0000000002300000000002100000000001d80000000001600000000b56120000000000d800000068c15b0000007054cb00000011e34300000079415b00000078475300000058d71307835b4900fe0184f34900fe00000000033807835b3900fe000009ad63040000000001e8000534f100fe0004f4e900fe0000000004580000000003380000000002c00000000004500000000003e00000000003b0000000f5419b0000000003a8000000000350000000b5e283000000000230000000b1e2830000000001b8000000000168000000000160000000e4475300000000012800000068c15b0000007054cb0000007064cb00000011e34300000011e54300000078475300000058d713007d4d33534e007d4ceb534e000000000458007d554b5b4e0000000003b0000001ad6304000000000338007d4d33533e007d4ceb533e000000000458007d554b5b3e0000000003b0000001c8d7040005554d34f60005554cf4ee0000000004580000000003b00000000003380000000002c0000000000450000000d1e54b000000000440000000f0d7930000000004280000000003e00000000003c8000000d067530000000003a8000000000350000000d0654b0000000002b8000000b5e283000000000230000000e45793000000000218000000d0358b0000000001e80000000001e0000000b1e2830000000001b8000000e447930000000001a0000000000168000000000160000000e447530000000001280000000000d80000000000d00000000000c800000027322a00000000010800000027222a0000000000f0
private theorem chunk_ok_13 :
    (checkStream 185 stream_13 0x1b1ffffff 0x1b1c07fff).1 = true := by
  decide +kernel

private def stream_14 : Nat := 0x19c44300000068c19b0000000d630300000019d4430000001163430000001662c300000078c15b0000001ac4c30000001a54c300000059d50b00000031539b05153d24db3e047524db633e0000000003a80555233af2ee0000000001d00000048c558c00000000024805053d24e4de041d24e4db660000000003a8000003b162c4000000000248045524e2f2ee05553d22faf605d52362faf60000000003a80000000002480000000001d00000000002c0000000b8c753000000000458000000d1635b000000000450000000000438000000000420000000b9c5430000000003c0000000000390000000000388000000000338000000f4c19b0000000003300000000003200000000002d80000000002100000000001e80000000001d8000000000198000000b152c3000000000158000000b542c30000000001500000000ac6120000000000d00000001162c300000068c19b00000058c0d300000019d4430000001662c300000078c15b0000001a54c300000059d50b05033ae9110605033af911060000000002480104e2e9110600000c8c558c00000000045805053af91106070362f911060000000003a80000000002480000000002c0000000000420000000000390000000000338000000f4c19b0000000003300000000003200000000002100000000001e80000000001d80000000001d0000000b542c30000000001500001191100fe0000000000d00000000000c800000026b2220000000000f800000026a2220000000000e000000019c44300000068c19b0000000d630300000019d4430000001163430000001662c300000078c15b0000001ac4c30000001a54c300000059d50b00000014e71305153d24db3e047524db633e0000000003a80555233af2ee0000000001d00000048c558c00000000024805053d24e4de041d24e4db660000000003a8000003b162c4000000000248045524e2f2ee05553d22faf605d52362faf60000000003a80000000002480000000001d00000000002c0000000b8c753000000000458000000d1635b000000000450000000000438000000000420000000b9c5430000000003c0000000000390000000000388000000000338000000b9d3030000000003300000000003200000000002d80000000002100000000001e80000000001d8000000000198000000b152c3000000000158000000b542c300000000015000000019c44300000068c19b0000000d630300000019d44300000011634300000015e3030000001ac4c30000001a54c300000059d50b00000014e71305153d24db3e047524db633e0000000003a800000bb162c40555233af2ee0000000003200000000001d005053d24e4de041d24e4db660000000003a800000bb162c4045524e2f2ee0000000003200000000001d000000c8c558c0000000004580000000002c0045d24dafaee000003b162c400000000032005553d22faf605d52362faf60000000003a80000000001d0000000000248000000b8d713000000000450000000000438000000000420000000b9c5430000000003c0000000000390000000000388000000000338000000b9d3030000000003300000000002d80000000002100000000001e80000000001d8000000000198000000b152c3000000000158000000b542c30000000001500000000000f800000006b42200000019c44300000019d44300000015630300000058d1130000001ac4c30000001a54c300000035439b00000059c54b05053d24e4de05153d24dafe00000000024805153d24e2f605553d22faf60000000002480000000001d0000000d5631b000000000458000000b8d7130000000004500000000004380000000004200000009467130000000003c0000000b9d5030000000003a80000000003900000000003880000000002d80000000002c0000000000210000000000198000000b152c3000000000158000000b542c30000000001500000000000f80000000000e00000000ac61200000019c4430000001562c30000001ac4c300000059c54b058522e918fe000003b162c4000000000320050522f118fe0000000001d00000000004380000009467130000000003c0000000000388000000000248000000000198000000b152c30000000001580000000000e00000000000d00000001162c300000068c19b00000058c0d300000019d4430000001662c300000078c15b0000001a54c300000059d50b05033ae9110605033af911060000000002480104e2e9110600000c8c558c00000000045805053af91106070362f911060000000003a80000000002480000000002c0000000000420000000000390000000000338000000b9d3030000000003300000000003200000000002100000000001e80000000001d80000000001d0000000b542c30000000001500000000ec41a0000000000f80000002ac6120000000000e00001191100fe0000000000d00000000000c80000000000b000000027222a0000000000f00000002722220000000000e80000000f521a0000000001080000000f421a00000000010000000027221a0000000000d80000002b560a0000000000c00000002b460a0000000000b8
private theorem chunk_ok_14 :
    (checkStream 313 stream_14 0x3fffff 0x207fff).1 = true := by
  decide +kernel

private def stream_15 : Nat := 0x2ac60a
private theorem chunk_ok_15 :
    (checkStream 1 stream_15 0x5fffff 0x107fff).1 = true := by
  decide +kernel

private def stream_16 : Nat := 0x26a21a
private theorem chunk_ok_16 :
    (checkStream 1 stream_16 0x45fffff 0x507fff).1 = true := by
  decide +kernel

private def stream_17 : Nat := 0xec21a
private theorem chunk_ok_17 :
    (checkStream 1 stream_17 0x845fffff 0x4507fff).1 = true := by
  decide +kernel

private def stream_18 : Nat := 0x26a222
private theorem chunk_ok_18 :
    (checkStream 1 stream_18 0x945fffff 0x84507fff).1 = true := by
  decide +kernel

private def stream_19 : Nat := 0xb560a0000002f521a00000007422a00000015c44300000068c15b0000000d53030000001153830000001a52c300000074c19b00000079415b00000031635b04751cab5b3605d51b5b32e6000000000158000000000450000000d1539b000000000438000000b5c5830000000003d80000000003b0000000f8c15b0000000003380000000003300000000003180000000002f0000000d0654b0000000002b8000000cc654b00000000024000000000017000000000016000000000012000000015c44300000068c15b0000000d530300000015e4430000001153830000001a52c300000074c19b0000001664c300000055e50b00000031635b0515551cab3604751cab5b360000000003b005751b32f2e60000000001580000048c654c0000000002400505551cb4ae041d1cb4ab5e0000000003b0000003d152c400000000024004751cb2f2e6055d551b02f605dd1b5b02f60000000003b00000000002400000000001580000000002b8000000000450000000b4c793000000000440000000d1539b000000000438000000000428000000b5c5830000000003d8000000000398000000cc6b13000000000388000000f8c15b0000000003380000000003300000000003180000000002f0000000000218000000b162c30000000001d0000000b942c30000000001c80000000001700000000001600000000001200000000000f00000000b46120000000000d80000001152c300000054c0d30000001a52c300000074c19b052332e1110e000000000330000000000318000000d0654b0000000002b8000000cc654b0000000002400000000001700000000001580000001152c300000068c15b00000054c0d300000015e4430000001a52c300000074c19b0000001664c300000055e50b052332e1110e05233301110e0000000002400124b2e1110e00000c8c654c00000000044005255301110e07235b01110e0000000003b00000000002400000000002b8000000000428000000000398000000f8c15b000000000338000000000330000000000318000000000218000000b942c30000000001c80000000001700000000001600000000001580000000000f00089211108fe0000000000d80000000000c80000002732220000000001000000002722220000000000e800000015c44300000068c15b0000000d53030000001153830000001a52c300000074c19b00000079415b00000018d71304751cab5b3605d51b5b32e6000000000158000000000450000000d1539b000000000438000000b5c5830000000003d80000000003b0000000b5e3030000000003380000000003300000000003180000000002f0000000d0654b0000000002b8000000cc654b00000000024000000000017000000000016000000000012000000015c44300000068c15b0000000d530300000011538300000019d30300000079415b00000018d71304751cab5b3600000bd152c405d51b5b32e6000000000318000000000158000000000450000000b4e713000000000438000000b5c5830000000003d80000000003b0000000b5e3030000000003380000000003300000000002f0000000d0654b0000000002b8000000cc654b00000000024000000000017000000000016000000000012000000000010000000015c44300000068c15b0000000d530300000015e4430000001153830000001a52c300000074c19b0000001664c300000055e50b00000018d7130515551cab3604751cab5b360000000003b005751b32f2e60000000001580000048c654c0000000002400505551cb4ae041d1cb4ab5e0000000003b0000003d152c400000000024004751cb2f2e6055d551b02f605dd1b5b02f60000000003b00000000002400000000001580000000002b8000000000450000000b4c793000000000440000000d1539b000000000438000000000428000000b5c5830000000003d8000000000398000000cc6b13000000000388000000b5e3030000000003380000000003300000000003180000000002f0000000000218000000b162c30000000001d0000000b942c30000000001c800000000017000000000016000000000012000000015c44300000068c15b0000000d530300000015e44300000011538300000019d3030000001664c300000055e50b00000018d7130515551cab3604751cab5b360000000003b000000bd152c405751b32f2e60000000003180000000001580505551cb4ae041d1cb4ab5e0000000003b000000bd152c404751cb2f2e600000000031800000000015800000c8c654c0000000004400000000002b8045d1cab02e6000003d152c4000000000318055d551b02f605dd1b5b02f60000000003b0000000000158000000000240000000000450000000b4e713000000000438000000000428000000b5c5830000000003d8000000000398000000cc6b13000000000388000000b5e3030000000003380000000003300000000002f0000000000218000000b162c30000000001d0000000b942c30000000001c80000000001700000000001600000000001200000000001000000000000f0000000006b1100000007342200000015c44300000015e44300000019530300000078454b0000001664c300000039435b00000055c58b0505551cb4ae0515551cab06000000000240051d551cb2f6055d551b02f6000000000240000000000158000000000450000000d9531b000000000440000000b4e7130000000004380000000004280000009857130000000003d8000000b5e5030000000003b0000000000398000000cc6b130000000003880000000002f00000000002b8000000000218000000b162c30000000001d0000000b942c30000000001c80000000001200000000001000000000000f00000000000e8000000006ad10000000b461200000015c4430000001952c300000055c58b058d1ae120fe000003d152c4000000000318058d1af120fe0000000001580000000004500000009857130000000003d8000000cc6b13000000000388000000000240000000b162c30000000001d00000000001200000000000e80000000000f00000000000d80000001152c300000054c0d30000001a52c300000074c19b052332e1110e000000000330000000000318000000d0654b0000000002b8000000cc654b0000000002400000000001700000000001580000001152c300000068c15b00000054c0d300000015e4430000001a52c300000074c19b0000001664c300000055e50b052332e1110e05233301110e0000000002400124b2e1110e00000c8c654c00000000044005255301110e07235b01110e0000000003b00000000002400000000002b8000000000428000000000398000000b5e303000000000338000000000330000000000318000000000218000000b942c30000000001c80000000001700000000001600000000001580000000000f00000000f441a0000000001000000002b46120000000000e80089211108fe0000000000d80000000000c80000000000b80000000001100000000001080000000000c0
private theorem chunk_ok_19 :
    (checkStream 427 stream_19 0x947fffff 0x94507fff).1 = true := by
  decide +kernel

private def stream_20 : Nat := 0x2b460a
private theorem chunk_ok_20 :
    (checkStream 1 stream_20 0x94ffffff 0x94707fff).1 = true := by
  decide +kernel

private def stream_21 : Nat := 0x27221a
private theorem chunk_ok_21 :
    (checkStream 1 stream_21 0x9cffffff 0x94f07fff).1 = true := by
  decide +kernel

private def stream_22 : Nat := 0xf421a
private theorem chunk_ok_22 :
    (checkStream 1 stream_22 0x19cffffff 0x9cf07fff).1 = true := by
  decide +kernel

private def stream_23 : Nat := 0x272222
private theorem chunk_ok_23 :
    (checkStream 1 stream_23 0x1bcffffff 0x19cf07fff).1 = true := by
  decide +kernel

private def stream_24 : Nat := 0x7322a00000007422a00000015c44300000068c15b0000000d53030000000d630300000038a15b00000058d1130000001153830000001a52c30000001662c300000030674b00000079415b0074dcab5b3604751cab5b360000000004500054dcab3b3600000688578c00000000045000000000033800000bd4c4c40154ab32f2ee0000000003880000000001d007735b32f2e605733b32f2e6000000000338000003d4c4c400000000038807535b32eae605533b32eae60000000003380000000001d0000000000158000000f9c54b000000000438000000b5c5830000000003d80000000003b00000000003300000000003200000000003180000000002f00000000002d8000000f8c1530000000002c0000000d0654b0000000002b8000000f8b153000000000248000000cc654b0000000002400000000002300000000001e800000000017000000000016000000000012000000015c44300000068c15b0000000d53030000000d630300000015e44300000038a15b00000058d1130000001153830000001a52c30000001662c300000030674b0000001664c300000055e50b000009ace5040074dcab5b3604751cab5b360000000004500054dcab3b3600000688578c0000000004500000000003380000000003b0040554dcb4ae0505551cb4ae0000000004500074b4ab5b560000000003b0000001c8d7040054b4ab533e0000000003b00000000003380000000002b800000bd4c4c40000000001d0000003d152c4000000000240000009ace50407735b32f2e605733b32f2e60000000003380000000003b0047554b2f2e60174b352f2e60000000003b00000000002b8000009ace50407535b32eae605533b32eae60000000003380000000003b00454f4b2eae60154b33aeae60000000003380000000002b8000008ac458c0000000004500000000001d00000048c654c045d54db02f6055d551b02f6000000000450075b5b5302f60000000003b0000001c8d704055b533b02f60000000003b0000000000338055554f302ee0554f35302ee0000000003b0000001c8d7040553533b02ee0000000003b0000000000338000008ac458c0000000004500000000001d00000000002b8000000000240000000000158000000b4c793000000000440000000f9c54b000000000438000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000003300000000003200000000003180000000002f00000000002d8000000d0558b0000000002c0000000cc558b0000000002480000000002300000000002180000000001e8000000ecc1930000000001e0000000b942c30000000001c80000000001700000000001600000000001200000000000f00000001152c300000068c15b00000054c0d30000001162c300000058c0d30000001a52c30000001662c300000030674b00000079415b07535b32eae605533b32eae60000000003380000000003b0000000000330000000000320000000000318000000f8c1530000000002c0000000d0654b0000000002b8000000f8b153000000000248000000cc654b0000000002400000000001e80000000001d00000000001700000000001600000000001580000001152c300000068c15b00000054c0d30000001162c300000058c0d300000015e44300000038a15b0000001a52c30000001662c300000030674b0000001664c300000055e50b000009ace50407535b32eae605533b32eae60000000003380000000003b00454f4b2eae60154b33aeae600000000033800000c8c654c0000000004400000000002b80000048c654c0354b33302ee000000000440055554f302ee0554f35302ee0000000003b0000001c8d7040553533b02ee0000000003b00000000003380000000002b8000000000240000000f1635b000000000450000000000428000000000398000000000330000000000320000000000318000000d0558b0000000002c0000000cc558b0000000002480000000002300000000002180000000001e8000000ecc1930000000001e00000000001d0000000b942c30000000001c80000000001700000000001600000000001580000000000f00000000000c8000000000110000000000108
private theorem chunk_ok_24 :
    (checkStream 257 stream_24 0x1bdffffff 0x1bcf07fff).1 = true := by
  decide +kernel

private def stream_25 : Nat := 0xd530300000019c44300000068c19b0000000d630300000019d44300000034a19b00000011634300000078454b0000001a52c30000001662c300000030578b0000001ac4c30000001a54c300000059d50b000009ccd5040074dcab633e047524db633e0000000004380000000003a804053ce4dcae05053d24e4de0000000004380074e4db634e0000000003a80000000002c0000001a8e7040054dcab3b360054dcab4b360000000002c000000688674c0000000004380000000003a8000000000330000003b162c4000000000248000009ccd5040753633af2ee0000000003a804553ce2f2ee0154e34af2ee0000000003a80000000002c00154ab32f2ee00000688674c0000000004380000000003300000048c558c04553caafaf605553d22faf60000000004380753634afaf60000000003a8000001a8e70405534b32faf60000000003a80000000003300000000002c00000000002480000000001d0000003d4c4c40554c33aeae60154e4c2eae60000000002c0000001a8e70405533b32eae605534b32eae60000000002c00000000003a80000000003300000048c558c05553cc2fae60554c34afae60000000003a8000001a8e70405534b32fae60000000003a80000000003300000000002c0000000000248000008cc454c0000000004380000000001d0000000000158000000b8c753000000000458000000f5c58b000000000450000000000420000000b9c5430000000003c00000000003900000000003880000000003380000000003200000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000002280000000002100000000001e80000000001d8000000000198000000000170000000ecc153000000000168000000b542c30000000001500000000d53030000000d630300000011634300000078454b0000001a52c30000001662c300000030674b00000078c15b0000001a54c30000003067530054dcab3b360054dcab4b360000000002c000000bd4c4c40154ab32f2ee0154ab32faf60000000002480000000003880000000001d00174db32f2e6000003d4c4c400000000038805533b32eae605534b32eae60000000002c00000048c558c05534b32fae60000000002c00000000002480000000001d0000000000158000000b8c753000000000458000000d1635b000000000450000000f9c54b0000000004380000000003a80000000003900000000003380000000003300000000003200000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000001e8000000000170000000ecc153000000000168000000b542c30000000001500000000001080000001152c300000054c0d30000001162c300000068c19b00000058c0d300000019d44300000034a19b0000001a52c30000001662c300000030578b0000001a54c300000059d50b0554c33aeae60154e4c2eae600000c8c558c0000000004580000000002c0000001a8e70405533b32eae605534b32eae60000000002c00000000003a80000000003300554c33afae605553cc2fae60554c34afae60000000003a80000000002c0000001a8e70405533b32fae605534b32fae60000000002c00000000003a8000000000330000000000248000000f1539b000000000438000000000420000000000390000000000338000000000320000000000318000000d0654b0000000002b8000000cc654b0000000002400000000002280000000002100000000001e80000000001d80000000001d0000000000170000000ecc153000000000168000000000158000000b542c30000000001500000001152c300000054c0d30000001162c300000058c0d30000001a52c30000001662c300000030674b00000078c15b0000001a54c300000030675305533b32eae605534b32eae60000000002c005533b32fae605534b32fae60000000002c00000000002480000000003a8000000000390000000000338000000000330000000000320000000000318000000d0654b0000000002b8000000cc654b0000000002400000000001e80000000001d0000000000170000000ecc153000000000168000000000158000000b542c30000000001500000000001080000000000c800000027222a0000000000f0
private theorem chunk_ok_25 :
    (checkStream 263 stream_25 0x1bdffffff 0x1bdf07fff).1 = true := by
  decide +kernel

private def stream_26 : Nat := 0x26221a
private theorem chunk_ok_26 :
    (checkStream 1 stream_26 0x20fffff 0x87fff).1 = true := by
  decide +kernel

private def stream_27 : Nat := 0xb460a0000002f421a0281817959560000000b58120000000000e800000011d4430000001543830000001ac2c300000035631b042534797956052532d97956000000000150000000000458000000d5439b000000000420000000b1d5830000000003e00000000003100000000002e8000000cc650b0000000001c800000000012800000011d44300000011e44300000074650b0000001543830000001ac2c300000051e54b00000035631b05054d34847e000003d542c40000000001c805754d32fade057d4d3302fe0000000001c8000000000150000000000458000000000440000000b0d793000000000428000000d5439b000000000420000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc69530000000003900000000003100000000002e80000000002d0000000b562c3000000000248000000b952c30000000002400000000001a00000000001280000000000e80000000000e00000000b56120000000000d802297951190e0000001542c300000011e4430000001ac2c300000051e54b052d4ad9190e05ad4b01190e0000000001c8000000000440000000d9511b0000000003c8000000b93163000000000398000000000310000000b952c30000000002400000000001a00000000001500000000000e802a9211909060000000000d80000000000d000000027422a00000000011000000027322a00000000010800000027222a0000000000f00281817959560000000b58120000002f542200000011e44300000019434300000039531b04254c81815e05a54ad9815e0000000001c8000000000440000000d9435b000000000428000000b1e5430000000003c8000000cc6b0b0000000003100000000002d00000000001a0000000cc550b0000000001500000000001100000000000f00000000000e800000011d4430000001543830000001ac2c300000018c753042534797956052532d97956000000000150000000000458000000d5439b000000000420000000b1d5830000000003e00000000003100000000002e8000000cc650b0000000001c800000000012800000011d44300000015438300000018c75304253479795600000bd542c4052532d97956000000000310000000000150000000000458000000b0e753000000000420000000b1d5830000000003e00000000002e8000000cc650b0000000001c80000000001280000000001080000002b58120000000000f000000011d44300000011e44300000074650b0000001543830000001ac2c300000051e54b00000018c75305054d34847e000003d542c40000000001c805754d32fade057d4d3302fe0000000001c8000000000150000000000458000000000440000000b0d793000000000428000000d5439b000000000420000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc69530000000003900000000003100000000002e80000000002d0000000b562c3000000000248000000b952c30000000002400000000001a000000000012800000011d44300000011e44300000004579300000074650b00000015438300000079415b00000051e54b00000018c75305054d34847e051d4d347b060000000001c8051d4d3482fe057d4d3302fe0000000001c8000000000150000008845794000000000428000000000458000000000440000000b0e753000000000420000000b1d5830000000003e0000000d9511b0000000003c80000000003b0000000b93163000000000398000000cc69530000000003900000000002e80000000002d0000000b562c3000000000248000000b952c30000000002400000000002180000000001a000000000012800000000010800000027442a00000000011000000007342a00000011d44300000011e44300000019434300000078550b00000019336300000039531b00000051d58b05054d34847e051d4d347b060000000001c8051d4d3482fe057d4d3302fe0000000001c800000000015000000c645994000000000398000000000458000000000440000000d9435b000000000428000000b0e7530000000004200000000004100000009847530000000003e0000000b1e5430000000003c8000000cc69530000000003900000000002e80000000002d0000000e45993000000000290000000b562c3000000000248000000b952c30000000002400000000001a000000000012800000011d44300000011e44300000019434300000078550b00000039531b00000051d58b05054d34847e051d4d347ade0000000001c800000bd542c4057d4d3302fe0000000001c8000000000150000000000458000000000440000000d9435b000000000428000000b0e7530000000004200000009847530000000003e0000000b1e5430000000003c8000000cc5993000000000398000000b531a3000000000390000000cc6b0b0000000003100000000002e80000000002d0000000b562c3000000000248000000b952c30000000002400000000001a00000000001280000000001100000000001080000000000f00000000000e80000000000e00000000068d10000000b561202298159210600000011d4430000001942c300000051d58b05ad32d92106000003d542c400000000031005ad32f921060000000001500000000004580000009847530000000003e0000000cc6953000000000390000000b562c30000000002480000000001c800000000012800000011d4430000001942c300000051d58b05ad32d9210605ad32f921060000000001500000000004580000009847530000000003e0000000b531a3000000000390000000cc6b0b000000000310000000b562c30000000002480000000001c80000000001280000000001100000000000e00000000000f00000000000e80000000000d802297951190e0000001542c300000011e4430000001ac2c300000051e54b052d4ad9190e05ad4b01190e0000000001c8000000000440000000d9511b0000000003c8000000b93163000000000398000000000310000000b952c30000000002400000000001a00000000001500000000000e80000000f541a0000000001080000002b56120000000000f002a9211909060000000000d80000000000d00000000000c00000000001000000000000b8
private theorem chunk_ok_27 :
    (checkStream 383 stream_27 0x827fffff 0x2087fff).1 = true := by
  decide +kernel

private def stream_28 : Nat := 0x19c44300000068c19b0000000d630300000019d44300000011634300000015e3030000001ac4c30000001a54c300000059d50b00000014e713000009ccd504047524db633e0000000003a805053d24e4de041524e4db4e0000000003a80000000002c0045d24dafaee000003b162c400000000032000000000024800000bb162c40555233af2ee045524e2f2ee0000000002c00000000003200000048c558c05553d22faf60555234afaf60000000003a80000000002c00000000002480000000001d0000000f1d58b000000000458000000b8d713000000000450000000000438000000000420000000b9c5430000000003c0000000000390000000000388000000000338000000b9d3030000000003300000000002d80000000002100000000001e80000000001d8000000000198000000b53303000000000168000000b152c3000000000158000000cc550b0000000001500000000d630300000011634300000015e3030000001ac4c30000003531a300000019d5030124db3981560124db4981560000000002c000000bb162c40522f2e981560000000003200000000001d00124daf981560522faf181560000000001d0000000000248000000b8d7130000000004500000000003a80000000003900000000003880000000003380000000002d80000000001e8000000b53303000000000168000000b152c3000000000158000000cc550b00000000015000000000010000000019c44300000030a19b00000019d44300000015630300000058d11300000078550b0000001ac2c30000001ac4c30000001a54c300000059c54b040524e4dc7e05053d24e4de000000000420045d24dafaee000003b162c4000000000320000000000248000003d0d4c4047524daeade000003b162c400000000032000000000024800000000015000000bb162c4045524e2f2ee0000000003200455247afaf605553d22faf600000000042000000000024805552492f2de000008cc550c0000000004200000000001500000000001d0000000f1d58b000000000458000000b8d7130000000004500000000004380000009467130000000003c0000000b9d5030000000003a800000000039000000000038800000094670b0000000003480000000003100000000002e80000000002d80000000002c0000000000210000000cc650b0000000001c80000000001b0000000000198000000b152c300000000015800000015630300000058d11300000078550b0000001ac2c30000001ac4c30004e47969560104e2d9695600000000015000000bd0d4c401047af969560000000003900104dad969560502f2d969560000000001d0000000000150000000000248000000d5631b000000000458000000b8d713000000000450000000f9d50b0000000004200000000003880000000003100000000002e80000000002d80000000002c0000000cc650b0000000001c8000000b152c30000000001580000000001000000000000e00000000058d10000001542c300000019c44300000030a19b0000001562c30000001ac2c30000001ac4c300000059c54b05752492eade000003b162c400000000032005552492f2de0000000001d0000000000438000000f5439b0000000004200000009467130000000003c000000000038800000094670b000000000348000000000310000000000248000000cc650b0000000001c80000000001b0000000000198000000b152c30000000001580000000001500000001542c30000001562c30000001ac2c30000001ac4c30702ead96956000003b162c40000000003200502f2d969560000000001d0000000000388000000000310000000000248000000cc650b0000000001c8000000b152c30000000001580000000001500000000001000000000000e00000000000d00000002722220000000000e80000000732220281817959560000000b58120000000000e800000011d44300000038a11b0000001543830000001ac2c30424ec7979560425347979560000000004580722fad97956000003d0d4c400000000039000000000015001a47ae979560722ead97956000000000150000000000248000000f9d50b000000000420000000b1d5830000000003e0000000d8d11b000000000350000000b8b1630000000003200000000003100000000002e8000000f8b1130000000001d0000000cc650b0000000001c80000000001b800000000012800000011d44300000011e44300000038a11b00000074650b0000001543830000001ac2c300000051e54b05054cec847e05054d34847e000000000458000003d542c40000000001c804754c82fade057d4ceb02fe057d4d3302fe0000000004580000000001c800000000015000000bd0d4c404754c82eade057d4ceb02ee057d4d3302ee0000000004580000000001c8000000000150000000000248000000000440000000b0d793000000000428000000f9d50b000000000420000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc6953000000000390000000d8d11b000000000350000000b8b1630000000003200000000003100000000002e80000000002d0000000b952c3000000000240000000cc458b0000000001d00000000001b80000000001a00000000001280000000000e80000000000e00000000058d10000001542c30000001562c30000001ac2c30722ead97956000000b8b163000000000320000000000310000000000248000000f8b1130000000001d0000000cc650b0000000001c80000000001500000001542c300000011e44300000038a11b0000001562c30000001ac2c300000051e54b05754ceaeade057d4ceb02ee0000000001c8000000f5631b000000000458000000000440000000d9511b0000000003c8000000b93163000000000398000000d8d11b000000000350000000b8b163000000000320000000000310000000000248000000b952c3000000000240000000cc458b0000000001d00000000001b80000000001a00000000001500000000000e80000000000e00000000000d00000000001000000000000b800000027422a00000000011000000027222a0000000000f00000000f521a00000000010800000027221a0000000000d80000002b560a0000000000c0
private theorem chunk_ok_28 :
    (checkStream 381 stream_28 0x827fffff 0x2287fff).1 = true := by
  decide +kernel

private def stream_29 : Nat := 0x2ec21a
private theorem chunk_ok_29 :
    (checkStream 1 stream_29 0x825fffff 0x82087fff).1 = true := by
  decide +kernel

private def stream_30 : Nat := 0xac60a
private theorem chunk_ok_30 :
    (checkStream 1 stream_30 0x25fffff 0x2487fff).1 = true := by
  decide +kernel

private def stream_31 : Nat := 0x26a21a
private theorem chunk_ok_31 :
    (checkStream 1 stream_31 0x61fffff 0x2187fff).1 = true := by
  decide +kernel

private def stream_32 : Nat := 0x6b2220281817959560000000b58120000002f542200000034a11b00000011e4430000001943430424bc81815e04254c81815e00000000044007a302d9815e000003b0e4c40000000003980000000001c801a482e1815e07a2e2d9815e0000000001c8000000000240000000f5e50b000000000428000000b1e5430000000003c800000098474b000000000368000000b4b1a3000000000318000000cc6b0b0000000003100000000002d00000000001a0000000f4b113000000000158000000cc550b0000000001500000000001400000000001100000000000f00000000000e800000011d44300000015438300000018c75304253479795600000bd542c4052532d97956000000000310000000000150000000000458000000b0e753000000000420000000b1d5830000000003e00000000002e8000000cc650b0000000001c80000000001280000002b58120000000000f000000011d44300000011e44300000074650b00000015438300000051e54b00000018c75305054d34847e051d4d347b060000000001c8051d4d3482fe057d4d3302fe0000000001c8000000000150000000000458000000000440000000f5e50b000000000428000000b0e753000000000420000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc69530000000003900000000002e80000000002d0000000b562c3000000000248000000cc654b0000000002400000000001a000000000012800000027442a00000000011000000011d44300000034a11b00000011e44300000019434300000078550b00000051d58b050534bc847e05054d34847e00000000044000000bd542c404753482fade000000000310000000000150047d347b02de000003d542c4000000000310057d34bb02fe057d4d3302fe000000000440000000000150000003b0e4c4000000000398047d347ae2de000003d542c4000000000310057d34bafae6057d4d32fae60000000004400000000001500000000002400000000001c8000000000458000000f5e50b000000000428000000b0e7530000000004200000009847530000000003e0000000b1e5430000000003c8000000cc695300000000039000000098474b000000000368000000cc694b0000000003180000000002e80000000002d0000000b562c30000000002480000000001a0000000cc454b00000000015800000000014000000000012800000011d44300000034a11b00000011e44300000019434300000078550b00000051d58b050534bc847e05054d34847e000000000440047d347b02de0000000001c800000bd542c4057d34bb02fe057d4d3302fe0000000004400000000001c800000000015000000bb0e4c4047d347ae2de057d34bafae6057d4d32fae60000000004400000000001500000000001c8000000000240000000000458000000f5e50b000000000428000000b0e7530000000004200000009847530000000003e0000000b1e5430000000003c8000000cc5993000000000398000000b531a300000000039000000098474b000000000368000000b4b1a3000000000318000000cc6b0b0000000003100000000002e80000000002d0000000b562c30000000002480000000001a0000000cc454b0000000001580000000001400000000001280000000001100000000000f00000000000e80000000000e00000000068d1000000006ad10000002f54220000001942c30000001952c307a2e2d9815e000000b4b1a3000000000318000000cc6b0b0000000003100000000002400000000001c8000000f4b113000000000158000000cc550b00000000015000000000011000000011d44300000034a11b0000001942c30000001952c300000051d58b057d34bae2de000003d542c4000000000310057d34bafae6000000000150000000000458000000f9531b0000000004400000009847530000000003e0000000cc695300000000039000000098474b000000000368000000cc694b000000000318000000b562c30000000002480000000002400000000001c8000000cc454b00000000015800000000014000000000012800000011d44300000034a11b0000001942c30000001952c300000051d58b057d34bae2de057d34bafae6000000000150000000000458000000f9531b0000000004400000009847530000000003e0000000b531a300000000039000000098474b000000000368000000b4b1a3000000000318000000cc6b0b000000000310000000b562c30000000002480000000002400000000001c8000000cc454b0000000001580000000001400000000001280000000001100000000000e00000000000f00000000000e80000000000d80000000000f8
private theorem chunk_ok_32 :
    (checkStream 287 stream_32 0x307ffffff 0x6187fff).1 = true := by
  decide +kernel

private def stream_33 : Nat := 0x2f522200000015c44300000068c15b0000000d530300000011538300000019d30300000079415b00000018d71304751cab5b3600000bd152c405d51b5b32e6000000000318000000000158000000000450000000b4e713000000000438000000b5c5830000000003d80000000003b0000000b5e3030000000003380000000003300000000002f0000000d0654b0000000002b8000000cc654b0000000002400000000001700000000001600000000001200000000d530300000011538300000019d3030124ab31795e00000bd152c4052332e1795e000000000318000000000158000000b4e7130000000004380000000003300000000002f0000000d0654b0000000002b8000000cc654b0000000002400000000001700000000000f800000015c44300000068c15b0000000d530300000015e44300000011538300000019d3030000001664c300000055e50b00000018d713000009ace50404751cab5b360000000003b00505551cb4ae04151cb4ab560000000003b00000000002b8045d1cab02e6000003d152c400000000031800000000024000000bd152c405751b32f2e604751cb2f2e60000000002b80000000003180000048c654c055d551b02f6055d1b5302f60000000003b00000000002b8000000000240000000000158000000000450000000f1e54b000000000440000000b4e713000000000438000000000428000000b5c5830000000003d8000000000398000000cc6b13000000000388000000b5e3030000000003380000000003300000000002f0000000000218000000b933030000000001e0000000b162c30000000001d0000000cc650b0000000001c80000000001700000000001600000000001200000000d530300000011538300000019d30300000039316300000015e5030124ab31795e0124ab51795e0000000002b800000bd152c40722f2e1795e0000000003180000000001580124ab01795e05a302f1795e000000000158000000000240000000b4e7130000000004380000000003b0000000000398000000cc6b130000000003880000000003300000000002f0000000b933030000000001e0000000b162c30000000001d0000000cc650b0000000001c80000000001700000000000f80000000000f0000000006b1100000015c44300000030a15b00000015e44300000019530300000074650b00000078454b0000001664c300000055c58b04051cb4ac860505551cb4ae000000000428045d1cab02e6000003d152c4000000000318000000000240000003b0e4c4047d1caae2de000003d152c40000000003180000000002400000000001c800000bd152c404751cb2f2e6000000000318045d1c8302f6055d551b02f6000000000428000000000240057d1c8af2de000008ac650c0000000004280000000001c8000000000158000000000450000000f1e54b000000000440000000b4e7130000000004380000009857130000000003d8000000b5e5030000000003b0000000000398000000cc6b1300000000038800000098570b000000000360000000cc6b0b0000000003100000000002f00000000002d00000000002b8000000000218000000b162c30000000001d0000000cc550b00000000015000000000013800000000012000000019530300000074650b00000078454b0004b481715e0184b2d9715e0000000001c800000bb0e4c401048301715e0000000003980184aad9715e0782f2d9715e0000000001580000000001c8000000000240000000d9531b000000000440000000b4e713000000000438000000f5e50b000000000428000000cc6b13000000000388000000cc6b0b0000000003100000000002f00000000002d00000000002b8000000b162c30000000001d0000000cc550b0000000001500000000000f80000000000f00000000000e80000000068d1000000006ad100000015c44300000030a15b0000001942c30000001952c300000055c58b057d1c8ae2de000003d152c4000000000318057d1c8af2de000000000158000000000450000000f9435b0000000004280000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000cc6b0b000000000310000000000240000000b162c30000000001d00000000001c8000000cc550b0000000001500000000001380000000001200000001942c30000001952c30782e2d9715e000003d152c40000000003180782f2d9715e000000000158000000cc6b13000000000388000000cc6b0b000000000310000000000240000000b162c30000000001d00000000001c8000000cc550b0000000001500000000000f80000000000f00000000000e80000000000d800000000011000000026a2220000000000e0
private theorem chunk_ok_33 :
    (checkStream 287 stream_33 0x307ffffff 0x6587fff).1 = true := by
  decide +kernel

private def stream_34 : Nat := 0x2f521a
private theorem chunk_ok_34 :
    (checkStream 1 stream_34 0x307bfffff 0x206187fff).1 = true := by
  decide +kernel

private def stream_35 : Nat := 0x2f421a
private theorem chunk_ok_35 :
    (checkStream 1 stream_35 0x107bfffff 0x106187fff).1 = true := by
  decide +kernel

private def stream_36 : Nat := 0xb560a
private theorem chunk_ok_36 :
    (checkStream 1 stream_36 0x7bfffff 0x7187fff).1 = true := by
  decide +kernel

private def stream_37 : Nat := 0xb460a
private theorem chunk_ok_37 :
    (checkStream 1 stream_37 0x6bfffff 0x6987fff).1 = true := by
  decide +kernel

private def stream_38 : Nat := 0x27221a
private theorem chunk_ok_38 :
    (checkStream 1 stream_38 0xe3fffff 0x6387fff).1 = true := by
  decide +kernel

private def stream_39 : Nat := 0x732220281817959560000000b58120000000000e800000011d44300000038a11b0000001543830000002c6b0b0424ec7979560425347979560000000004580722fad97956000003d0d4c400000000039000000000015001a47ae979560722ead97956000000000150000000000248000000f9d50b000000000420000000b1d5830000000003e0000000d8d11b000000000350000000b8b1630000000003200000000003100000000002e8000000f8b1130000000001d0000000cc650b0000000001c80000000001b800000000012800000011d44300000011e44300000038a11b00000074650b0000001543830000002c6b0b00000051e54b05054cec847e05054d34847e000000000458000003d542c40000000001c804754c82fade057d4ceb02fe057d4d3302fe0000000004580000000001c800000000015000000bd0d4c404754c82eade057d4ceb02ee057d4d3302ee0000000004580000000001c8000000000150000000000248000000000440000000f5e50b000000000428000000f9d50b000000000420000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc6953000000000390000000d8d11b000000000350000000b8b1630000000003200000000003100000000002e80000000002d0000000cc654b000000000240000000cc458b0000000001d00000000001b80000000001a00000000001280000000000e80000000000e000000027422a00000000011000000027222a0000000000f00281817959560000000b58120000002f542200000034a11b00000011e4430000001943430424bc81815e04254c81815e00000000044007a302d9815e000003b0e4c40000000003980000000001c801a482e1815e07a2e2d9815e0000000001c8000000000240000000f5e50b000000000428000000b1e5430000000003c800000098474b000000000368000000b4b1a3000000000318000000cc6b0b0000000003100000000002d00000000001a0000000f4b113000000000158000000cc550b0000000001500000000001400000000001100000000000f00000000000e800000011d44300000015438300000018c75304253479795600000bd542c4052532d97956000000000310000000000150000000000458000000f9d50b000000000420000000b1d5830000000003e00000000002e8000000cc650b0000000001c80000000001280000002b58120000000000f000000011d44300000011e44300000074650b00000015438300000051e54b00000018c75305054d34847e051d4d347b060000000001c8051d4d3482fe057d4d3302fe0000000001c8000000000150000000000458000000000440000000f5e50b000000000428000000f9d50b000000000420000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc69530000000003900000000002e80000000002d0000000f8b153000000000248000000cc654b0000000002400000000001a000000000012800000027442a00000000011000000011d44300000034a11b00000011e44300000019434300000078550b00000051d58b050534bc847e05054d34847e00000000044000000bd542c404753482fade000000000310000000000150047d347b02de000003d542c4000000000310057d34bb02fe057d4d3302fe000000000440000000000150000003b0e4c4000000000398047d347ae2de000003d542c4000000000310057d34bafae6057d4d32fae60000000004400000000001500000000002400000000001c8000000000458000000f5e50b000000000428000000f9d50b0000000004200000009847530000000003e0000000b1e5430000000003c8000000cc695300000000039000000098474b000000000368000000cc694b0000000003180000000002e80000000002d0000000cc558b0000000002480000000001a0000000cc454b00000000015800000000014000000000012800000011d44300000034a11b00000011e44300000019434300000078550b00000051d58b050534bc847e05054d34847e000000000440047d347b02de0000000001c800000bd542c4057d34bb02fe057d4d3302fe0000000004400000000001c800000000015000000bb0e4c4047d347ae2de057d34bafae6057d4d32fae60000000004400000000001500000000001c8000000000240000000000458000000f5e50b000000000428000000f9d50b0000000004200000009847530000000003e0000000b1e5430000000003c8000000cc5993000000000398000000b531a300000000039000000098474b000000000368000000b4b1a3000000000318000000cc6b0b0000000003100000000002e80000000002d0000000cc558b0000000002480000000001a0000000cc454b0000000001580000000001400000000001280000000001100000000000f00000000000e80000000000e00000000000c0000000000100
private theorem chunk_ok_39 :
    (checkStream 301 stream_39 0x8effffff 0xe387fff).1 = true := by
  decide +kernel

private def stream_40 : Nat := 0x19c44300000068c19b0000000d630300000019d44300000011634300000015e3030000001ac4c30000001a54c300000059d50b00000014e713000009ccd504047524db633e0000000003a805053d24e4de041524e4db4e0000000003a80000000002c0045d24dafaee000003b162c400000000032000000000024800000bb162c40555233af2ee045524e2f2ee0000000002c00000000003200000048c558c05553d22faf60555234afaf60000000003a80000000002c00000000002480000000001d0000000f1d58b000000000458000000f5c58b000000000450000000000438000000000420000000b9c5430000000003c0000000000390000000000388000000000338000000b9d3030000000003300000000002d80000000002100000000001e80000000001d8000000000198000000b53303000000000168000000f4b113000000000158000000cc550b00000000015000000000eb190000000001080000000d630300000011634300000015e3030000002c6b130000003531a300000019d5030124db3981560124db4981560000000002c000000bb162c40522f2e981560000000003200000000001d00124daf981560522faf181560000000001d0000000000248000000b8d7130000000004500000000003a80000000003900000000003880000000003380000000002d80000000001e8000000b53303000000000168000000f4b113000000000158000000cc550b00000000015000000000010000000019c44300000030a19b00000019d44300000015630300000058d11300000078550b0000001ac2c30000001ac4c30000001a54c300000059c54b040524e4dc7e05053d24e4de000000000420045d24dafaee000003b162c4000000000320000000000248000003d0d4c4047524daeade000003b162c400000000032000000000024800000000015000000bb162c4045524e2f2ee0000000003200455247afaf605553d22faf600000000042000000000024805552492f2de000008cc550c0000000004200000000001500000000001d0000000f1d58b000000000458000000f5c58b0000000004500000000004380000009467130000000003c0000000b9d5030000000003a800000000039000000000038800000094670b0000000003480000000003100000000002e80000000002d80000000002c0000000000210000000cc650b0000000001c80000000001b0000000000198000000cc454b00000000015800000000eb1900000000010800000015630300000058d11300000078550b0000002c6b0b0000002c6b130004e47969560104e2d9695600000000015000000bd0d4c401047af969560000000003900104dad969560502f2d969560000000001d0000000000150000000000248000000d5631b000000000458000000b8d713000000000450000000f9d50b0000000004200000000003880000000003100000000002e80000000002d80000000002c0000000cc650b0000000001c8000000cc454b0000000001580000000001000000000000e000000027222a0000000000f00000000f52220000000001100000002722220000000000e80000002b580a0000000000c0
private theorem chunk_ok_40 :
    (checkStream 193 stream_40 0x8effffff 0xeb87fff).1 = true := by
  decide +kernel

private def stream_41 : Nat := 0x6b222
private theorem chunk_ok_41 :
    (checkStream 1 stream_41 0x8e7fffff 0x8e387fff).1 = true := by
  decide +kernel

private def stream_42 : Nat := 0x26a222
private theorem chunk_ok_42 :
    (checkStream 1 stream_42 0x1e7fffff 0xe787fff).1 = true := by
  decide +kernel

private def stream_43 : Nat := 0xb580a0000000732220000002f522200000007322a00000015c44300000068c15b0000000d530300000011538300000019d30300000079415b00000018d71304751cab5b3600000bd152c405d51b5b32e6000000000318000000000158000000000450000000f9c54b000000000438000000b5c5830000000003d80000000003b0000000b5e3030000000003380000000003300000000002f0000000d0654b0000000002b8000000cc654b0000000002400000000001700000000001600000000001200000000d530300000011538300000019d3030124ab31795e00000bd152c4052332e1795e000000000318000000000158000000f9c54b0000000004380000000003300000000002f0000000d0654b0000000002b8000000cc654b0000000002400000000001700000000000f800000015c44300000068c15b0000000d530300000015e44300000011538300000019d3030000001664c300000055e50b00000018d713000009ace50404751cab5b360000000003b00505551cb4ae04151cb4ab560000000003b00000000002b8045d1cab02e6000003d152c400000000031800000000024000000bd152c405751b32f2e604751cb2f2e60000000002b80000000003180000048c654c055d551b02f6055d1b5302f60000000003b00000000002b8000000000240000000000158000000000450000000f1e54b000000000440000000f9c54b000000000438000000000428000000b5c5830000000003d8000000000398000000cc6b13000000000388000000b5e3030000000003380000000003300000000002f0000000000218000000b933030000000001e0000000f8b1130000000001d0000000cc650b0000000001c80000000001700000000001600000000001200000000d530300000011538300000019d30300000039316300000015e5030124ab31795e0124ab51795e0000000002b800000bd152c40722f2e1795e0000000003180000000001580124ab01795e05a302f1795e000000000158000000000240000000f9c54b0000000004380000000003b0000000000398000000cc6b130000000003880000000003300000000002f0000000b933030000000001e0000000f8b1130000000001d0000000cc650b0000000001c80000000001700000000000f80000000000f0000000006b1100000015c44300000030a15b00000015e44300000019530300000074650b00000078454b0000001664c300000055c58b04051cb4ac860505551cb4ae000000000428045d1cab02e6000003d152c4000000000318000000000240000003b0e4c4047d1caae2de000003d152c40000000003180000000002400000000001c800000bd152c404751cb2f2e6000000000318045d1c8302f6055d551b02f6000000000428000000000240057d1c8af2de000008ac650c0000000004280000000001c8000000000158000000000450000000f1e54b000000000440000000f9c54b0000000004380000009857130000000003d8000000b5e5030000000003b0000000000398000000cc6b1300000000038800000098570b000000000360000000cc6b0b0000000003100000000002f00000000002d00000000002b8000000000218000000cc458b0000000001d0000000cc550b00000000015000000000013800000000012000000019530300000074650b00000078454b0004b481715e0184b2d9715e0000000001c800000bb0e4c401048301715e0000000003980184aad9715e0782f2d9715e0000000001580000000001c8000000000240000000d9531b000000000440000000f9c54b000000000438000000f5e50b000000000428000000cc6b13000000000388000000cc6b0b0000000003100000000002f00000000002d00000000002b8000000cc458b0000000001d0000000cc550b0000000001500000000000f80000000000f00000000000e80000000001080000000001100000000001000000000000c0
private theorem chunk_ok_43 :
    (checkStream 239 stream_43 0x1effffff 0x1e787fff).1 = true := by
  decide +kernel

private def stream_44 : Nat := 0x272222
private theorem chunk_ok_44 :
    (checkStream 1 stream_44 0x3effffff 0x1ef87fff).1 = true := by
  decide +kernel

private def stream_45 : Nat := 0x7322a00000007422a00000015c44300000068c15b0000000d53030000000d630300000038a15b00000058d1130000001153830000001a52c30000001662c300000030674b00000079415b0074dcab5b3604751cab5b360000000004500054dcab3b3600000688578c00000000045000000000033800000bd4c4c40154ab32f2ee0000000003880000000001d007735b32f2e605733b32f2e6000000000338000003d4c4c400000000038807535b32eae605533b32eae60000000003380000000001d0000000000158000000f9c54b000000000438000000b5c5830000000003d80000000003b00000000003300000000003200000000003180000000002f00000000002d8000000f8c1530000000002c0000000d0654b0000000002b8000000f8b153000000000248000000cc654b0000000002400000000002300000000001e800000000017000000000016000000000012000000015c44300000068c15b0000000d53030000000d630300000038a15b00000058d1130000001153830000002c694b0000001662c300000019d30300000079415b0074dcab5b3604751cab5b360000000004500054dcab3b3600000688578c00000000045000000000033800000bd4c4c40154ab32f2ee0000000003880000000001d007735b32f2e605733b32f2e6000000000338000003d4c4c400000000038807535b32eae605533b32eae60000000003380000000001d0000000000158000000f9c54b000000000438000000b5c5830000000003d80000000003b00000000003300000000003200000000003180000000002f00000000002d8000000f8c1530000000002c0000000d0654b0000000002b8000000f8b153000000000248000000cc654b0000000002400000000002300000000001e80000000001700000000001600000000001200000000001000000002b581a0000000d53030000000d630300000058d1130000001153830000002c694b00000038b16300000019d30300000015e3030054dcab3b360154ab3b32ee0000000001d00154db3b32e605533b32eae60000000001d0000000000158000000b8d713000000000450000000f9c54b0000000004380000000003380000000003300000000003200000000003180000000002f00000000002d8000000f8c1530000000002c0000000d0654b0000000002b8000000f8b153000000000248000000cc654b0000000002400000000001e80000000001700000000001000000000000f800000015c44300000068c15b0000000d53030000000d630300000015e44300000038a15b00000058d1130000001153830000001a52c30000001662c300000030674b0000001664c300000055e50b000009ace5040074dcab5b3604751cab5b360000000004500054dcab3b3600000688578c0000000004500000000003380000000003b0040554dcb4ae0505551cb4ae0000000004500074b4ab5b560000000003b0000001c8d7040054b4ab533e0000000003b00000000003380000000002b800000bd4c4c40000000001d0000003d152c4000000000240000009ace50407735b32f2e605733b32f2e60000000003380000000003b0047554b2f2e60174b352f2e60000000003b00000000002b8000009ace50407535b32eae605533b32eae60000000003380000000003b00454f4b2eae60154b33aeae60000000003380000000002b8000008ac458c0000000004500000000001d00000048c654c045d54db02f6055d551b02f6000000000450075b5b5302f60000000003b0000001c8d704055b533b02f60000000003b0000000000338055554f302ee0554f35302ee0000000003b0000001c8d7040553533b02ee0000000003b0000000000338000008ac458c0000000004500000000001d00000000002b8000000000240000000000158000000f1e54b000000000440000000f9c54b000000000438000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000003300000000003200000000003180000000002f00000000002d8000000d0558b0000000002c0000000cc558b0000000002480000000002300000000002180000000001e8000000b933030000000001e0000000cc650b0000000001c800000000017000000000016000000000012000000015c44300000068c15b0000000d53030000000d630300000015e44300000038a15b00000058d1130000001153830000002c694b0000001662c300000019d3030000001664c300000055e50b000009ace5040074dcab5b3604751cab5b360000000004500054dcab3b3600000688578c0000000004500000000003380000000003b0040554dcb4ae0505551cb4ae0000000004500074b4ab5b560000000003b0000001c8d7040054b4ab533e0000000003b00000000003380000000002b800000bd4c4c40000000001d0000003d152c4000000000240000009ace50407735b32f2e605733b32f2e60000000003380000000003b0047554b2f2e60174b352f2e60000000003b00000000002b8000009ace50407535b32eae605533b32eae60000000003380000000003b00454f4b2eae60154b33aeae60000000003380000000002b8000008ac458c0000000004500000000001d00000048c654c045d54db02f6055d551b02f6000000000450075b5b5302f60000000003b0000001c8d704055b533b02f60000000003b0000000000338055554f302ee0554f35302ee0000000003b0000001c8d7040553533b02ee0000000003b0000000000338000008ac458c0000000004500000000001d00000000002b8000000000240000000000158000000f1e54b000000000440000000f9c54b000000000438000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000003300000000003200000000003180000000002f00000000002d8000000d0558b0000000002c0000000cc558b0000000002480000000002300000000002180000000001e8000000b933030000000001e0000000cc650b0000000001c80000000001700000000001600000000001200000000001000000002b581a0000000d53030000000d630300000058d1130000001153830000002c694b00000038b16300000019d30300000015e30300000039316300000015e5030054dcab3b360054dcab533e0000000002b800000bd4c4c40000000001d00174db3af2e605533b32eae60553533aeae60000000002b80000000001d0000000000158000003d152c4015cdb3b02f605533b3302ee0553533b02ee0000000002b80000000001d0000000000158000000000240000000b8d713000000000450000000f9c54b0000000004380000000003b0000000000398000000cc6b130000000003880000000003380000000003300000000003200000000003180000000002f00000000002d8000000d0558b0000000002c0000000cc558b0000000002480000000001e8000000b933030000000001e0000000cc650b0000000001c80000000001700000000001000000000000f80000000000f0000000000110000000000108
private theorem chunk_ok_45 :
    (checkStream 429 stream_45 0x3fffffff 0x3ef87fff).1 = true := by
  decide +kernel

private def stream_46 : Nat := 0x27222a
private theorem chunk_ok_46 :
    (checkStream 1 stream_46 0x7fffffff 0x3ff87fff).1 = true := by
  decide +kernel

private def stream_47 : Nat := 0xd530300000019c44300000068c19b0000000d630300000019d44300000034a19b00000011634300000078454b0000001a52c30000002c598b00000015e3030000001ac4c30000001a54c300000059d50b000009ccd5040074dcab633e047524db633e0000000004380000000003a804053ce4dcae05053d24e4de0000000004380074e4db634e0000000003a80000000002c0000001a8e7040054dcab3b360054dcab4b360000000002c000000688674c0000000004380000000003a8000000000330000003b162c4000000000248000009ccd5040753633af2ee0000000003a804553ce2f2ee0154e34af2ee0000000003a80000000002c00154ab32f2ee00000688674c0000000004380000000003300000048c558c04553caafaf605553d22faf60000000004380753634afaf60000000003a8000001a8e70405534b32faf60000000003a80000000003300000000002c00000000002480000000001d0000003d4c4c40554c33aeae60154e4c2eae60000000002c0000001a8e70405533b32eae605534b32eae60000000002c00000000003a80000000003300000048c558c05553cc2fae60554c34afae60000000003a8000001a8e70405534b32fae60000000003a80000000003300000000002c0000000000248000008cc454c0000000004380000000001d0000000000158000000f1d58b000000000458000000f5c58b000000000450000000000420000000b9c5430000000003c00000000003900000000003880000000003380000000003200000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000002280000000002100000000001e80000000001d8000000000198000000000170000000b53303000000000168000000cc550b0000000001500000000f56220000000001100000002b581a0000000001080000000d53030000000d630300000011634300000078454b00000034b1a30000002c598b00000019d30300000015e3030000001ac4c30000003531a300000019d5030054dcab3b360054dcab4b360000000002c00154ab32f2ee0000000001d0000003d4c4c405533b32eae605534b32eae60000000002c00000000001d0000000000158000003b162c40154ab32faf605533b32fae605534b32fae60000000002c00000000001580000000001d0000000000248000000f5c58b000000000450000000b4e7130000000004380000000003a80000000003900000000003880000000003380000000003300000000003200000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000001e8000000000170000000b53303000000000168000000cc550b00000000015000000027462a0000000001100000000d53030000000d630300000011634300000078454b00000034b1a30000002c598b00000019d30300000015e3030000002c6b130000003531a300000019d5030054dcab3b360054dcab4b360000000002c00154ab32f2ee0000000001d0000003d4c4c405533b32eae605534b32eae60000000002c00000000001d0000000000158000003b162c40154ab32faf605533b32fae605534b32fae60000000002c00000000001580000000001d0000000000248000000b8d713000000000450000000f9c54b0000000004380000000003a80000000003900000000003880000000003380000000003300000000003200000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000001e8000000000170000000b53303000000000168000000cc550b0000000001500000000d53030000000d630300000011634300000078454b0000002c694b00000019d30300000015e3030000002c695300000019d5030054dcab3b360054dcab4b360000000002c00174db32f2e6000003d4c4c400000000038800000000015800000bb162c400000bd4c4c40154ab32f2ee00000000038805533b32eae605534b32eae60000000002c000000000015800000000032000000bd4c4c40154ab32faf600000000038805533b32fae605534b32fae60000000002c00000000001580000000002480000000001d0000000b8d713000000000450000000f9c54b0000000004380000000003a80000000003900000000003380000000003300000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000001e8000000000170000000b53303000000000168000000cc550b000000000150000000000110000000000108000000000100
private theorem chunk_ok_47 :
    (checkStream 281 stream_47 0xffffffff 0x7ff87fff).1 = true := by
  decide +kernel

private def stream_48 : Nat := 0xd530300000019c44300000068c19b0000000d630300000019d44300000034a19b00000011634300000078454b0000001a52c30000001662c300000030578b0000001ac4c30000001a54c300000059d50b000009ccd5040074dcab633e047524db633e0000000004380000000003a804053ce4dcae05053d24e4de0000000004380074e4db634e0000000003a80000000002c0000001a8e7040054dcab3b360054dcab4b360000000002c000000688674c0000000004380000000003a8000000000330000003b162c4000000000248000009ccd5040753633af2ee0000000003a804553ce2f2ee0154e34af2ee0000000003a80000000002c00154ab32f2ee00000688674c0000000004380000000003300000048c558c04553caafaf605553d22faf60000000004380753634afaf60000000003a8000001a8e70405534b32faf60000000003a80000000003300000000002c00000000002480000000001d0000003d4c4c40554c33aeae60154e4c2eae60000000002c0000001a8e70405533b32eae605534b32eae60000000002c00000000003a80000000003300000048c558c05553cc2fae60554c34afae60000000003a8000001a8e70405534b32fae60000000003a80000000003300000000002c0000000000248000008cc454c0000000004380000000001d0000000000158000000f1d58b000000000458000000f5c58b000000000450000000000420000000b9c5430000000003c00000000003900000000003880000000003380000000003200000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000002280000000002100000000001e80000000001d8000000000198000000000170000000b53303000000000168000000cc550b0000000001500000000d53030000000d630300000011634300000078454b0000001a52c30000001662c300000030674b00000078c15b0000001a54c30000003067530054dcab3b360054dcab4b360000000002c000000bd4c4c40154ab32f2ee0154ab32faf60000000002480000000003880000000001d00174db32f2e6000003d4c4c400000000038805533b32eae605534b32eae60000000002c00000048c558c05534b32fae60000000002c00000000002480000000001d0000000000158000000f1d58b000000000458000000d1635b000000000450000000f9c54b0000000004380000000003a80000000003900000000003380000000003300000000003200000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000001e8000000000170000000b53303000000000168000000cc550b0000000001500000000001080000000b581a0000002f56220000000d53030000000d630300000011634300000078454b0000002c694b0000001662c300000019d30300000078c15b0000002c695300000019d5030054dcab3b360054dcab4b360000000002c000000bd4c4c40154ab32f2ee0154ab32faf60000000002480000000003880000000001d00174db32f2e6000003d4c4c400000000038805533b32eae605534b32eae60000000002c00000048c558c05534b32fae60000000002c00000000002480000000001d0000000000158000000b8c753000000000458000000d1635b000000000450000000f9c54b0000000004380000000003a80000000003900000000003380000000003300000000003200000000003180000000002f00000000002d8000000d0654b0000000002b8000000cc654b0000000002400000000001e8000000000170000000b53303000000000168000000cc550b000000000150000000000110000000000108000000000100
private theorem chunk_ok_48 :
    (checkStream 227 stream_48 0xffffffff 0xfff87fff).1 = true := by
  decide +kernel

private def stream_49 : Nat := 0x2b340a
private theorem chunk_ok_49 :
    (checkStream 1 stream_49 0x27ffff 0x47fff).1 = true := by
  decide +kernel

private def stream_50 : Nat := 0x2b440a
private theorem chunk_ok_50 :
    (checkStream 1 stream_50 0xa7ffff 0x247fff).1 = true := by
  decide +kernel

private def stream_51 : Nat := 0x2b540a
private theorem chunk_ok_51 :
    (checkStream 1 stream_51 0x1a7ffff 0xa47fff).1 = true := by
  decide +kernel

private def stream_52 : Nat := 0xf3212
private theorem chunk_ok_52 :
    (checkStream 1 stream_52 0x9a7ffff 0x1a47fff).1 = true := by
  decide +kernel

private def stream_53 : Nat := 0xf4212
private theorem chunk_ok_53 :
    (checkStream 1 stream_53 0x29a7ffff 0x9a47fff).1 = true := by
  decide +kernel

private def stream_54 : Nat := 0xf5212
private theorem chunk_ok_54 :
    (checkStream 1 stream_54 0x69a7ffff 0x29a47fff).1 = true := by
  decide +kernel

private def stream_55 : Nat := 0xd530300000019c44300000078b11300000019d44300000034a19b00000078b15300000078c15300000078454b0000001a52c30000001ac4c30000001a54c300000059d50b04553caafaf605553d22faf6000000000438000009a8e7040753634afaf60000000001d80000000003a805553cc2fae60554c34afae60000000003a8000008cc454c0000000004380000000001580154ab32faf605553b32fae605534b32fae60000000003a800000000015800000688674c000000000438000000000330000000000420000000b9c5430000000003c00000000003900000000003880000000003180000000002f00000000002c0000000f4c1930000000002b8000000000248000000f4b1930000000002400000000002280000000002100000000001d0000000000198000000000170000000ecc153000000000168000000b542c30000000001500000000d530300000078b15300000078c15300000078454b0000001a52c300000030674b0000001a54c30000003067530154ab4b32fe05534b32fae6000000000158000000f9c54b0000000004380000000003a80000000003900000000003300000000003180000000002f00000000002c0000000f4c1930000000002b8000000000248000000f4b193000000000240000000000170000000ecc153000000000168000000b542c30000000001500000000001080000001152c300000054c0d300000019d44300000034a19b00000078b15300000078c1530000001a52c30000001a54c300000059d50b05553cc2fae60554c34afae60000000003a805553b32fae605534b32fae60000000003a8000000000330000000f1539b0000000004380000000004200000000003900000000003180000000002c0000000f4c1930000000002b8000000000248000000f4b193000000000240000000000228000000000210000000000170000000ecc153000000000168000000000158000000b542c30000000001500000001152c300000054c0d300000078b15300000078c1530000001a52c300000030674b0000001a54c300000030675305534b32fae60000000003a80000000003900000000003300000000003180000000002c0000000f4c1930000000002b8000000000248000000f4b193000000000240000000000170000000ecc153000000000168000000000158000000b542c30000000001500000000001080000000000c800000026a2220000000000e000000026a21a0000000000d00000002ac60a0000000000b000000019c44300000078b11300000019d44300000078b15300000078c1530000001ac4c30000001a54c300000059d50b00000031539b05553d22faf60555234afaf6000001ccd5040000000001680000000003a8000000000438000000000420000000b9c5430000000003c00000000003900000000003880000000002c00000000002480000000002100000000001d0000000000198000000b152c3000000000158000000b542c30000000001500000000ac6120000000000d000000019d44300000078b15300000078c1530000001a54c300000059d50b05053af9110605034af91106000001ccd5040000000001680000000003a80000000004200000000003900000000002c0000000000248000000000210000000b542c30000000001500001191100fe0000000000d00000000000c800000026a2220000000000e000000019c44300000078b11300000019d44300000078b15300000078c1530000001ac4c30000001a54c300000059d50b00000014e71305553d22faf60555234afaf6000001ccd5040000000001680000000003a8000000000438000000000420000000b9c5430000000003c00000000003900000000003880000000002c00000000002480000000002100000000001d0000000000198000000b152c3000000000158000000b542c300000000015000000019c44300000078b11300000019d44300000078b1530000001ac4c30000001a54c300000035439b00000059c54b05553d22faf60000000004380000000004200000009467130000000003c0000000b9d5030000000003a80000000003900000000003880000000002480000000002100000000001d0000000000198000000b152c3000000000158000000b542c30000000001500000000000e00000000ac61200000019c44300000078b1130000001ac4c300000059c54b050522f118fe0000000004380000009467130000000003c00000000003880000000001d0000000000198000000b152c30000000001580000000000e00000000000d000000019d44300000078b15300000078c1530000001a54c300000059d50b05053af9110605034af91106000001ccd5040000000001680000000003a80000000004200000000003900000000002c0000000000248000000000210000000b542c30000000001500000002ac6120000000000e00001191100fe0000000000d00000000000c80000000000b00000000f521a0000000001080000000000a00000000f421a000000000100
private theorem chunk_ok_55 :
    (checkStream 305 stream_55 0x69afffff 0x69a47fff).1 = true := by
  decide +kernel

private def stream_56 : Nat := 0x26221a
private theorem chunk_ok_56 :
    (checkStream 1 stream_56 0x6bafffff 0x69ac7fff).1 = true := by
  decide +kernel

private def stream_57 : Nat := 0xac60a0000002ec21a00000019c44300000078b11300000019d44300000078b15300000078c1530000001ac4c30000001a54c300000059d50b00000014e71305553d22faf60555234afaf60000000003a8000000000438000000000420000000b9c5430000000003c00000000003900000000003880000000002c00000000002480000000002100000000001d0000000000198000000b53303000000000168000000b152c3000000000158000000cc550b00000000015000000078b11300000078b1530000001ac4c30000003531a30522faf181560000000003900000000003880000000002480000000001d0000000b152c3000000000158000000cc550b00000000015000000000010000000019c44300000030a19b00000078b11300000019d44300000078b15300000078550b0000001ac2c30000001ac4c30000001a54c300000059c54b0455247afaf605553d22faf600000000042005552492f2de000008cc550c0000000004200000000001500000000004380000009467130000000003c0000000b9d5030000000003a800000000039000000000038800000094670b0000000003480000000003100000000002e80000000002480000000002100000000001d0000000f0b1930000000001c80000000001b0000000000198000000b152c300000000015800000078b11300000078550b0000001ac2c30000001ac4c301047af169560502f2d96956000000000150000000f9d50b0000000004200000000003880000000003100000000002e80000000001d0000000f0b1930000000001c8000000b152c30000000001580000000001000000000000e00000000058d10000001542c300000019c44300000030a19b00000078b1130000001ac2c30000001ac4c300000059c54b05552492f2de000000000438000000f5439b0000000004200000009467130000000003c000000000038800000094670b0000000003480000000003100000000001d0000000f0b1930000000001c80000000001b0000000000198000000b152c30000000001580000000001500000001542c300000078b1130000001ac2c30000001ac4c30502f2d969560000000003880000000003100000000001d0000000f0b1930000000001c8000000b152c30000000001580000000001500000000001000000000000e00000000000d00000000f521a0000000001080000000000f80000000000b0
private theorem chunk_ok_57 :
    (checkStream 147 stream_57 0x6bbfffff 0x6bac7fff).1 = true := by
  decide +kernel

private def stream_58 : Nat := 0xd530300000019c44300000078b11300000019d44300000034a19b00000078b15300000078c15300000078454b0000001a52c30000001ac4c30000001a54c300000059d50b04553caafaf605553d22faf6000000000438000009a8e7040753634afaf60000000001d80000000003a805553cc2fae60554c34afae60000000003a8000008cc454c0000000004380000000001580154ab32faf605553b32fae605534b32fae60000000003a800000000015800000688674c000000000438000000000330000000000420000000b9c5430000000003c00000000003900000000003880000000003180000000002f00000000002c0000000f4c1930000000002b8000000000248000000f4b1930000000002400000000002280000000002100000000001d0000000000198000000000170000000b53303000000000168000000cc550b0000000001500000000d530300000078b15300000078c15300000078454b0000001a52c300000030674b0000001a54c30000003067530154ab4b32fe05534b32fae6000000000158000000f9c54b0000000004380000000003a80000000003900000000003300000000003180000000002f00000000002c0000000f4c1930000000002b8000000000248000000f4b193000000000240000000000170000000b53303000000000168000000cc550b0000000001500000000001080000000b581a0000002f56220000000d530300000078b15300000078c15300000078454b0000002c694b00000019d3030000002c695300000019d5030154ab4b32fe05534b32fae6000000000158000000f9c54b0000000004380000000003a80000000003900000000003300000000003180000000002f00000000002c0000000f4c1930000000002b8000000000248000000f4b193000000000240000000000170000000b53303000000000168000000cc550b0000000001500000000001100000000001080000000001000000000d530300000019c44300000078b11300000019d44300000034a19b00000078b15300000078c15300000078454b0000001a52c30000001ac4c30000001a54c300000059d50b04553caafaf605553d22faf6000000000438000009a8e7040753634afaf60000000001d80000000003a805553cc2fae60554c34afae60000000003a8000008cc454c0000000004380000000001580154ab32faf605553b32fae605534b32fae60000000003a800000000015800000688674c000000000438000000000330000000000420000000b9c5430000000003c00000000003900000000003880000000003180000000002f00000000002c0000000f4c1930000000002b8000000000248000000f4b1930000000002400000000002280000000002100000000001d0000000000198000000000170000000b53303000000000168000000cc550b0000000001500000002b581a0000000001080000000d530300000078b11300000078b15300000078c15300000034b1a300000019d3030000001ac4c30000003531a300000019d50305534b32faf605534b32fae60000000001580000000003a80000000003900000000003880000000003300000000003180000000002c0000000f4c1930000000002b8000000000248000000f4b1930000000002400000000001d0000000000170000000b53303000000000168000000cc550b0000000001500000000d530300000078b11300000078b15300000078c15300000034b1a300000019d3030000002c6b130000003531a300000019d50305534b32faf605534b32fae60000000001580000000003a80000000003900000000003880000000003300000000003180000000002c0000000f4c1930000000002b8000000000248000000f4b1930000000002400000000001d0000000000170000000b53303000000000168000000cc550b0000000001500000000d530300000078b15300000078c15300000078454b0000002c694b00000019d3030000002c695300000019d5030154ab4b32fe05534b32fae6000000000158000000f9c54b0000000004380000000003a80000000003900000000003300000000003180000000002f00000000002c0000000f4c1930000000002b8000000000248000000f4b193000000000240000000000170000000b53303000000000168000000cc550b0000000001500000000001100000000001080000000001000000000000f800000026a2220000000000e000000006b22200000019c44300000078b11300000019d44300000078b15300000078c1530000001ac4c30000001a54c300000059d50b00000014e71305553d22faf60555234afaf60000000003a8000000000438000000000420000000b9c5430000000003c00000000003900000000003880000000002c00000000002480000000002100000000001d0000000000198000000b53303000000000168000000f4b113000000000158000000cc550b00000000015000000000eb1900000000010800000078b11300000078b1530000002c6b130000003531a30522faf181560000000003900000000003880000000002480000000001d0000000f4b113000000000158000000cc550b00000000015000000000010000000019c44300000030a19b00000078b11300000019d44300000078b15300000078550b0000001ac2c30000001ac4c30000001a54c300000059c54b0455247afaf605553d22faf600000000042005552492f2de000008cc550c0000000004200000000001500000000004380000009467130000000003c0000000b9d5030000000003a800000000039000000000038800000094670b0000000003480000000003100000000002e80000000002480000000002100000000001d0000000f0b1930000000001c80000000001b0000000000198000000cc454b00000000015800000000eb1900000000010800000078b11300000078550b0000002c6b0b0000002c6b1301047af169560502f2d96956000000000150000000f9d50b0000000004200000000003880000000003100000000002e80000000001d0000000f0b1930000000001c8000000cc454b0000000001580000000001000000000000e00000000f52220000000001100000000000f80000000000b000000026a21a0000000000d0
private theorem chunk_ok_58 :
    (checkStream 379 stream_58 0x6bbfffff 0x6bbc7fff).1 = true := by
  decide +kernel

private def stream_59 : Nat := 0x2ab40a
private theorem chunk_ok_59 :
    (checkStream 1 stream_59 0x13ffff 0x27fff).1 = true := by
  decide +kernel

private def stream_60 : Nat := 0x2ac40a
private theorem chunk_ok_60 :
    (checkStream 1 stream_60 0x53ffff 0x127fff).1 = true := by
  decide +kernel

private def stream_61 : Nat := 0xeb212
private theorem chunk_ok_61 :
    (checkStream 1 stream_61 0x453ffff 0x527fff).1 = true := by
  decide +kernel

private def stream_62 : Nat := 0xec212
private theorem chunk_ok_62 :
    (checkStream 1 stream_62 0x1453ffff 0x4527fff).1 = true := by
  decide +kernel

private def stream_63 : Nat := 0x15c44300000074b1130000000d630300000015e44300000038a15b00000074b19300000074c19300000058d1130000001662c30000001664c300000055e50b045d54db02f6055d551b02f6000000000450000009c8d704075b5b5302f60000000001600000000003b0055554f302ee0554f35302ee0000000003b0000008ac458c0000000004500000000001d0015cdb3b02f60555533b02ee0553533b02ee0000000003b00000000001d000000688578c000000000450000000000338000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000003200000000002d8000000f8c1530000000002c00000000002b8000000f8b1530000000002480000000002400000000002300000000002180000000001e8000000ecc1930000000001e0000000b942c30000000001c80000000001580000000001200000001162c300000058c0d300000015e44300000038a15b00000074b19300000074c1930000001662c30000001664c300000055e50b055554f302ee0554f35302ee0000000003b00555533b02ee0553533b02ee0000000003b0000000000338000000f1635b000000000450000000000428000000000398000000000320000000f8c1530000000002c00000000002b8000000f8b1530000000002480000000002400000000002300000000002180000000001e8000000ecc1930000000001e00000000001d0000000b942c30000000001c80000000000c80000002722220000000000e800000027221a0000000000d80000002b460a0000000000b800000015c44300000074b11300000015e44300000074b19300000074c1930000001664c300000055e50b00000031635b055d551b02f6055d1b5302f6000001ace5040000000001e00000000003b0000000000450000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000002b8000000000240000000000218000000b162c30000000001d0000000b942c30000000001c80000000001580000000001200000000b46120000000000d800000015e44300000074b19300000074c1930000001664c300000055e50b05255301110e05235301110e000001ace5040000000001e00000000003b00000000004280000000003980000000002b8000000000240000000000218000000b942c30000000001c80089211108fe0000000000d80000000000c80000002722220000000000e800000015c44300000074b11300000015e44300000074b19300000074c1930000001664c300000055e50b00000018d713055d551b02f6055d1b5302f6000001ace5040000000001e00000000003b0000000000450000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000002b8000000000240000000000218000000b162c30000000001d0000000b942c30000000001c800000000015800000000012000000015c44300000074b11300000015e44300000074b1930000001664c300000039435b00000055c58b055d551b02f60000000004500000000004280000009857130000000003d8000000b5e5030000000003b0000000000398000000cc6b13000000000388000000000240000000000218000000b162c30000000001d0000000b942c30000000001c80000000001580000000001200000000000e80000000b461200000015c44300000074b11300000055c58b058d1af120fe0000000004500000009857130000000003d8000000cc6b13000000000388000000b162c30000000001d00000000001580000000001200000000000e80000000000d800000015e44300000074b19300000074c1930000001664c300000055e50b05255301110e05235301110e000001ace5040000000001e00000000003b00000000004280000000003980000000002b8000000000240000000000218000000b942c30000000001c80000002b46120000000000e80089211108fe0000000000d80000000000c80000000000b80000000000a80000000ec21a0000000000f8
private theorem chunk_ok_63 :
    (checkStream 247 stream_63 0x6555fffff 0x14527fff).1 = true := by
  decide +kernel

private def stream_64 : Nat := 0x15c44300000074b1130000000d630300000015e44300000038a15b00000074b19300000074c19300000058d1130000001662c30000001664c300000055e50b045d54db02f6055d551b02f6000000000450000009c8d704075b5b5302f60000000001600000000003b0055554f302ee0554f35302ee0000000003b0000008ac458c0000000004500000000001d0015cdb3b02f60555533b02ee0553533b02ee0000000003b00000000001d000000688578c000000000450000000000338000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000003200000000002d8000000f8c1530000000002c00000000002b8000000f8b1530000000002480000000002400000000002300000000002180000000001e8000000b933030000000001e0000000cc650b0000000001c800000000015800000000012000000074b1130000000d630300000074b19300000074c19300000038b16300000015e30300000039316300000015e503055b533b02f60553533b02ee0000000001d00000000003b0000000000398000000cc6b13000000000388000000000338000000000320000000f8c1530000000002c00000000002b8000000f8b1530000000002480000000002400000000001e8000000b933030000000001e0000000cc650b0000000001c80000000001580000000000f80000002722220000000000e800000015c44300000074b11300000015e44300000074b19300000074c1930000001664c300000055e50b00000018d713055d551b02f6055d1b5302f60000000003b0000000000450000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000002b8000000000240000000000218000000b933030000000001e0000000f8b1130000000001d0000000cc650b0000000001c800000000015800000000012000000074b11300000074b19300000039316305a302f1795e000000000398000000cc6b13000000000388000000000240000000f8b1130000000001d0000000cc650b0000000001c80000000001580000000000f800000015c44300000030a15b00000074b11300000015e44300000074b19300000074650b0000001664c300000055c58b045d1c8302f6055d551b02f6000000000428057d1c8af2de000008ac650c0000000004280000000001c80000000004500000009857130000000003d8000000b5e5030000000003b0000000000398000000cc6b1300000000038800000098570b000000000360000000cc6b0b0000000003100000000002d0000000000240000000000218000000cc458b0000000001d0000000000158000000f0b15300000000015000000000013800000000012000000074b11300000074650b018482f1715e0782f2d9715e0000000001c8000000f5e50b000000000428000000cc6b13000000000388000000cc6b0b0000000003100000000002d0000000cc458b0000000001d0000000000158000000f0b1530000000001500000000000f80000000000e80000000000b800000027221a0000000000d80000000b460a0000002f421a00000015c44300000074b11300000015e44300000074b19300000074c1930000001664c300000055e50b00000018d713055d551b02f6055d1b5302f60000000003b0000000000450000000000428000000b5c5830000000003d8000000000398000000cc6b130000000003880000000002b8000000000240000000000218000000b933030000000001e0000000b162c30000000001d0000000cc650b0000000001c800000000015800000000012000000074b11300000074b19300000039316305a302f1795e000000000398000000cc6b13000000000388000000000240000000b162c30000000001d0000000cc650b0000000001c80000000001580000000000f800000015c44300000030a15b00000074b11300000015e44300000074b19300000074650b0000001664c300000055c58b045d1c8302f6055d551b02f6000000000428057d1c8af2de000008ac650c0000000004280000000001c80000000004500000009857130000000003d8000000b5e5030000000003b0000000000398000000cc6b1300000000038800000098570b000000000360000000cc6b0b0000000003100000000002d0000000000240000000000218000000b162c30000000001d0000000000158000000f0b15300000000015000000000013800000000012000000074b11300000074650b018482f1715e0782f2d9715e0000000001c8000000f5e50b000000000428000000cc6b13000000000388000000cc6b0b0000000003100000000002d0000000b162c30000000001d0000000000158000000f0b1530000000001500000000000f80000000000e80000000068d100000015c44300000030a15b00000074b1130000001942c300000055c58b057d1c8af2de000000000450000000f9435b0000000004280000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000cc6b0b000000000310000000b162c30000000001d00000000001c8000000000158000000f0b15300000000015000000000013800000000012000000074b1130000001942c30782f2d9715e000000cc6b13000000000388000000cc6b0b000000000310000000b162c30000000001d00000000001c8000000000158000000f0b1530000000001500000000000f80000000000e80000000000d80000000001000000000000b80000000000a800000026221a0000000000c8
private theorem chunk_ok_64 :
    (checkStream 337 stream_64 0x6555fffff 0x145a7fff).1 = true := by
  decide +kernel

private def stream_65 : Nat := 0x7422a
private theorem chunk_ok_65 :
    (checkStream 1 stream_65 0x65557ffff 0x414527fff).1 = true := by
  decide +kernel

private def stream_66 : Nat := 0x7322a
private theorem chunk_ok_66 :
    (checkStream 1 stream_66 0x25557ffff 0x214527fff).1 = true := by
  decide +kernel

private def stream_67 : Nat := 0x2f5212
private theorem chunk_ok_67 :
    (checkStream 1 stream_67 0x5557ffff 0x54527fff).1 = true := by
  decide +kernel

private def stream_68 : Nat := 0xb540a
private theorem chunk_ok_68 :
    (checkStream 1 stream_68 0x1557ffff 0x15527fff).1 = true := by
  decide +kernel

private def stream_69 : Nat := 0x2b340a
private theorem chunk_ok_69 :
    (checkStream 1 stream_69 0x1477ffff 0x14567fff).1 = true := by
  decide +kernel

private def stream_70 : Nat := 0x2b440a
private theorem chunk_ok_70 :
    (checkStream 1 stream_70 0x14f7ffff 0x14767fff).1 = true := by
  decide +kernel

private def stream_71 : Nat := 0xf3212
private theorem chunk_ok_71 :
    (checkStream 1 stream_71 0x1cf7ffff 0x14f67fff).1 = true := by
  decide +kernel

private def stream_72 : Nat := 0xf4212
private theorem chunk_ok_72 :
    (checkStream 1 stream_72 0x3cf7ffff 0x1cf67fff).1 = true := by
  decide +kernel

private def stream_73 : Nat := 0x74b1130000000d530300000004675300000019d2830000002c558b00000030558b0000001a52c30000001a54c30000001664c300000030579300000010e75300000034c79305553cc2fae60554c34afae60000000003a80554c4b302fe000000000240000009cd53040000000002b805553b32fae605534b32fae60000000003a800000c8c654c0000000002b80554b33302fe05553b5302fe0553534b02fe0000000003a80000000002b800000000024000000000033000000000044000000094e7130000000004380000000004200000000003b00000000003980000000003900000000003180000000002c00000000002480000000002280000000002100000009064cb0000000001e0000000b942c30000000001c80000000001700000009054cb000000000168000000000158000000b542c300000000015000000074b1130000000d53030000002c558b00000030558b0000001a52c300000030674b0000001a54c30000001664c300000030675300000079415b00000034c79305534b32fae600000c8c654c0000000002b805534b3302fe0553534b02fe0000000002b80000000002400000000004400000000003b00000000003a80000000003980000000003900000000003300000000003180000000002c00000000002480000009064cb0000000001e0000000b942c30000000001c80000000001700000009054cb000000000168000000000158000000b542c300000000015000000000010800000007342a0000000457930000002c654b00000078b15300000030654b00000078c1530000001a54c30000001664c300000030675300000010d7930555534b02fe0553534b02fe0000000003b00000000004280000000003a80000000003980000000003900000000002c00000000002b80000000002480000000002400000000002180000009064cb0000000001e0000000b942c30000000001c80000009054cb000000000168000000b542c30000000001500000000001080000000000f00000001152c300000004675300000019d2830000002c558b00000030558b0000001a52c30000001a54c30000001664c300000030579300000010e75305553cc2fae60554c34afae60000000003a80000048c654c0554c4b302fe000000000440000000000240000001cd530405553b32fae605534b32fae60000000003a80000048c654c0554b33302fe0000000004400000000002400000000001700000000003300754b352fae600000c8c654c00000000044005553b5302fe0553534b02fe0000000003a80000000002400000000002b800000094e7130000000004380000000004200000000003b00000000003980000000003900000000003180000000002c00000000002480000000002280000000002100000009064cb0000000001e0000000b942c30000000001c80000009054cb000000000168000000000158000000b542c30000000001500000001152c30000002c558b00000030558b0000001a52c300000030674b0000001a54c30000001664c300000030675300000079415b000001cd530405534b32fae60000000001700553534afae60000000002b8000001cd530405534b3302fe0000000001700553534b02fe0000000002b80000000002400000000003b00000000003a80000000003980000000003900000000003300000000003180000000002c00000000002480000009064cb0000000001e0000000b942c30000000001c80000009054cb000000000168000000000158000000b542c300000000015000000000010800000007342a0000000457930000002c654b00000078b15300000030654b00000078c1530000001a54c30000001664c300000030675300000010d7930555534b02fe0553534b02fe0000000003b00000000004280000000003a80000000003980000000003900000000002c00000000002b80000000002480000000002400000000002180000009064cb0000000001e0000000b942c30000000001c80000009054cb000000000168000000b542c30000000001500000000001080000000000f00000000000c800000007222a00000007322a00000078b1130000000d630300000004579300000015e2830000002c654b00000030654b0000001662c30000001a54c30000001664c300000030675300000010d79300000038c753055554f302ee0554f35302ee0000000003b00554f4e302fe000000000248000009ad63040000000002c00555533b02ee0553533b02ee0000000003b000000c8c558c0000000002c00554e33b02fe0555534b02fe0553534b02fe0000000003b00000000002c000000000024800000000033800000000045800000098d7130000000004500000000004280000000003a80000000003980000000003900000000003200000000002b80000000002400000000002300000000002180000000001e80000009064cb0000000001e00000000001d0000000b942c30000000001c80000009054cb000000000168000000b542c30000000001500000001162c300000004579300000015e2830000002c654b00000030654b0000001662c30000001a54c30000001664c300000030675300000010d793055554f302ee0554f35302ee0000000003b00000048c558c0554f4e302fe000000000458000000000248000001ad63040555533b02ee0553533b02ee0000000003b00000048c558c0554e33b02fe0000000004580000000002480000000001e80000000003380754e34b02ee00000c8c558c0000000004580555534b02fe0553534b02fe0000000003b00000000002480000000002c000000098d7130000000004500000000004280000000003a80000000003980000000003900000000003200000000002b80000000002400000000002300000000002180000009064cb0000000001e00000000001d0000000b942c30000000001c80000009054cb000000000168000000b542c30000000001500000000000c80000000001080000000000f00000000000c00000000f421a0000000001000000000ec21a0000000000f8
private theorem chunk_ok_73 :
    (checkStream 367 stream_73 0x3cffffff 0x3cf67fff).1 = true := by
  decide +kernel

private def stream_74 : Nat := 0x26221a
private theorem chunk_ok_74 :
    (checkStream 1 stream_74 0x3effffff 0x3cfe7fff).1 = true := by
  decide +kernel

private def stream_75 : Nat := 0x7222a00000007322a00000007422a00000078b1130000000d630300000004579300000015e2830000002c654b00000030654b0000001662c30000001a54c30000001664c300000030675300000010d79300000011d58b055554f302ee0554f35302ee0000000003b00554f4e302fe000000000248000009ad63040000000002c00555533b02ee0553533b02ee0000000003b000000c8c558c0000000002c00554e33b02fe0555534b02fe0553534b02fe0000000003b00000000002c000000000024800000000033800000000045800000098d7130000000004500000000004280000000003a80000000003980000000003900000000003200000000002b80000000002400000000002300000000002180000000001e8000000b933030000000001e00000000001d0000000f0b1930000000001c8000000b53303000000000168000000f0b15300000000015000000078b1130000000d630300000004579300000015e2830000002c654b00000030654b0000001662c30000002c69530000001664c300000019d50300000010d79300000038c753055554f302ee0554f35302ee0000000003b00554f4e302fe000000000248000009ad63040000000002c00555533b02ee0553533b02ee0000000003b000000c8c558c0000000002c00554e33b02fe0555534b02fe0553534b02fe0000000003b00000000002c000000000024800000000033800000000045800000098d7130000000004500000000004280000000003a80000000003980000000003900000000003200000000002b80000000002400000000002300000000002180000000001e8000000b933030000000001e00000000001d0000000f0b1930000000001c8000000b53303000000000168000000f0b1530000000001500000000001000000002b581a00000078b1130000000d63030000002c654b00000030654b00000038b16300000015e3030000002c695300000039316300000019d50300000015e5030553533b02ee0553534b02ee0000000002c00553533b02fe0553534b02fe0000000002c00000000002480000000003b00000000003a80000000003980000000003900000000003380000000003200000000002b80000000002400000000001e8000000b933030000000001e00000000001d0000000f0b1930000000001c8000000b53303000000000168000000f0b1530000000001500000000001000000000000f80000000001100000000001080000000000f0
private theorem chunk_ok_75 :
    (checkStream 151 stream_75 0x3fffffff 0x3efe7fff).1 = true := by
  decide +kernel

private def stream_76 : Nat := 0x74b1130000000d530300000004675300000019d2830000002c558b00000030558b0000001a52c30000001a54c30000001664c300000030579300000010e75300000011e54b05553cc2fae60554c34afae60000000003a80554c4b302fe000000000240000009cd53040000000002b805553b32fae605534b32fae60000000003a800000c8c654c0000000002b80554b33302fe05553b5302fe0553534b02fe0000000003a80000000002b800000000024000000000033000000000044000000094e7130000000004380000000004200000000003b00000000003980000000003900000000003180000000002c0000000000248000000000228000000000210000000b933030000000001e0000000f0b1930000000001c8000000000170000000b53303000000000168000000000158000000f0b15300000000015000000074b1130000000d53030000002c558b00000030558b0000001a52c300000030674b0000001a54c30000001664c300000030675300000079415b00000011e54b05534b32fae600000c8c654c0000000002b805534b3302fe0553534b02fe0000000002b80000000002400000000004400000000003b00000000003a80000000003980000000003900000000003300000000003180000000002c0000000000248000000b933030000000001e0000000f0b1930000000001c8000000000170000000b53303000000000168000000000158000000f0b1530000000001500000000001080000002f562200000074b1130000000d53030000002c558b00000030558b0000002c694b00000019d3030000002c69530000001664c300000019d50300000079415b00000011e54b05534b32fae600000c8c654c0000000002b805534b3302fe0553534b02fe0000000002b80000000002400000000004400000000003b00000000003a80000000003980000000003900000000003300000000003180000000002c0000000000248000000b933030000000001e0000000f0b1930000000001c8000000000170000000b53303000000000168000000000158000000f0b15300000000015000000000011000000000010000000074b1130000000d530300000004675300000019d2830000002c558b00000030558b0000001a52c30000001a54c30000002c599300000015e50300000010e75300000034c79305553cc2fae60554c34afae60000000003a80554c4b302fe000000000240000009cd53040000000002b805553b32fae605534b32fae60000000003a800000c8c654c0000000002b80554b33302fe05553b5302fe0553534b02fe0000000003a80000000002b800000000024000000000033000000000044000000094e7130000000004380000000004200000000003b00000000003980000000003900000000003180000000002c0000000000248000000000228000000000210000000b933030000000001e0000000f0b1930000000001c8000000000170000000b53303000000000168000000000158000000f0b1530000000001500000000f56220000000001100000002b581a00000000010800000074b1130000000d53030000002c558b00000030558b00000034b1a300000019d3030000003531a30000002c599300000019d50300000015e50305534b32fae60553534afae60000000002b805534b3302fe0553534b02fe0000000002b80000000002400000000003b00000000003a80000000003980000000003900000000003300000000003180000000002c0000000000248000000b933030000000001e0000000f0b1930000000001c8000000000170000000b53303000000000168000000000158000000f0b15300000000015000000074b1130000000d53030000002c558b00000030558b0000002c694b00000019d3030000002c695300000019d50300000015e50305534b32fae60553534afae60000000002b800000bb0e4c405534b3302fe0553534b02fe0000000002b80000000003980000000002400000000003b00000000003a80000000003900000000003300000000003180000000002c0000000000248000000b933030000000001e0000000f0b1930000000001c8000000000170000000b53303000000000168000000000158000000f0b1530000000001500000000001100000000001000000000000f800000007342a00000007442a0000000457930000002c654b00000078b15300000030654b00000078c1530000001a54c30000001664c300000030675300000010d7930555534b02fe0553534b02fe0000000003b00000000004280000000003a80000000003980000000003900000000002c00000000002b8000000000248000000000240000000000218000000b933030000000001e0000000f0b1930000000001c8000000b53303000000000168000000f0b1530000000001500000000457930000002c654b00000078b15300000030654b00000078c1530000002c69530000001664c300000019d50300000010d7930555534b02fe0553534b02fe0000000003b00000000004280000000003a80000000003980000000003900000000002c00000000002b8000000000248000000000240000000000218000000b933030000000001e0000000f0b1930000000001c8000000b53303000000000168000000f0b1530000000001500000000001000000002b581a0000002c654b00000078b15300000030654b00000078c1530000002c695300000039316300000019d50300000015e5030553534b02fe0000000003b00000000003a80000000003980000000003900000000002c00000000002b8000000000248000000000240000000b933030000000001e0000000f0b1930000000001c8000000b53303000000000168000000f0b1530000000001500000000001000000000000f80000000001100000000001080000000000f0
private theorem chunk_ok_76 :
    (checkStream 353 stream_76 0x3fffffff 0x3ffe7fff).1 = true := by
  decide +kernel

private def stream_77 : Nat := 0x2a340a
private theorem chunk_ok_77 :
    (checkStream 1 stream_77 0x9ffff 0x17fff).1 = true := by
  decide +kernel

private def stream_78 : Nat := 0xe3212
private theorem chunk_ok_78 :
    (checkStream 1 stream_78 0x209ffff 0x97fff).1 = true := by
  decide +kernel

private def stream_79 : Nat := 0x11d44300000070b15300000011e44300000038a11b00000070b19300000051e54b057d4ceb02fe057d4d3302fe000000000458057d4ceb02ee057d4d3302ee000000000458000000000248000000000440000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc6953000000000390000000d8d11b000000000350000000b8b163000000000320000000b952c3000000000240000000f8b1130000000001d00000000001c80000000001b80000000001a000000000015000000000012800000011e44300000038a11b00000070b1930000001562c300000051e54b057d4ceb02ee000000f5631b000000000458000000000440000000d9511b0000000003c8000000b93163000000000398000000d8d11b000000000350000000b8b163000000000320000000000248000000b952c3000000000240000000f8b1130000000001d00000000001c80000000001b80000000001a00000000000d000000027422a00000000011000000027222a0000000000f000000027221a0000000000d80000002b560a0000000000c000000011d44300000070b15300000011e44300000070b19300000051e54b00000035631b057d4d3302fe000000000458000000000440000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc6953000000000390000000b562c3000000000248000000b952c30000000002400000000001c80000000001a00000000001500000000001280000000b56120000000000d800000011e44300000070b19300000051e54b05ad4b01190e000000000440000000d9511b0000000003c8000000b93163000000000398000000b952c30000000002400000000001c80000000001a002a9211909060000000000d80000000000d000000027422a00000000011000000027222a0000000000f000000011d44300000070b15300000011e44300000070b19300000051e54b00000018c753057d4d3302fe000000000458000000000440000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc6953000000000390000000b562c3000000000248000000b952c30000000002400000000001c80000000001a000000000015000000000012800000027442a00000000011000000011d44300000070b15300000011e44300000070b19300000039531b00000051d58b057d4d3302fe000003b0e4c40000000003980000000004580000000004400000009847530000000003e0000000b1e5430000000003c8000000cc6953000000000390000000b562c3000000000248000000b952c30000000002400000000001c80000000001a000000000015000000000012800000011d44300000070b15300000011e44300000070b19300000039531b00000051d58b057d4d3302fe0000000004580000000004400000009847530000000003e0000000b1e5430000000003c8000000cc5993000000000398000000b531a3000000000390000000b562c3000000000248000000b952c30000000002400000000001c80000000001a00000000001500000000001280000000001100000000000f00000000b561200000011d44300000070b15300000051d58b05ad32f921060000000004580000009847530000000003e0000000b531a3000000000390000000b562c30000000002480000000001500000000001280000000000f00000000000d800000011e44300000070b19300000051e54b05ad4b01190e000000000440000000d9511b0000000003c8000000b93163000000000398000000b952c30000000002400000000001c80000000001a00000002b56120000000000f002a9211909060000000000d80000000000d00000000000c00000000000a8
private theorem chunk_ok_79 :
    (checkStream 231 stream_79 0x1b2dfffff 0x2097fff).1 = true := by
  decide +kernel

private def stream_80 : Nat := 0x11d44300000070b15300000011e44300000038a11b00000070b19300000051e54b057d4ceb02fe057d4d3302fe000000000458057d4ceb02ee057d4d3302ee000000000458000000000248000000000440000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc6953000000000390000000d8d11b000000000350000000b8b163000000000320000000cc654b000000000240000000f8b1130000000001d00000000001c80000000001b80000000001a000000000015000000000012800000027422a00000000011000000027222a0000000000f000000011d44300000070b15300000011e44300000070b19300000051e54b00000018c753057d4d3302fe000000000458000000000440000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc6953000000000390000000f8b153000000000248000000cc654b0000000002400000000001c80000000001a000000000015000000000012800000027442a00000000011000000011d44300000034a11b00000070b15300000011e44300000070b19300000051d58b057d34bb02fe057d4d3302fe000000000440000003b0e4c4000000000398057d34bafae6057d4d32fae60000000004400000000002400000000004580000009847530000000003e0000000b1e5430000000003c8000000cc695300000000039000000098474b000000000368000000cc694b000000000318000000cc558b0000000002480000000001c80000000001a0000000f4b11300000000015800000000015000000000014000000000012800000011d44300000034a11b00000070b15300000011e44300000070b19300000051d58b057d34bb02fe057d4d3302fe000000000440057d34bafae6057d4d32fae60000000004400000000002400000000004580000009847530000000003e0000000b1e5430000000003c8000000cc5993000000000398000000b531a300000000039000000098474b000000000368000000b4b1a3000000000318000000cc558b0000000002480000000001c80000000001a0000000f4b1130000000001580000000001500000000001400000000001280000000001100000000000f00000000000c000000027221a0000000000d80000000b560a0000002f521a00000011d44300000070b15300000011e44300000070b19300000051e54b00000018c753057d4d3302fe000000000458000000000440000000b1d5830000000003e0000000d9511b0000000003c8000000b93163000000000398000000cc6953000000000390000000b562c3000000000248000000cc654b0000000002400000000001c80000000001a000000000015000000000012800000027442a00000000011000000011d44300000034a11b00000070b15300000011e44300000070b19300000051d58b057d34bb02fe057d4d3302fe000000000440057d34bafae6057d4d32fae6000000000440000000000240000009c8d8c40000000003980000000004580000009847530000000003e0000000b1e5430000000003c8000000cc695300000000039000000098474b000000000368000000b662c3000000000320000000cc694b000000000318000000b562c30000000002480000000001c80000000001a0000000f4b113000000000158000000000150000000a8b16300000000014800000000014000000000012800000011d44300000034a11b00000070b15300000011e44300000070b19300000051d58b057d34bb02fe057d4d3302fe000000000440057d34bafae6057d4d32fae60000000004400000000002400000000004580000009847530000000003e0000000b1e5430000000003c8000000cc5993000000000398000000b531a300000000039000000098474b000000000368000000b4b1a3000000000318000000b562c30000000002480000000001c80000000001a0000000f4b1130000000001580000000001500000000001400000000001280000000001100000000000f0000000006ad100000011d44300000034a11b00000070b1530000001952c300000051d58b057d34bafae6000000000458000000f9531b0000000004400000009847530000000003e0000000b531a300000000039000000098474b000000000368000000b4b1a3000000000318000000b562c3000000000248000000000240000000f4b1130000000001580000000001500000000001400000000001280000000000f00000000000d80000000001080000000000c00000000000a800000026a21a0000000000d0
private theorem chunk_ok_80 :
    (checkStream 279 stream_80 0x1b2dfffff 0x2197fff).1 = true := by
  decide +kernel

private def stream_81 : Nat := 0x73222
private theorem chunk_ok_81 :
    (checkStream 1 stream_81 0x1b2cfffff 0x102097fff).1 = true := by
  decide +kernel

private def stream_82 : Nat := 0x2f4212
private theorem chunk_ok_82 :
    (checkStream 1 stream_82 0xb2cfffff 0x22097fff).1 = true := by
  decide +kernel

private def stream_83 : Nat := 0xb440a
private theorem chunk_ok_83 :
    (checkStream 1 stream_83 0x92cfffff 0x2897fff).1 = true := by
  decide +kernel

private def stream_84 : Nat := 0x70b15300000004671300000019c2830000002c458b0000001ac2c30000001ac4c300000015e50b00000014e71305552492f2de0555249482f60000000001c800000000043800000000042800000090e7530000000004200000009467130000000003c000000000038800000094670b00000000034800000000031000000094650b0000000002d00000000001d00000000001b0000000000198000000f4b11300000000015800000000015000000000eb1900000000010800000070b1530000002c458b0000002c6b0b0000002c6b1300000015e50b0502f2d96956050482f169560000000001c800000000042800000000038800000000031000000094650b0000000002d00000000001d0000000f4b1130000000001580000000001500000000001000000000734220000002c650b00000078b1130000002c6b13070302f1796e000000b93163000000000398000000000388000000f4b1930000000002400000000001d00000000001c8000000f4b1130000000001580000000001000000000000e800000007222200000007322200000004479300000011e2830000002c650b00000078b1530000002c6b1300000014c793057d4ceb02ee05754ceb02f60000000001d000000098c753000000000458000000000440000000d9511b0000000003c8000000b93163000000000398000000000388000000d8d11b000000000350000000b8b163000000000320000000000248000000f4b1930000000002400000000001c80000000001b80000000001a0000000f4b1130000000001580000000001000000000000e80000000000b800000070b15300000004671300000019c2830000002c458b0000001ac2c30000001ac4c300000030d79300000014e71305552492f2de0555249482f60000000001c800000000043800000000042800000090e7530000000004200000009467130000000003c000000000038800000094670b00000000034800000000031000000094650b0000000002d00000000001d00000000001b0000000000198000000b152c300000000015800000000015000000070b1530000002c458b0000001ac2c30000001ac4c300000030d7930502f2d96956050482f169560000000001c800000000042800000000038800000000031000000094650b0000000002d00000000001d0000000b152c30000000001580000000001500000000001000000000734220000002c650b00000078b1130000001ac4c3070302f1796e000000b93163000000000398000000000388000000b952c30000000002400000000001d00000000001c8000000b152c30000000001580000000001000000000000e80000001542c300000004671300000019c2830000002c458b0000001ac2c30000001ac4c300000014e71305552492f2de0575249302f6000003b0e4c40000000003980000000001c800000000043800000090e7530000000004200000009467130000000003c000000000038800000094670b000000000348000000000310000000b952c30000000002400000000001d00000000001b0000000000198000000b152c30000000001580000000001500000001542c30000002c458b0000001ac2c30000001ac4c30502f2d96956070302f16956000003b0e4c40000000003980000000001c8000000000388000000000310000000b952c30000000002400000000001d0000000b152c30000000001580000000001500000000001000000000734220000002c650b00000078b1130000001ac4c3070302f1796e000000b93163000000000398000000000388000000b952c30000000002400000000001d00000000001c8000000b152c30000000001580000000001000000000000e80000000000d000000007222200000007322200000004479300000011e2830000002c650b00000078b1530000001ac4c300000014c793057d4ceb02ee05754ceb02f60000000001d000000098c753000000000458000000000440000000d9511b0000000003c8000000b93163000000000398000000000388000000d8d11b000000000350000000b8b163000000000320000000000248000000b952c30000000002400000000001c80000000001b80000000001a0000000b152c30000000001580000000001000000000000e80000000000b80000000f521a0000000001080000000000a000000027422a0000000001100000000f52120000000000f00000000f32120000000000d80000002b540a0000000000c00000002b340a0000000000a8
private theorem chunk_ok_84 :
    (checkStream 273 stream_84 0x924fffff 0x20d7fff).1 = true := by
  decide +kernel

private def stream_85 : Nat := 0x6b222
private theorem chunk_ok_85 :
    (checkStream 1 stream_85 0x924bffff 0x82097fff).1 = true := by
  decide +kernel

private def stream_86 : Nat := 0x2ec212
private theorem chunk_ok_86 :
    (checkStream 1 stream_86 0x124bffff 0x12097fff).1 = true := by
  decide +kernel

private def stream_87 : Nat := 0xac40a
private theorem chunk_ok_87 :
    (checkStream 1 stream_87 0x24bffff 0x2497fff).1 = true := by
  decide +kernel

private def stream_88 : Nat := 0x2ab40a
private theorem chunk_ok_88 :
    (checkStream 1 stream_88 0x21bffff 0x20b7fff).1 = true := by
  decide +kernel

private def stream_89 : Nat := 0xeb212
private theorem chunk_ok_89 :
    (checkStream 1 stream_89 0x61bffff 0x21b7fff).1 = true := by
  decide +kernel

private def stream_90 : Nat := 0xb440a0000000b540a0000002f42120000002f521200000007322200000007322a0000002f522200000004571300000015c2830000002c454b00000070b19300000019d50b00000018d713057d1c8af2de055d1c8c7af600000000015000000000045000000090d7930000000004280000000004200000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000cc6b0b00000000031000000098550b0000000002e8000000f8b1130000000001d00000000001c80000000001580000000001380000000001200000002c454b00000070b19300000019d50b0782f2d9715e05847af1715e000000000150000000000420000000cc6b13000000000388000000cc6b0b00000000031000000098550b0000000002e8000000f8b1130000000001d00000000001c80000000001580000000000f800000006b4220000002c550b00000074b1130782faf18176000000b531a3000000000390000000cc6b13000000000388000000f8b153000000000248000000f8b1130000000001d00000000001580000000001500000000000f80000000000e000000000011000000006a22200000006b22200000004475300000011d2830000002c550b00000074b19300000019c54b00000018c753057d34bafae6055d34bcaafe00000000015800000000045800000094c7930000000004400000000004380000009847530000000003e0000000cc695300000000039000000098474b000000000368000000cc694b00000000031800000098454b0000000002f0000000f8b15300000000024800000000024000000000015000000000014000000000012800000004475300000011d2830000002c550b00000074b19300000018c753057d34bafae6057d34bafaf600000000015800000000045800000094c7930000000004400000009847530000000003e0000000b531a3000000000390000000cc6b1300000000038800000098474b000000000368000000b4b1a3000000000318000000f8b153000000000248000000000240000000f8b1130000000001d00000000001500000000001400000000001280000000001100000000000f80000000000e00000000000b00000002f522200000004571300000015c2830000002c454b00000070b19300000030e75300000018d713057d1c8af2de055d1c8c7af600000000015000000000045000000090d7930000000004280000000004200000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000cc6b0b00000000031000000098550b0000000002e8000000b162c30000000001d00000000001c80000000001580000000001380000000001200000002c454b00000070b19300000030e7530782f2d9715e05847af1715e000000000150000000000420000000cc6b13000000000388000000cc6b0b00000000031000000098550b0000000002e8000000b162c30000000001d00000000001c80000000001580000000000f800000006b4220000002c550b00000074b1130782faf18176000000b531a3000000000390000000cc6b13000000000388000000b562c3000000000248000000b162c30000000001d00000000001580000000001500000000000f80000000000e000000004571300000015c2830000002c454b0000001942c300000018d713057d1c8af2de057d1c8afaf6000003d0d4c400000000039000000000015000000000045000000090d7930000000004280000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000cc6b0b000000000310000000b562c3000000000248000000b162c30000000001d00000000001c80000000001580000000001380000000001200000002c454b0000001942c30782f2d9715e0782faf1715e000003d0d4c4000000000390000000000150000000cc6b13000000000388000000cc6b0b000000000310000000b562c3000000000248000000b162c30000000001d00000000001c80000000001580000000000f800000006b4220000002c550b00000074b1130782faf18176000000b531a3000000000390000000cc6b13000000000388000000b562c3000000000248000000b162c30000000001d00000000001580000000001500000000000f80000000000e00000000000d800000000011000000006a22200000006b22200000004475300000011d2830000002c550b00000074b19300000034e71300000018c753057d34bafae6055d34bcaafe00000000015800000000045800000094c7930000000004400000000004380000009847530000000003e0000000cc695300000000039000000098474b000000000368000000cc694b00000000031800000098454b0000000002f0000000b562c300000000024800000000024000000000015000000000014000000000012800000004475300000011d2830000002c550b00000074b19300000018c753057d34bafae6057d34bafaf600000000015800000000045800000094c7930000000004400000009847530000000003e0000000b531a3000000000390000000cc6b1300000000038800000098474b000000000368000000b4b1a3000000000318000000b562c3000000000248000000000240000000b162c30000000001d000000000015000000000014000000000012800000000011000000004475300000011d2830000002c550b0000001952c300000018c753057d34bafae6057d34bafaf6000003d4c4c400000000038800000000015800000000045800000094c7930000000004400000009847530000000003e0000000cc695300000000039000000098474b000000000368000000cc694b000000000318000000b562c3000000000248000000000240000000b162c30000000001d000000000015000000000014000000000012800000004475300000011d2830000002c550b0000001952c300000018c753057d34bafae6057d34bafaf600000000015800000000045800000094c7930000000004400000009847530000000003e0000000b531a3000000000390000000cc6b1300000000038800000098474b000000000368000000b4b1a3000000000318000000b562c3000000000248000000000240000000b162c30000000001d00000000001500000000001400000000001280000000001100000000000d80000000000f80000000000e00000000000b00000000000a80000000001080000000001000000000000f00000000000e80000000000c00000000000b8
private theorem chunk_ok_90 :
    (checkStream 395 stream_90 0x61fffff 0x61b7fff).1 = true := by
  decide +kernel

private def stream_91 : Nat := 0x2b340a
private theorem chunk_ok_91 :
    (checkStream 1 stream_91 0x63fffff 0x61f7fff).1 = true := by
  decide +kernel

private def stream_92 : Nat := 0xf3212
private theorem chunk_ok_92 :
    (checkStream 1 stream_92 0xe3fffff 0x63f7fff).1 = true := by
  decide +kernel

private def stream_93 : Nat := 0x7222200000007322200000011d28300000004479300000011e2830000002c650b0000002c558b0000001ac4c300000034e71300000015c58b057cecbb02ee057d4ceb02ee0000000004400574ecdb02f60000000001d000000bd152c4000000000158057cecbaeae6057d4ceaeae6000000000440055cecdaf2e60000000001d0000003d4c4c40554ecdcbcae05554cecdcae0000000004400000000001d0000000000158000000000240000000b1d58b000000000458000000000450000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000001c80000000001b80000000001a000000000014000000011d28300000004479300000011e2830000002c650b0000002c558b0000002c6b1300000019c54b00000038d713057cecbb02ee057d4ceb02ee0000000004400574ecdb02f60000000001d000000bd152c4000000000158057cecbaeae6057d4ceaeae6000000000440055cecdaf2e60000000001d0000003d4c4c40554ecdcbcae05554cecdcae0000000004400000000001d0000000000158000000000240000000b1d58b000000000458000000000450000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000001c80000000001b80000000001a000000000014000000000010800000007342a00000011d28300000011e2830000002c654b00000078b15300000019c54b00000038d713057cecbaeae6055cecdcbae60000000001d0055cecbcaaee0554ecdcbcae0000000001d000000000015800000098c753000000000458000000000450000000b1e54b000000000440000000000438000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000002400000000001b80000000001400000000001080000000000f000000027422a00000000011000000007222a00000007322a00000004475300000011d2830000002c550b00000011e2830000002c654b00000019c54b00000038d713057cecbafae6057d34bafae6000000000458057cbcaafaf6000003d4c4c4000000000388000000000158057cecbaeae6057d34baeae6000000000458057cbcaaf2ee000003d4c4c4000000000388000000000158000003b162c400000000032000000000024800000bd4c4c4055cdcbaf2e60000000003880554ecdcbcae055534dcbcae0000000004580000000001580000000001d0000000000450000000b1e54b0000000004400000000004380000009847530000000003e0000000cc695300000000039000000098474b000000000368000000b1e343000000000350000000cc694b00000000031800000098454b0000000002f0000000b163430000000002d80000000002400000000001b800000000015000000000014000000000012800000004475300000011d2830000002c550b00000011e2830000002c654b00000019c54b00000038d713057cecbafae6057d34bafae6000000000458057cbcaafaf600000000015800000bb162c40000000001d0057cecbaeae6057d34baeae600000000045800000bd4c4c40000000001d0057cbcaaf2ee0554ecdcbcae055534dcbcae0000000004580000000001d0000000000158000000000248000000000450000000b1e54b0000000004400000000004380000009847530000000003e0000000b531a3000000000390000000cc6b1300000000038800000098474b000000000368000000b1e343000000000350000000cc598b000000000320000000b4b1a300000000031800000098454b0000000002f0000000b163430000000002d80000000002400000000001b80000000001500000000001400000000001280000000001100000000001080000000000f00000000000c00000000001000000000000e8
private theorem chunk_ok_93 :
    (checkStream 265 stream_93 0x9effffff 0xe3f7fff).1 = true := by
  decide +kernel

private def stream_94 : Nat := 0x2c550b00000004671300000019c2830000002c458b00000019d2830000001ac2c30000001a52c30000001ac4c300000015e50b00000034c793000000cc454c05552492f2de0000000004380554c492e2de0554ac92e2de00000000043800000bb0e4c40554b49302de0000000003980000000002400000000001580574948302f6000003b0e4c4000000000398000003d152c40000000002400574948302e6000003b0e4c40000000003980554c4b494860554b4ac94860000000004380000000002400000000001580000000001c8000000000440000000000428000000b9d50b0000000004200000009467130000000003c000000000038800000094670b000000000348000000b9d30300000000033000000000031800000000031000000098454b0000000002f000000094650b0000000002d0000000b953030000000002b80000000002280000000001d00000000001b000000000019800000000015000000000eb190000000001080000002c550b0000002c458b0000001ac2c30000001ac4c300000015e50b00000034e71300000079531b0502f2d969560504aad96956000000000158058483016956000003b0e4c40000000003980000000001c80504b2d969560504b48169560000000001c800000000024000000000044000000000043800000000042800000000038800000000031000000098454b0000000002f000000094650b0000000002d0000000b953030000000002b80000000001d00000000001500000002c550b0000002c458b0000002c6b0b0000002c6b1300000015e50b00000019c54b00000079531b0502f2d969560504aad96956000000000158058483016956000003b0e4c40000000003980000000001c80504b2d969560504b48169560000000001c800000000024000000000044000000000043800000000042800000000038800000000031000000098454b0000000002f000000094650b0000000002d0000000b953030000000002b80000000001d000000000015000000000010800000000010000000000eb110000000000f000000007342200000011d2830000000447930000002c650b00000078b1130000001ac4c300000034e713070302f1796e0584ab01796e0000000001580582f2e1796e000003d152c40000000003180504bca9796e05054ca9796e000000000440000000000158000000000240000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000b153830000000002f00000000001d00000000001c80000000001a000000000014000000011d2830000000447930000002c650b00000078b1130000002c6b1300000019c54b070302f1796e0584ab01796e0000000001580582f2e1796e000003d152c40000000003180504bca9796e05054ca9796e000000000440000000000158000000000240000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000b153830000000002f00000000001d00000000001c80000000001a000000000014000000000010800000007342a00000011d2830000002c654b00000019c54b0584bae1796e000003d152c40000000003180504bca9796e000000000158000000b1e54b000000000440000000000438000000b1d383000000000368000000b153830000000002f00000000002400000000001400000000001080000000000f00000000001000000000000e80000000f52220000000001100000002b580a0000000000c0
private theorem chunk_ok_94 :
    (checkStream 217 stream_94 0x9effffff 0xebf7fff).1 = true := by
  decide +kernel

private def stream_95 : Nat := 0x6b222
private theorem chunk_ok_95 :
    (checkStream 1 stream_95 0x9e7fffff 0x8e3f7fff).1 = true := by
  decide +kernel

private def stream_96 : Nat := 0x6a222
private theorem chunk_ok_96 :
    (checkStream 1 stream_96 0x1e7fffff 0x1e3f7fff).1 = true := by
  decide +kernel

private def stream_97 : Nat := 0xb580a0000000722220000000732220000002f522200000007222a00000007322a00000004571300000015c2830000002c454b0000002c650b00000015e2830000001662c300000019d50b00000038c753000000ac458c057d1c8af2de000000000450055cf48aeade055cdc8aeade00000000045000000bd0d4c4055ce48afade0000000003900000000002480000000001d0057c8c7afaf6000003d0d4c4000000000390000003b162c400000000024805748c7afaee000003d0d4c40000000003900554f4e48c7e0554e4dc8c7e0000000004500000000002480000000001d0000000000150000000000458000000b5e50b0000000004280000000004200000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000b5e303000000000338000000000320000000cc6b0b00000000031000000098550b0000000002e8000000d8d1130000000002d8000000b563030000000002c00000000002300000000001c80000000001580000000001380000000001200000002c454b0000002c650b00000019d50b00000038d71300000075631b0782f2d9715e0584dad9715e0000000001d005847af9715e000003d0d4c40000000003900000000001500584e2d9715e0504e479715e000000000150000000000248000000000458000000000450000000000420000000cc6b13000000000388000000cc6b0b00000000031000000098550b0000000002e8000000d8d1130000000002d8000000b563030000000002c00000000001c80000000001580000000000f800000006b4220000000447530000002c550b00000074b11300000011e28300000038d7130782faf181760584daf981760000000001d00782f2e98176000003b162c40000000003200504ecd98176050534d981760000000004580000000001d00000000002480000000004500000009847530000000003e0000000b531a3000000000390000000cc6b13000000000388000000b1e343000000000350000000b163430000000002d80000000001b80000000001580000000001500000000001280000000000f80000000000e00000000001080000000000f00000000001100000000001000000000000e80000000000c0
private theorem chunk_ok_97 :
    (checkStream 137 stream_97 0xeffffff 0xe7f7fff).1 = true := by
  decide +kernel

private def stream_98 : Nat := 0x7222a00000007322a00000007422a00000015c2830000002c458b0000000d630300000004579300000015e2830000002c654b00000030654b0000001662c30000001a54c30000001664c300000030675300000030e75300000011d58b000000ac650c055554f302ee000009c8d7040000000003b005535b3b02ee0553533b02ee0000000003b000000000033800000c8c558c0000000002c00554f4e302fe0554e33b02fe000000000338000009ad630405535b4b02fe0553534b02fe0000000003b00000000003380000000002c0000000000248000000000428055cf48aeade055cf482eade000000000428055b5b3aeade055b533aeade0000000003b000000000033800000c8c558c0000000002c0055cf4e2fade055ce33afade000000000338000009ad6304055b5b4afade055b534afade0000000003b00000000003380000000002c00000000002480000000001c800000bd542c4000003d0d4c40554f4e48c7e0554f4e4847e0000000004280554e47b5b3e0554e47b533e0000000003b0000000000338000009ad630405548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000003380000000002c00000000002480000000001c8000000000150000000000458000000b5c58b0000000004500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e800000094650b0000000002d00000000002b80000000002400000000002300000000002180000000001e8000000b933030000000001e00000000001d0000000b53303000000000168000000b5a30300000000016000000000013800000015c2830000002c458b0000000d630300000004579300000015e2830000002c654b00000030654b0000001662c30000002c69530000001664c300000019d50300000019d50b00000038c753000000ac650c055554f302ee000009c8d7040000000003b005535b3b02ee0553533b02ee0000000003b000000000033800000c8c558c0000000002c00554f4e302fe0554e33b02fe000000000338000009ad630405535b4b02fe0553534b02fe0000000003b00000000003380000000002c0000000000248000000000428055cf48aeade055cf482eade000000000428055b5b3aeade055b533aeade0000000003b000000000033800000c8c558c0000000002c0055cf4e2fade055ce33afade000000000338000009ad6304055b5b4afade055b534afade0000000003b00000000003380000000002c00000000002480000000001c800000bd542c4000003d0d4c40554f4e48c7e0554f4e4847e0000000004280554e47b5b3e0554e47b533e0000000003b0000000000338000009ad630405548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000003380000000002c00000000002480000000001c8000000000150000000000458000000b5c58b0000000004500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e800000094650b0000000002d00000000002b80000000002400000000002300000000002180000000001e8000000b933030000000001e00000000001d0000000b53303000000000168000000b5a3030000000001600000000001380000000001000000002b581a0000002c458b0000000d63030000002c654b00000030654b00000038b16300000015e3030000002c695300000039316300000019d50300000015e50300000019d50b00000015e50b0553533b02ee0553534b02ee0000000002c0055c8352eade0000000001c8000003d0d4c40000000001500553533b02fe0553534b02fe0000000002c0055c8352fade0000000001c800000bd542c40554847b533e0554847b534e0000000002c00000000001c80000000001500000000002480000000004280000000004200000000003b00000000003a8000000000398000000000390000000000338000000000320000000cc6b0b000000000310000000b543830000000002e800000094650b0000000002d00000000002b80000000002400000000001e8000000b933030000000001e00000000001d0000000b533030000000001680000000001000000000000f800000007342200000015c2830000002c650b00000078b1130000000d630300000015e2830000001662c300000019d50300000019d50b00000038c753055cf48aeade055c8b3aeade00000000033800000c8c558c0000000002c000000bd0d4c4055ce48afade055c8b4afade0000000002c000000000039000000000024805748c7afaee000003d0d4c40000000003900554f4e48c7e0554e48c7b3e000000000338000009ad630405548c7b5b4e0000000003380000000002c000000000024800000000015000000000045800000098d713000000000450000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e80000000002300000000001e80000000001d00000000001c8000000b53303000000000168000000b5a3030000000001600000000001380000002c650b00000078b1130000000d630300000038b16300000015e30300000019d50300000019d50b0582ead9797605047ae9797600000000015000000bd0d4c40582fad9797600000000039005047b39797605047b4979760000000002c00000000001500000000002480000000004200000000003a8000000000338000000000320000000cc6b0b000000000310000000b543830000000002e80000000001e80000000001d00000000001c8000000b533030000000001680000000000f80000000001000000000000e80000002b581200000006b4220000002b581a00018179716e0000000001000000000000f80000000000e80000000000e00000000001100000000001080000000000f0
private theorem chunk_ok_98 :
    (checkStream 373 stream_98 0xfffffff 0xeff7fff).1 = true := by
  decide +kernel

private def stream_99 : Nat := 0x6b4220000002c550b00000074b1130000000d530300000019c28300000019d2830000001ac2c30000001a52c300000015e50300000015e50b00000034c7930554c492e2de05549332e2de00000000033000000c8c654c0000000002b800000bb0e4c40554b49302de0554935302de0000000002b80000000003980000000002400574948302e6000003b0e4c40000000003980554c4b494860554b4948336000000000330000009cd53040554948363560000000003300000000002b80000000002400000000001c800000000044000000094e713000000000438000000000428000000b9d50b0000000004200000000003b0000000b9d5030000000003a8000000b9c343000000000348000000000318000000000310000000b943430000000002d0000000000228000000b933030000000001e0000000b9a3030000000001d80000000001b000000000017000000000015800000000015000000000eb190000000001080000002c550b00000074b1130000000d53030000002c6b0b00000034b1a300000019d30300000015e50300000015e50b0502e2d9816e050482e1816e0000000001c800000bb0e4c4050302d9816e00000000039805048331816e05048351816e0000000002b80000000001c80000000002400000000004280000000003b0000000000330000000000318000000000310000000b943430000000002d0000000b933030000000001e00000000001700000000001580000000001500000000001000000000f54220000000001100000002b58120000000000f000000007342200018179716e0000000001000000000000e80000000000f8
private theorem chunk_ok_99 :
    (checkStream 101 stream_99 0x1fffffff 0xfff7fff).1 = true := by
  decide +kernel

private def stream_100 : Nat := 0xb581200000007342200000007342a00000015c2830000002c650b00000078c15300000078c15b00000019d50300000019d50b055c8b5b4ade000003d542c400000000031005548c7b5b4e000000000150000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000338000000b543830000000002e80000000002c00000000001c8000000b53303000000000168000000b5a3030000000001600000000001380000002c650b00000078c15300000019d50300000019d50b05834ad97976000003d542c400000000031005047b4979760000000001500000000004200000000003a8000000b543830000000002e80000000002c00000000001c8000000b533030000000001680000000000f80000000001080000000001000000000000f0
private theorem chunk_ok_100 :
    (checkStream 53 stream_100 0x3fffffff 0x1fff7fff).1 = true := by
  decide +kernel

private def stream_101 : Nat := 0x7342a00000007442a00000015c2830000000457930000002c654b00000078b15300000030654b00000078c15300000078c15b0000001a54c30000001664c300000030675300000030e75305535b4b02fe0553534b02fe0000000003b0055b5b4afade055b534afade0000000003b0000003d542c40000000003100000000001c800000bd542c405547b4b02de00000000031005548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000001c80000000001500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000338000000b543830000000002e800000094650b0000000002d00000000002c00000000002b8000000000248000000000240000000000218000000b933030000000001e0000000b53303000000000168000000b5a30300000000016000000000013800000015c2830000000457930000002c654b00000078b15300000030654b00000078c15300000078c15b0000002c69530000001664c300000019d50300000019d50b05535b4b02fe0553534b02fe0000000003b0055b5b4afade055b534afade0000000003b0000003d542c40000000003100000000001c800000bd542c405547b4b02de00000000031005548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000001c80000000001500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000338000000b543830000000002e800000094650b0000000002d00000000002c00000000002b8000000000248000000000240000000000218000000b933030000000001e0000000b53303000000000168000000b5a3030000000001600000000001380000000001000000002b581a0000002c654b00000078b15300000030654b00000078c1530000002c695300000039316300000019d50300000015e50300000019d50b00000015e50b0553534b02fe055483534afe0000000001c805547b534b060554847b534e0000000001c80000000001500000000004280000000004200000000003b00000000003a8000000000398000000000390000000b543830000000002e800000094650b0000000002d00000000002c00000000002b8000000000248000000000240000000b933030000000001e0000000b533030000000001680000000001000000000000f8000000000110000000000108
private theorem chunk_ok_101 :
    (checkStream 153 stream_101 0x7fffffff 0x3fff7fff).1 = true := by
  decide +kernel

private def stream_102 : Nat := 0x2c454b0000000d530300000019c28300000004675300000019d2830000002c558b00000030558b0000001ac2c30000001a52c30000001a54c30000001664c300000030579300000030d79300000011e54b000000cc550c05553cc2fae6000009a8e7040000000003a805536332fae605534b32fae60000000003a800000000033000000c8c654c0000000002b80554c4b302fe0554b33302fe000000000330000009cd53040553635302fe0553534b02fe0000000003a80000000003300000000002b8000000000240000000000420000003d542c40000000001c80554c492e2de0554c47ae2de00000000042005536332e2de05534b32e2de0000000003a800000000033000000c8c654c0000000002b80554c4b302de0554b33302de000000000330000009cd53040553635302de0553534b02de0000000003a80000000003300000000002b8000000000240000003b0e4c40554c4b494860554c4b4847e0000000004200554b48363360554b4834b360000000003a8000000000330000009cd53040554948363560554847b63560000000004200000068467540554847b534e0000000004200000000003a80000000003300000000002b80000000002400000000001c8000000000150000000000440000000b9c54b0000000004380000000004280000000003b0000000000398000000000390000000b9c34300000000034800000000031800000000031000000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000000228000000000210000000b933030000000001e0000000b9a3030000000001d80000000001b0000000000170000000b533030000000001680000000001580000002c454b0000000d53030000002c558b00000030558b0000001a52c300000030674b0000001a54c30000001664c300000030675300000079415b00000030e75300000079435b00000011e54b05534b32fae600000c8c654c0000000002b805534b3302fe0553534b02fe0000000002b8000000000240055c834afade000003d542c40000000003100000000001c800000bd542c405547b4ae2de05547b4b02de0000000002400000000003100554847b4b360554847b534e0000000002b80000000001c80000000001500000000004400000000004280000000004200000000003b00000000003a800000000039800000000039000000000033000000000031800000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b533030000000001680000000001580000000001080000002f56220000002c454b0000000d53030000002c558b00000030558b0000002c694b00000019d3030000002c69530000001664c300000019d50300000079415b00000019d50b00000079435b00000011e54b05534b32fae600000c8c654c0000000002b805534b3302fe0553534b02fe0000000002b8000000000240055c834afade000003d542c40000000003100000000001c800000bd542c405547b4ae2de05547b4b02de0000000002400000000003100554847b4b360554847b534e0000000002b80000000001c80000000001500000000004400000000004280000000004200000000003b00000000003a800000000039800000000039000000000033000000000031800000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b533030000000001680000000001580000000001100000000001000000002c454b0000000d530300000019c28300000004675300000019d2830000002c558b00000030558b0000001ac2c30000001a52c30000001a54c30000002c599300000015e50300000015e50b00000034c793000000cc550c05553cc2fae6000009a8e7040000000003a805536332fae605534b32fae60000000003a800000000033000000c8c654c0000000002b80554c4b302fe0554b33302fe000000000330000009cd53040553635302fe0553534b02fe0000000003a80000000003300000000002b8000000000240000000000420000003d542c40000000001c80554c492e2de0554c47ae2de00000000042005536332e2de05534b32e2de0000000003a800000000033000000c8c654c0000000002b80554c4b302de0554b33302de000000000330000009cd53040553635302de0553534b02de0000000003a80000000003300000000002b8000000000240000003b0e4c40554c4b494860554c4b4847e0000000004200554b48363360554b4834b360000000003a8000000000330000009cd53040554948363560554847b63560000000004200000068467540554847b534e0000000004200000000003a80000000003300000000002b80000000002400000000001c8000000000150000000000440000000b9c54b0000000004380000000004280000000003b0000000000398000000000390000000b9c34300000000034800000000031800000000031000000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000000228000000000210000000b933030000000001e0000000b9a3030000000001d80000000001b0000000000170000000b533030000000001680000000001580000000f56220000000001100000002b581a0000000001080000002c454b0000000d53030000002c558b00000030558b0000002c6b0b00000034b1a300000019d3030000003531a30000002c599300000019d50300000015e50300000019d50b00000015e50b05534b32fae60553534afae60000000002b805547b4ae2de000000000150000003b0e4c40000000001c805534b3302fe0553534b02fe0000000002b8000003d542c40000000001c805547b4b02de0554847b4b360554847b534e0000000002b80000000001c80000000001500000000002400000000004280000000004200000000003b00000000003a800000000039800000000039000000000033000000000031800000000031000000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b533030000000001680000000001580000002c454b0000000d53030000002c558b00000030558b0000002c694b00000019d3030000002c695300000019d50300000015e50300000019d50b00000015e50b05534b32fae60553534afae60000000002b800000bd542c405547b4ae2de00000000031000000000015000000bb0e4c405534b3302fe0553534b02fe0000000002b800000bd542c405547b4b02de000000000310000000000150000000000398000000000240055c834afade000003d542c40000000003100554847b4b360554847b534e0000000002b80000000001500000000001c80000000004280000000004200000000003b00000000003a800000000039000000000033000000000031800000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b533030000000001680000000001580000000001100000000001000000000000f8
private theorem chunk_ok_102 :
    (checkStream 439 stream_102 0x7fffffff 0x7fff7fff).1 = true := by
  decide +kernel

private def stream_103 : Nat := 0x7054cb0000007064cb00000011e543000000784753007d4d33534e000009c8d704007d4d335b4e0000000001600000000003b0000000b5631b000000000458000000d1e54b0000000004400000000003e00000000003c8000000d067530000000003a8000000b5e303000000000338000000b563030000000002c0000000b953030000000002b80000000001e0000000e447930000000001a0000000000168000000e447530000000001280000000b581a00000000010000000026b4220000000000f80000000b58120000000000e80000007064cb00000011e54301ad4b51695e000009c8d70401ad4b59695e0000000001600000000003b0000000d1e54b0000000004400000000003c8000000b5e303000000000338000000b953030000000002b80000000001e0000000e447930000000001a000000015e50300000059511b002d5549796e000000f4c793000000000440000000d5e50b0000000004280000000003c80000000003b0000000e45793000000000218000000e447930000000001a00000000000f800000027342200000000010002a9716959560000000b581a00000000010000000074650b00000015c38300000015c583002d1c816956000006ac650c0000000001c8002d1c896956000000000428000000d5c58b0000000004500000000003d80000000003600000000002d0000000b5c283000000000138000000e4571300000000012000000074650b00000074670b00000015c38300000074671300000015c58300000050e7530005251c9486000006ac650c0000000001c80005251c948e000000000428000000d5c58b000000000450000000f4e7130000000004380000000004200000000003d80000000003c00000000003600000000003480000000002d0000000b9c2830000000001b0000000e46713000000000198000000b5c283000000000138000000e457130000000001200000000001000000000000f80000000000e80000000000e000000027322a00000000010800000027222a0000000000f00000007054cb0000007064cb00000011e543000000784753007d4d33534e000009c8d704007d4d335b4e0000000001600000000003b0000000f8c753000000000458000000d1e54b0000000004400000000003e00000000003c8000000d067530000000003a8000000b5e303000000000338000000b563030000000002c0000000b953030000000002b80000000001e0000000e447930000000001a0000000000168000000e4475300000000012800000027342a0000000001080000007054cb0000007064cb00000059511b00000011d583007d4d33534e000000d1d58b000000000458000000b9531b0000000004400000000003e00000000003c8000000f9415b0000000003b0000000d067530000000003a8000000b563030000000002c0000000b953030000000002b80000000001e0000000e447930000000001a0000000000168000000e447530000000001280000007054cb0000007064cb00000059511b00000011d583007d4d33534e000009a8e704007d4d3363560000000001d80000000003a8000000d1d58b000000000458000000b9531b0000000004400000000003e00000000003c8000000d057930000000003b0000000b9d303000000000330000000b563030000000002c0000000b953030000000002b80000000001e0000000e447930000000001a0000000000168000000e447530000000001280000000001080000000000f00000002734220000000001000000000b58120000002f54220000007054cb00000011d58301ad33497156000009a8e70401ad336171560000000001d80000000003a8000000d1d58b0000000004580000000003e0000000b9d303000000000330000000b563030000000002c0000000000168000000e44753000000000128000000006b1900000019d503000000746713002d3d218176000000f4e713000000000438000000d9d50b0000000004200000000003c00000000003a8000000e46753000000000210000000e467130000000001980000000001080000000001000000000001100000000000f00000000000e800000026b4220000000000f80000007064cb00000011e54301ad4b51695e000009c8d70401ad4b59695e0000000001600000000003b0000000d1e54b0000000004400000000003c8000000b5e303000000000338000000b953030000000002b80000000001e0000000e447930000000001a000000015e50300000059511b002d5549796e000000b9531b000000000440000000d5e50b0000000004280000000003c80000000003b0000000e45793000000000218000000e447930000000001a00000000000f800000027342a0000000001080000002734220000000001000000002b58120000000000f002a9716959560000000b581a00000000010000000074650b00000015c38300000015c583002d1c816956000006ac650c0000000001c8002d1c896956000000000428000000d5c58b0000000004500000000003d80000000003600000000002d0000000b5c283000000000138000000e4571300000000012000000074650b00000074670b00000015c38300000074671300000015c58300000050e7530005251c9486000006ac650c0000000001c80005251c948e000000000428000000d5c58b000000000450000000f4e7130000000004380000000004200000000003d80000000003c00000000003600000000003480000000002d0000000b9c2830000000001b0000000e46713000000000198000000b5c283000000000138000000e457130000000001200000000001000000000000f800000027342a00000000010802a9716959560000000b581a00000078550b00000019c34300000019c543002d2479715e000006cc550c000000000150002d2491715e000000000420000000d9c54b0000000004380000000003c00000000003480000000002e8000000b9c2830000000001b0000000e4671300000000019800000000010800000000010000000015c38300000015c58300000019435b002d1c896956000000d5c58b0000000004500000000004280000000003d8000000000360000000b5c283000000000138000000e457130000000001200000002b581a00000000010800000074670b00000015c38300000074671300000015c58300000050e75300000019435b0005251c948e000000d5c58b000000000450000000f4e7130000000004380000000004280000000004200000000003d80000000003c0000000000360000000000348000000b9c2830000000001b0000000e46713000000000198000000b5c283000000000138000000e4571300000000012000000078550b00000019c34300000078570b00000019c54300000078571300000050d7930005251c8c7e000006cc550c0000000001500005251c948e000000000420000000f8d713000000000450000000d9c54b0000000004380000000004280000000003d80000000003c00000000003600000000003480000000002e8000000b9c2830000000001b0000000e46713000000000198000000b5c283000000000138000000e457130000000001200000000001080000000001000000000000f80000000000f00000000000e80000000000e00000000000c0
private theorem chunk_ok_103 :
    (checkStream 441 stream_103 0xeffffff 0xffff).1 = true := by
  decide +kernel

private def stream_104 : Nat := 0x7054cb0000007064cb00000011e34300000011e54300000078475300000058d713007d4d33534e007d4ceb534e000000000458000009c8d704007d554b5b4e0000000001600000000003b0000001ad630400754cf34b3e0000000001e8000000000338007d4d33533e007d4ceb533e000000000458000009c8d704007d554b5b3e0000000001600000000003b0000009ad63040000000001e8005d4cf35b56000001c8d7040000000001600005554d34f60005554cf4ee0000000004580000000003b00000000003380000000002c0000000000450000000d1e54b000000000440000000f0d7930000000004280000000003e00000000003c8000000d067530000000003a8000000000350000000b953030000000002b8000000b5e283000000000230000000e457930000000002180000000001e0000000b1e2830000000001b8000000e447930000000001a0000000000168000000e4475300000000012800000026b4220000000000f80000007064cb00000015630300000011e34300000011e54300000058d71300000015631b007d4ceb533e001d554ceb3e0000000003b0000009ad63040000000001e8001d4cf4eb560005554cf4ee0000000003b0000000000338000000000458000000000450000000d1e54b000000000440000000f0d7930000000004280000000003c80000000003500000000002c0000000b953030000000002b8000000b5e283000000000230000000e457930000000002180000000001e0000000b1e2830000000001b8000000e447930000000001a000000015e30300000058d11b00000015e50300000059511b00000078571300000058c7530005554d1cee0005554cf4ee000000000450000000000458000000f4c793000000000440000000d5e50b0000000004280000000003d80000000003c80000000003b0000000000350000000000338000000b5e283000000000230000000e45793000000000218000000b1e2830000000001b8000000e447930000000001a0000000e457130000000001200000000000f80000000000e000000027322a00000000010800000027222a0000000000f00000002732220000000001000000002722220000000000e80000002b580a0000000000c0
private theorem chunk_ok_104 :
    (checkStream 137 stream_104 0xeffffff 0x80ffff).1 = true := by
  decide +kernel

private def stream_105 : Nat := 0x7054cb0000007064cb00000011e34300000011e54300000078475300000058d713007d4d33534e007d4ceb534e000000000458000009c8d704007d554b5b4e0000000001600000000003b0000001ad630400754cf34b3e0000000001e8000000000338007d4d33533e007d4ceb533e000000000458000009c8d704007d554b5b3e0000000001600000000003b0000009ad63040000000001e8005d4cf35b56000001c8d7040000000001600005554d34f60005554cf4ee0000000004580000000003b00000000003380000000002c0000000000450000000d1e54b000000000440000000f0d7930000000004280000000003e00000000003c8000000d067530000000003a8000000000350000000d0654b0000000002b8000000b5e283000000000230000000e457930000000002180000000001e0000000b1e2830000000001b8000000e447930000000001a0000000000168000000e4475300000000012800000027322a00000000010800000027222a0000000000f00000007054cb0000007064cb00000011e543000000784753007d4d33534e001d554d334e0000000003b0000000f8c753000000000458000000d1e54b000000000440000000f0d7930000000004280000000003e00000000003c8000000d067530000000003a8000000f8c1530000000002c0000000d0654b0000000002b8000000e457930000000002180000000001e0000000e447930000000001a0000000000168000000e4475300000000012800000027342a0000000001080000007054cb0000007064cb00000011d38300000059511b00000011d583007d4d33534e007d34bb534e000000000440007d4d334b36007d34bb4b36000000000440000009cd53040000000001700000000002b8000000d1d58b0000000004580000000003e00000000003c8000000f9415b0000000003b0000000d067530000000003a8000000000368000000d0674b000000000330000000d0558b0000000002c00000000001e0000000e447930000000001a0000000000168000000b1d283000000000140000000e447530000000001280000007054cb0000007064cb00000011d38300000059511b00000011d58300000054e713007d4d33534e007d34bb534e000000000440000009a8e704007d3d3363560000000001d80000000003a8000001cd5304007534c35336000000000170000000000330007d4d334b36007d34bb4b36000000000440000009a8e704007d3d3363360000000001d80000000003a8000009cd5304000000000170005d34c3634e000001a8e7040000000001d800054d3d34c600053d34c4be0000000004400000000003a80000000003300000000002b8000000d1d58b000000000458000000000438000000f0e7530000000004200000000003e00000000003c8000000d057930000000003b0000000000368000000d0558b0000000002c0000000b9d283000000000228000000e467530000000002100000000001e0000000e447930000000001a0000000000168000000b1d283000000000140000000e447530000000001280000000001080000000000f00000000000c00000002732220000000001000000002722220000000000e80000000b580a0000002f52220000007054cb0000007064cb00000011e543000000784753007d4d33534e001d554d334e0000000003b0000000f8c753000000000458000000d1e54b000000000440000000b9435b0000000004280000000003e00000000003c8000000d067530000000003a8000000b563030000000002c0000000d0654b0000000002b8000000e457930000000002180000000001e0000000e447930000000001a0000000000168000000e4475300000000012800000027342a0000000001080000007054cb0000007064cb00000011d383000000706ad300000059511b00000011d583007d4d33534e007d34bb534e000000000440007d4d334b36007d34bb4b360000000004400000000002b8000003d4b504000000000170000000d1d58b0000000004580000000003e00000000003c8000000f9415b0000000003b0000000d067530000000003a80000000003a0000000000368000000d0674b000000000330000000b563030000000002c0000000ad63030000000001e80000000001e0000000e447930000000001a0000000000168000000b1d283000000000140000000e447530000000001280000007054cb0000007064cb00000011d38300000059511b00000011d58300000054e713007d4d33534e007d34bb534e000000000440000009a8e704007d3d3363560000000001d80000000003a8000001cd5304007534c35336000000000170000000000330007d4d334b36007d34bb4b36000000000440000009a8e704007d3d3363360000000001d80000000003a8000009cd5304000000000170005d34c3634e000001a8e7040000000001d800054d3d34c600053d34c4be0000000004400000000003a80000000003300000000002b8000000d1d58b000000000458000000000438000000f0e7530000000004200000000003e00000000003c8000000d057930000000003b0000000000368000000b563030000000002c0000000b9d283000000000228000000e467530000000002100000000001e0000000e447930000000001a0000000000168000000b1d283000000000140000000e447530000000001280000000001080000000000f0000000273422000000000100000000006b110000007054cb00000019530300000011d38300000011d58300000019531b007d34bb4b36000009cd5304000000000170000000d1d58b0000000004580000000004400000000003e0000000d067530000000003a8000000000368000000d0674b000000000330000000b563030000000002c00000000002b8000000000168000000b1d283000000000140000000e447530000000001280000007054cb00000019530300000011d38300000011d58300000054e71300000019531b007d34bb4b36001d3d34bb360000000003a8001d34c4bb4e00053d34c4be0000000003a8000000000330000004d0354c000000000170000000d1d58b000000000458000000000440000000000438000000f4e8d3000000000430000000f0e7530000000004200000000003e0000000000368000000b563030000000002c00000000002b800000098354b000000000278000000b9d283000000000228000000e46753000000000210000000000168000000b1d283000000000140000000e44753000000000128000000000108000000006b1900000019d30300000078474b00000019d50300000074671300000078475300000054c79300053d3524be00053d34c4be000000000438000000f8c753000000000458000000000440000000d9d50b0000000004200000000003e00000000003c00000000003a8000000000368000000000330000000b9d283000000000228000000e46753000000000210000000e46713000000000198000000b1d283000000000140000000e447530000000001280000000001080000000001000000000000f00000000000e80000000001100000000000c00000000000b800000026b2220000000000f800000026a2220000000000e0
private theorem chunk_ok_105 :
    (checkStream 437 stream_105 0xe7fffff 0x40ffff).1 = true := by
  decide +kernel

private def stream_106 : Nat := 0x2f3212
private theorem chunk_ok_106 :
    (checkStream 1 stream_106 0xe3fffff 0x800ffff).1 = true := by
  decide +kernel

private def stream_107 : Nat := 0xb340a
private theorem chunk_ok_107 :
    (checkStream 1 stream_107 0x63fffff 0x20ffff).1 = true := by
  decide +kernel

private def stream_108 : Nat := 0x1191100fe00000011e543000009ace50401854b5119160000000001e00005554919160000000003b0000000f4c79300000000044000000095e50b0000000004280000000003c8000000f4c1930000000002b8000000b5e443000000000218000000b1e4430000000001a00000000000d800000026b2220000000000f80001191100fe00000011e543000009ace50401854b5119160000000001e00005554919160000000003b0000000f4c79300000000044000000095e50b0000000004280000000003c8000000b953030000000002b8000000b5e443000000000218000000b1e4430000000001a000000015e50300000059511b00055549191600000091e54b000000000440000000f0d7930000000004280000000003c80000000003b0000000b5e443000000000218000000b1e4430000000001a00000000000f80000000000d80000000000b000000007221a0000006cc19300000078c15300000011e34300000011e54300000011635b00000078c753007d4ceb533e001d554ceb3e0000000003b0001d4cf4eb560005554cf4ee0000000003b0000000000338000000000458000000000450000000f4c79300000000044000000095e50b0000000004280000000003c80000000003500000000002c0000000f4c1930000000002b8000000b8a15b000000000230000000b5e443000000000218000000d8c0d30000000001e80000000001e0000000b8a11b0000000001b8000000b1e4430000000001a000000026b2220000000000f800000026a2220000000000e00000006cc19300000078c15300000011e34300000011e54300000011635b00000078c753007d4ceb533e001d554ceb3e0000000003b0001d4cf4eb560005554cf4ee0000000003b0000000000338000000000458000000000450000000f4c79300000000044000000095e50b0000000004280000000003c80000000003500000000002c0000000b953030000000002b8000000b8a15b000000000230000000b5e443000000000218000000d8c0d30000000001e80000000001e0000000b8a11b0000000001b8000000b1e4430000000001a000000026b4220000000000f80000006cc19300000015630300000011e34300000011e54300000078c753007d4ceb533e001d554ceb3e0000000003b000000c88578c001d4cf4eb560005554cf4ee0000000003b0000000000450000000000338000000000458000000f4c79300000000044000000095e50b0000000004280000000003c80000000003500000000002c0000000b953030000000002b8000000b8a15b000000000230000000b5e443000000000218000000d8c0d30000000001e80000000001e0000000b8a11b0000000001b8000000b1e4430000000001a000000015e30300000058d11b00000015e50300000059511b00000078d71300000015631b0005554cf4ee00000000045800000000045000000091e54b000000000440000000f0d7930000000004280000000003c80000000003b0000000000350000000000338000000b8a15b000000000230000000b5e443000000000218000000b8a11b0000000001b8000000b1e4430000000001a00000000000f80000000000e00000000000b00000000000d80000000000a800000027322a0000000001080000002732220000000001000000000f52120000000000f00000000f42120000000000e80000002b540a0000000000c00000002b440a0000000000b8
private theorem chunk_ok_108 :
    (checkStream 209 stream_108 0x61fffff 0x4ffff).1 = true := by
  decide +kernel

private def stream_109 : Nat := 0x2eb212
private theorem chunk_ok_109 :
    (checkStream 1 stream_109 0x61bffff 0x400ffff).1 = true := by
  decide +kernel

private def stream_110 : Nat := 0xab40a
private theorem chunk_ok_110 :
    (checkStream 1 stream_110 0x21bffff 0x10ffff).1 = true := by
  decide +kernel

private def stream_111 : Nat := 0x2ac40a
private theorem chunk_ok_111 :
    (checkStream 1 stream_111 0x24bffff 0x2ffff).1 = true := by
  decide +kernel

private def stream_112 : Nat := 0xec212
private theorem chunk_ok_112 :
    (checkStream 1 stream_112 0x124bffff 0x42ffff).1 = true := by
  decide +kernel

private def stream_113 : Nat := 0x26b222
private theorem chunk_ok_113 :
    (checkStream 1 stream_113 0x924bffff 0x1042ffff).1 = true := by
  decide +kernel

private def stream_114 : Nat := 0xb340a0000000b540a0000002f32120000002f521200000007422a0000002f521a0089211108fe00000011d583000009ccd504018d33492116000000000168000d3d3121160000000003a8000000f8c75300000000045800000099d50b0000000004200000000003e0000000f8c1530000000002c0000000b9d443000000000210000000b1d4430000000001280000000000d00000002732220000000001000089211108fe00000011d583000009ccd504018d33492116000000000168000d3d3121160000000003a8000000f8c75300000000045800000099d50b0000000004200000000003e0000000b563030000000002c0000000b9d443000000000210000000b1d44300000000012800000019d503000000784753000d3d31211600000091d58b000000000458000000f0e7530000000004200000000003e00000000003a8000000b9d443000000000210000000b1d4430000000001280000000001000000000000d00000000000b800000000010800000006a21a0000006cc15300000074c19300000011d38300000011d58300000074c793007d34bb4b36000000f8c7530000000004580000000004400000000003e0000000d067530000000003a8000000000368000000d0674b000000000330000000f8c1530000000002c00000000002b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000006cc15300000074c19300000011d38300000011d58300000011539b00000074c793007d34bb4b36001d3d34bb360000000003a8001d34c4bb4e00053d34c4be0000000003a8000000000330000000f8c75300000000045800000000044000000000043800000099d50b0000000004200000000003e0000000000368000000f8c1530000000002c00000000002b8000000b4a19b000000000228000000b9d443000000000210000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000000001080000002732220000000001000000002722220000000000e80000006cc15300000074c19300000011d38300000011d58300000074c793007d34bb4b36000000f8c7530000000004580000000004400000000003e0000000d067530000000003a8000000000368000000d0674b000000000330000000b563030000000002c00000000002b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000006cc15300000074c19300000011d38300000011d58300000011539b00000074c793007d34bb4b36001d3d34bb360000000003a8001d34c4bb4e00053d34c4be0000000003a8000000000330000000f8c75300000000045800000000044000000000043800000099d50b0000000004200000000003e0000000000368000000b563030000000002c00000000002b8000000b4a19b000000000228000000b9d443000000000210000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000000001080000002734220000000001000000006cc15300000019530300000011d38300000011d58300000074c793007d34bb4b36000000f8c7530000000004580000000004400000000003e0000000d067530000000003a8000000000368000000d0674b000000000330000000b563030000000002c00000000002b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d44300000000012800000074b1130000006cc15300000019530300000078454b00000011d38300000011d58300000074c793000006cc454c007d34bb4b36001d3d34bb360000000003a8001d34c4bb4e00053d34c4be0000000003a8000000000330000000000438000000f8c75300000000045800000000044000000099d50b0000000004200000000003e00000000003680000000002f0000000b563030000000002c00000000002b8000000b4a19b000000000228000000b9d443000000000210000000d4c0d3000000000170000000000168000000000158000000b4a11b000000000140000000b1d443000000000128000000000108000000006b1900000019d30300000078474b00000019d50300000078475300000074e71300000019531b00053d34c4be00000091d58b000000000458000000000440000000000438000000f0e7530000000004200000000003e00000000003a8000000000368000000000330000000b4a19b000000000228000000b9d443000000000210000000b4a11b000000000140000000b1d4430000000001280000000001080000000001000000000000e80000000000b80000000000d00000000000a00000000001100000000000f00000000000d80000000000c00000000000a8
private theorem chunk_ok_114 :
    (checkStream 293 stream_114 0x924fffff 0x9042ffff).1 = true := by
  decide +kernel

private def stream_115 : Nat := 0x2b440a
private theorem chunk_ok_115 :
    (checkStream 1 stream_115 0x92cfffff 0x9046ffff).1 = true := by
  decide +kernel

private def stream_116 : Nat := 0xf4212
private theorem chunk_ok_116 :
    (checkStream 1 stream_116 0xb2cfffff 0x90c6ffff).1 = true := by
  decide +kernel

private def stream_117 : Nat := 0x273222
private theorem chunk_ok_117 :
    (checkStream 1 stream_117 0x1b2cfffff 0xb0c6ffff).1 = true := by
  decide +kernel

private def stream_118 : Nat := 0x6a21a0001191100fe00000078c15b00000078474b00000011e543000009ace50405835b5119160000000001e0000555491916000554b919160000000004400000000003b005835b3119160185533119160000000003b00000000002b800000095e50b0000000004280000000003c8000000000368000000000338000000f4c19b000000000330000000b5e443000000000218000000b1e4430000000001a0000000d4c0d3000000000170000000e8c15b000000000160000000b4a11b00000000014000000030654b00000078c15b05835b311916000000f9415b0000000003b0000000000338000000f4c19b0000000003300000000002b8000000d4c0d3000000000170000000e8c15b0000000001600000000000f00000000000d80000000f521a0000000001080000002b560a0000000000c000000007221a0000006cc19300000030558b00000011e34300000078474b00000011e54300000011635b00000031d58b007d4ceb533e007cecbb533e000000000440000009c8d7040000000003b0005cf4eb5b560005554cf4ee000554f4ecbe0000000004400000000003b0000000000338007d4ceb3b36007cecbb3b36000000000440005cf4eb5b36000000000338000001ace5040000000003b00000000002b800000000045800000000045000000095e50b0000000004280000000003c8000000000368000000000350000000d0674b0000000003300000000002c0000000b8a15b000000000230000000b5e443000000000218000000d8c0d30000000001e80000000001e0000000b8a11b0000000001b8000000b1e4430000000001a0000000d4c0d3000000000170000000e8c15b000000000160000000b4a11b00000000014000000030654b00000078c15300000011e34300000078474b00000031e54b00000078c753007cecbb3b36005cecbb5b36000000000338000000000458000000000440000000f9415b0000000003b0000000000368000000000350000000d0674b0000000003300000000002c00000000002b8000000d8c0d30000000001e8000000b8a11b0000000001b8000000d4c0d3000000000170000000e8c15b000000000160000000b4a11b0000000001400000000000f000000027322a00000000010800000007222a0000006cc15300000030654b00000058d11b00000011d38300000011d58300000031e54b007d34bb4b36007cecbb4b36000000000458007d34bb3b36007cecbb3b360000000004580000000002c00000000004400000000003e0000000d067530000000003a8000000000368000000000350000000f8c15b000000000338000000d0674b0000000003300000000002b8000000d8c0d30000000001e8000000b8a11b0000000001b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000006cc15300000030654b00000058d11b00000011d38300000011d58300000011539b00000031e54b007d34bb4b36007cecbb4b36000000000458000009a8e7040000000003a8005cc4bb634e00053d34c4be00053cecc4be0000000004580000000003a8000000000330007d34bb3b36007cecbb3b36000000000458005cc4bb633e000000000330000001ccd5040000000003a80000000002c000000000044000000000043800000099d50b0000000004200000000003e0000000000368000000000350000000d0578b0000000003380000000002b8000000b4a19b000000000228000000b9d443000000000210000000d8c0d30000000001e8000000e8c19b0000000001d8000000b8a11b0000000001b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000000001080000000000f00000000000c00000000000d80000000000a80000000000d0
private theorem chunk_ok_118 :
    (checkStream 233 stream_118 0x1b2dfffff 0x1b0c6ffff).1 = true := by
  decide +kernel

private def stream_119 : Nat := 0x1152c300000030354b00000004675300000019d2830000002c558b00000030558b0000001a52c30000001a54c30000001664c300000030579300000010e75305553cc2fae6000009a8e7040000000003a805536332fae605534b32fae60000000003a80000000003300754b352fae600000c8c654c0000000004400000000002b80000048c654c0554c4b302fe0554b33302fe000000000330000000000440000009cd53040553635302fe0553534b02fe0000000003a80000000003300000000002b800000000024000000094e7130000000004380000000004200000000003b00000000003980000000003900000000003180000000002c00000000002480000000002280000000002100000009064cb0000000001e0000000e8c19b0000000001d8000000b942c30000000001c80000000001700000009054cb000000000168000000000158000000b542c30000000001500000001152c300000030354b0000002c558b00000030558b0000001a52c300000030674b0000001a54c30000001664c300000030675300000079415b05534b32fae60553534afae60000000002b805534b3302fe0553534b02fe0000000002b80000000002400000000003b00000000003a80000000003980000000003900000000003300000000003180000000002c00000000002480000009064cb0000000001e0000000b942c30000000001c80000000001700000009054cb000000000168000000000158000000b542c300000000015000000000010800000007342a0000002c654b00000078b15300000030654b00000078c15300000078c15b0000001a54c30000001664c300000030675305535b4b02fe0553534b02fe0000000003b00000000003a80000000003980000000003900000000003380000000002c00000000002b80000000002480000000002400000009064cb0000000001e0000000b942c30000000001c80000009054cb000000000168000000e8c15b000000000160000000b542c30000000001500000000001080000000000f00000000b56120000002f541a00000078b15300000078c1530000001a54c300000075419b050b4af920fe0000000003a80000000003900000000002c00000000002480000009054cb000000000168000000b542c30000000001500000000001080000000000f00000000000d80000001152c300000019d2830000001a52c30000001664c300000079415b0504c2e118fe050362e118fe0000000003300000048c654c0504b30118fe000000000440000000000240050352e118fe0503530118fe0000000002400000000002b800000094e7130000000004380000000003b0000000f5419b0000000003a80000000003980000000003180000000002280000009064cb0000000001e0000000e8c19b0000000001d8000000b942c30000000001c80000000001580000000f541a0000000001080000002b56120000000000f000000034a19b0000001952c300000030578b00000059531b0504c4b1211e0504b361211e0000000003300584c331211e000009cd530400000000017005036359211e01055361211e0000000003b00000000003300000000002b8000000000440000000f1539b000000000438000000f0d793000000000428000000d067530000000003a8000000000338000000000240000000000228000000e4579300000000021800000090668b0000000001d800000090568b00000000016000000027342a00000000010800000034a19b00000030578b0504c359211e05036359211e000000000330000000f1539b000000000438000000f9415b0000000003b0000000d067530000000003a800000000033800000000022800000090668b0000000001d800000090568b00000000016000000030674b00000078c15b05036359211e01053b59211e0000000003a8000000f0e753000000000420000000d057930000000003b0000000000338000000000330000000e4675300000000021000000090668b0000000001d800000090568b0000000001600000000001080000000000f00000000000d80000000000d000000007222a00000007322a0000001162c300000030358b00000004579300000015e2830000002c654b00000030654b0000001662c30000001a54c30000001664c300000030675300000010d793055554f302ee000009c8d7040000000003b005535b3b02ee0553533b02ee0000000003b00000000003380754e34b02ee00000c8c558c0000000004580000000002c00000048c558c0554f4e302fe0554e33b02fe000000000338000000000458000009ad630405535b4b02fe0553534b02fe0000000003b00000000003380000000002c000000000024800000098d7130000000004500000000004280000000003a80000000003980000000003900000000003200000000002b80000000002400000000002300000000002180000000001e80000009064cb0000000001e00000000001d0000000b942c30000000001c80000009054cb000000000168000000e8c15b000000000160000000b542c30000000001500000001162c300000015e2830000001662c30000001a54c300000075419b050cf2e920fe050b5ae920fe0000000003380000048c558c050ce2f920fe000000000458000000000248050b4ae920fe050b4af920fe0000000002480000000002c000000098d713000000000450000000f9415b0000000003b00000000003a80000000003900000000003200000000002300000000001d00000009054cb000000000168000000e8c15b000000000160000000b542c30000000001500000000000d80000002b561200000038a15b0000001562c300000030674b00000055631b0504f4e1211e0504e359211e0000000003380584f339211e000009ad63040000000001e805036359211e01053b59211e0000000003a80000000003380000000002c0000000000458000000f1635b000000000450000000f0e753000000000420000000d057930000000003b0000000000330000000000248000000000230000000e4675300000000021000000090668b0000000001d800000090568b0000000001600000000000d80000000000d00000000001080000000000f00000000000c00000000b560a00000007221a0000002f521a00000007222a0089211108fe00000074c19b00000058d11b00000011d583000009ccd504058b63492116000000000168000d3d312116000d3ce921160000000004580000000003a8058b63392116018d3b3921160000000003a80000000002c000000099d50b0000000004200000000003e0000000000350000000f8c15b000000000338000000000330000000b9d443000000000210000000d8c0d30000000001e8000000e8c19b0000000001d8000000b8a11b0000000001b8000000b1d4430000000001280000000000d00000000000f00000000001080000000000d80000000000c00000000000a8
private theorem chunk_ok_119 :
    (checkStream 419 stream_119 0x1b2dfffff 0x1b0d6ffff).1 = true := by
  decide +kernel

private def stream_120 : Nat := 0x2e3212
private theorem chunk_ok_120 :
    (checkStream 1 stream_120 0x209ffff 0x200ffff).1 = true := by
  decide +kernel

private def stream_121 : Nat := 0xa340a
private theorem chunk_ok_121 :
    (checkStream 1 stream_121 0x9ffff 0x8ffff).1 = true := by
  decide +kernel

private def stream_122 : Nat := 0xb340a0000000b440a0000002f32120000002f42120000002ec21a0000002f421a02a92119090600000074671300000015c583002d2519211e000000f8d71300000000045000000099c54b0000000004380000000003d80000000003c0000000b9c443000000000198000000b5c44300000000012000000019c543000000785713002d2519211e00000095c58b000000000450000000f4e7130000000004380000000003d80000000003c0000000b9c443000000000198000000b5c4430000000001200000000001080000000000c80000000001000000000000f800000006221a02a9716959560000000b581a00000000010000000015c38300000015c58300000070d793002d1c896956000000f8d7130000000004500000000004280000000003d8000000000360000000b0a15b000000000138000000b5c44300000000012000000074670b00000015c38300000074671300000015c58300000015439b00000070d7930005251c948e000000f8d71300000000045000000099c54b0000000004380000000004280000000004200000000003d80000000003c0000000000360000000000348000000b0a19b0000000001b0000000b9c443000000000198000000b0a15b000000000138000000b5c4430000000001200000000001000000000000f800000027342a00000000010802a9716959560000000b581a00000019c34300000019c54300000070e753002d2491715e000000f4e7130000000004380000000004200000000003c0000000000348000000b0a19b0000000001b0000000b9c44300000000019800000000010800000000010000000015c38300000015c58300000070d793002d1c896956000000f8d7130000000004500000000004280000000003d8000000000360000000b0a15b000000000138000000b5c4430000000001200000002b581a00000000010800000070b15300000078550b00000074670b00000015c38300000074671300000015c58300000070d793000006cc550c0005251c948e000000000420000000f8d71300000000045000000099c54b0000000004380000000004280000000003d80000000003c00000000003600000000003480000000002e8000000b0a19b0000000001b0000000b9c443000000000198000000000150000000b0a15b000000000138000000b5c44300000000012000000019c34300000078570b00000019c54300000078571300000070e75300000019435b0005251c948e00000095c58b000000000450000000f4e7130000000004380000000004280000000004200000000003d80000000003c0000000000360000000000348000000b0a19b0000000001b0000000b9c443000000000198000000b0a15b000000000138000000b5c4430000000001200000000001080000000001000000000000f80000000000f00000000000c80000000000980000000000e80000000000d80000000000b80000000000a8
private theorem chunk_ok_122 :
    (checkStream 179 stream_122 0x1457ffff 0x1ffff).1 = true := by
  decide +kernel

private def stream_123 : Nat := 0x2ec21a0000001542c300000004671300000019c2830000002c458b0000001ac2c30000001ac4c300000014e71305552492f2de0575249302f6000003b0e4c40000000003980000000001c800000000043800000090e7530000000004200000009467130000000003c000000000038800000094670b000000000348000000000310000000b952c30000000002400000000001d00000000001b0000000000198000000b152c30000000001580000000001500000001542c30000002c458b0000001ac2c30000001ac4c30502f2d96956070302f16956000003b0e4c40000000003980000000001c8000000000388000000000310000000b952c30000000002400000000001d0000000b152c30000000001580000000001500000000001000000000734220000002c650b00000078b1130000001ac4c3070302f1796e000000b93163000000000398000000000388000000b952c30000000002400000000001d00000000001c8000000b152c30000000001580000000001000000000000e80000000b46120000002f441a0029796921060000000001000000000000e80000000000d80000001542c300000019c2830000001ac2c3050492d91106058493011106000003b0e4c40000000003980000000001c800000090e75300000000042000000094670b000000000348000000000310000000b952c30000000002400000000001b00000000001500000000f441a00000000010000000030a19b0000001942c300000059435b052494812116000000000428000000f5439b00000000042000000094670b00000000034800000094650b0000000002d00000000001c80000000001b000000027342200000000010000a1795121160021796921160000000001000000000000e80000000000d80000000000c800000007222200000007322200000004479300000011e2830000002c650b0000001562c30000001ac4c300000014c793057d4ceb02ee05754ceb02f60000000001d000000098c753000000000458000000000440000000d9511b0000000003c8000000b93163000000000398000000000388000000d8d11b000000000350000000b8b163000000000320000000000248000000b952c30000000002400000000001c80000000001b80000000001a0000000b152c300000000015800000011e2830000001562c30000001ac4c305aceae92106052ceaf121060000000001d000000098c753000000000458000000000388000000d8d11b000000000350000000b8b1630000000003200000000002480000000001b8000000b152c30000000001580000000000d80000002b46120000001162c300000074671300000051635b012524d92116000000000450000000f4e7130000000004380000000003c0000000d8d1130000000002d80000000001d0000000e467130000000001980000000000d80000000000c80000000001000000000000e80000000000b80000000b460a00000007221a0000002f421a00000007222202a92119090600000074671300000015c583002d2519211e00000eac458c012d24d9211e0000000001d000000000045000000099c54b0000000004380000000003d80000000003c0000000d8d1130000000002d8000000b9c443000000000198000000b5c4430000000001200000000000c80000000000e80000000001000000000000d80000000000b80000000000a80000000000f800000006221a0001191100fe00000078c15b00000011e54301054b5919160005554919160000000003b0000000f4c79300000000044000000095e50b0000000004280000000003c8000000000338000000b5e443000000000218000000b1e4430000000001a0000000b5a30300000000016000000078570b00000015e50300000059511b00055549191600054c89191600000000042800000091e54b0000000004400000000003c80000000003b0000000000360000000b5e443000000000218000000b1e4430000000001a0000000b0a15b0000000001380000000000f80281715119160081795119160000000000f80000000000e80000000000d80000000f421a0000000001000000002b460a0000000000b800000007221a0000006cc19300000015630300000011e34300000011e54300000035c58b00000078c753007d4ceb533e000009c8d7040000000003b0001d4cf4eb560005554cf4ee0000000003b0000000000338000000000458000000000450000000f4c79300000000044000000095e50b0000000004280000000003c80000000003500000000002c0000000b953030000000002b8000000b8a15b000000000230000000b5e443000000000218000000d8c0d30000000001e80000000001e0000000b8a11b0000000001b8000000b1e4430000000001a0000000b5a30300000000016000000015e30300000058d11b00000078570b00000015e50300000059511b00000035c58b00000015631b0005554cf4ee00054cf4ec8e00000000042800000000045800000000045000000091e54b0000000004400000000003c80000000003b0000000000360000000000350000000000338000000b8a15b000000000230000000b5e443000000000218000000b8a11b0000000001b8000000b1e4430000000001a0000000b0a15b0000000001380000000000f800000015630300000011e34300000078c75301aceb397156012ceb597156000000000338000000000458000000b5e5030000000003b00000000003500000000002c0000000d8c0d30000000001e8000000b8a11b0000000001b8000000b5a30300000000016000000015e30300000078570b00000035e50b00000078d713000cf4897956000000000450000000000428000000000360000000000338000000b8a15b000000000230000000b0a15b0000000001380000000000f80000000000e800000027322200000000010000000007222202a9716959560000000b581a00000000010000000015c38300000015c58300000035e50b002d1c89695600000eac458c042cdc8969560000000001d00000000004500000000004280000000003d8000000000360000000d8d1130000000002d8000000b0a15b000000000138000000b5c44300000000012000000074670b00000015c38300000074671300000015c58300000015439b00000035e50b0005251c948e00000eac458c010524dc948e0000000001d000000000045000000099c54b0000000004380000000004280000000004200000000003d80000000003c0000000000360000000000348000000d8d1130000000002d8000000b0a19b0000000001b0000000b9c443000000000198000000b0a15b000000000138000000b5c4430000000001200000000001000000000000f80000000000e80000000000b80000000000d80000000000a80000000000c800000000009800000027322a0000000001080000000f52120000000000f00000002b540a0000000000c0
private theorem chunk_ok_123 :
    (checkStream 419 stream_123 0x1457ffff 0x5ffff).1 = true := by
  decide +kernel

private def stream_124 : Nat := 0x2ec212
private theorem chunk_ok_124 :
    (checkStream 1 stream_124 0x1453ffff 0x1001ffff).1 = true := by
  decide +kernel

private def stream_125 : Nat := 0x2eb212
private theorem chunk_ok_125 :
    (checkStream 1 stream_125 0x453ffff 0x401ffff).1 = true := by
  decide +kernel

private def stream_126 : Nat := 0xac40a
private theorem chunk_ok_126 :
    (checkStream 1 stream_126 0x53ffff 0x41ffff).1 = true := by
  decide +kernel

private def stream_127 : Nat := 0xab40a
private theorem chunk_ok_127 :
    (checkStream 1 stream_127 0x13ffff 0x11ffff).1 = true := by
  decide +kernel

private def stream_128 : Nat := 0x6221a0000002f521a0089211108fe00000074c19b00000011d583010d33612116000d3d3121160000000003a8000000f8c75300000000045800000099d50b0000000004200000000003e0000000000330000000b9d443000000000210000000b9a3030000000001d8000000b1d44300000000012800000074670b00000019d503000000784753000d3d312116000d3491211600000000042000000091d58b0000000004580000000003e00000000003a8000000000348000000b9d443000000000210000000b0a19b0000000001b0000000b1d4430000000001280000000001000289695921160089815921160000000001000000000000e00000000000d00000000001080000000ec21a0000000000f80000002ac60a0000000000b000000006a21a0000002f52220000006cc15300000019530300000011d38300000011d58300000074c793007d34bb4b36000000f8c7530000000004580000000004400000000003e0000000d067530000000003a8000000000368000000d0674b000000000330000000b563030000000002c00000000002b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000006cc15300000019530300000011d38300000011d58300000039c54b00000074c793007d34bb4b36000009a8e7040000000003a8001d34c4bb4e00053d34c4be0000000003a8000000000330000000f8c75300000000045800000000044000000000043800000099d50b0000000004200000000003e0000000000368000000b563030000000002c00000000002b8000000b4a19b000000000228000000b9d443000000000210000000b9a3030000000001d8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d443000000000128000000000108000000006b1900000019d30300000074670b00000078474b00000019d50300000078475300000039c54b00000019531b00053d34c4be000534c4bc9600000000042000000091d58b0000000004580000000004400000000004380000000003e00000000003a8000000000368000000000348000000000330000000b4a19b000000000228000000b9d443000000000210000000b0a19b0000000001b0000000b4a11b000000000140000000b1d44300000000012800000000010800000000010000000019530300000011d38300000074c79301acbb31695e012cbb61695e000000000330000000000440000000b9d5030000000003a80000000003680000000002b8000000b9a3030000000001d8000000d4c0d3000000000170000000b4a11b000000000140000000006b1900000019d30300000074670b00000039d50b00000074e713000cc491815e000000000438000000000420000000000348000000000330000000b4a19b000000000228000000b0a19b0000000001b00000000001080000000001000000000000e000000000011000000026b2220000000000f800000006a22202a9716959560000000b581a00000019c34300000019c54300000039d50b002d2491715e00000ecc454c042cac91715e0000000001580000000004380000000004200000000003c000000000034800000098454b0000000002f0000000b0a19b0000000001b0000000b9c44300000000019800000000010800000000010000000015c38300000015c58300000070d793002d1c896956000000f8d7130000000004500000000004280000000003d8000000000360000000b0a15b000000000138000000b5c4430000000001200000002b581a00000000010800000074670b00000015c38300000074671300000015c58300000039d50b00000070d7930005251c948e000000f8d71300000000045000000099c54b0000000004380000000004280000000004200000000003d80000000003c0000000000360000000000348000000b0a19b0000000001b0000000b9c443000000000198000000b0a15b000000000138000000b5c44300000000012000000019c34300000078570b00000019c54300000078571300000039d50b00000019435b0005251c948e00000ecc454c01051cac948e00000000015800000000043800000095c58b0000000004500000000004280000000004200000000003d80000000003c000000000036000000000034800000098454b0000000002f0000000b0a19b0000000001b0000000b9c443000000000198000000b0a15b000000000138000000b5c4430000000001200000000001080000000001000000000000f80000000000e00000000000b00000000000d00000000000a00000000000c8
private theorem chunk_ok_128 :
    (checkStream 281 stream_128 0x69afffff 0x3ffff).1 = true := by
  decide +kernel

private def stream_129 : Nat := 0x2f421a0000002f521a0000002f522200000004571300000015c2830000002c454b0000001942c300000018d713057d1c8af2de057d1c8afaf6000003d0d4c400000000039000000000015000000000045000000090d7930000000004280000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000cc6b0b000000000310000000b562c3000000000248000000b162c30000000001d00000000001c80000000001580000000001380000000001200000002c454b0000001942c30782f2d9715e0782faf1715e000003d0d4c4000000000390000000000150000000cc6b13000000000388000000cc6b0b000000000310000000b562c3000000000248000000b162c30000000001d00000000001c80000000001580000000000f800000006b4220000002c550b00000074b1130782faf18176000000b531a3000000000390000000cc6b13000000000388000000b562c3000000000248000000b162c30000000001d00000000001580000000001500000000000f80000000000e00000000ac6120000002ec41a00298171190e0000000000f80000000000e00000000000d000000015c2830000001942c305a48ad9110e05a48af9110e000003d0d4c400000000039000000000015000000090d79300000000042800000098570b000000000360000000cc6b0b000000000310000000b562c30000000002480000000001c80000000001380000000ec41a0000000000f800000030a15b0000001542c300000055439b052c8c791916000000f9435b00000000042800000000042000000098570b00000000036000000098550b0000000002e800000000015000000000013800000026b4220000000000f800a9815919160029817119160000000000f80000000000e00000000000d00000000000c800000000011000000006a22200000006b22200000004475300000011d2830000002c550b0000001952c300000018c753057d34bafae6057d34bafaf6000003d4c4c400000000038800000000015800000000045800000094c7930000000004400000009847530000000003e0000000cc695300000000039000000098474b000000000368000000cc694b000000000318000000b562c3000000000248000000000240000000b162c30000000001d000000000015000000000014000000000012800000004475300000011d2830000002c550b0000001952c300000018c753057d34bafae6057d34bafaf600000000015800000000045800000094c7930000000004400000009847530000000003e0000000b531a3000000000390000000cc6b1300000000038800000098474b000000000368000000b4b1a3000000000318000000b562c3000000000248000000000240000000b162c30000000001d000000000015000000000014000000000012800000000011000000011d2830000001952c305acbae1190e05acbaf1190e000003d4c4c400000000038800000000015800000094c79300000000044000000098474b000000000368000000cc694b000000000318000000000240000000b162c30000000001d000000000014000000011d2830000001952c305acbae1190e05acbaf1190e00000000015800000094c793000000000440000000cc6b1300000000038800000098474b000000000368000000b4b1a3000000000318000000000240000000b162c30000000001d00000000001400000000001100000000000d00000002ac61200000034a11b0000001152c300000051539b052cbca91916000000f9531b00000000044000000000043800000098474b00000000036800000098454b0000000002f00000000001580000000001400000000000d00000000000c80000000000f80000000000e00000000000b00000000001080000000ac60a00000006a21a0000002ec21a00000006a22202a92119090600000074671300000015c583002d2519211e000000f8d71300000000045000000099c54b0000000004380000000003d80000000003c0000000b9c443000000000198000000b5c44300000000012000000019c543000000785713002d2519211e00000ecc454c012d1ca9211e00000000015800000000043800000095c58b0000000004500000000003d80000000003c000000098454b0000000002f0000000b9c443000000000198000000b5c4430000000001200000000001080000000000c80000000000e00000000000f80000000000d00000000000b00000000000a0000000000100
private theorem chunk_ok_129 :
    (checkStream 273 stream_129 0x69afffff 0xbffff).1 = true := by
  decide +kernel

private def stream_130 : Nat := 0x2f5212
private theorem chunk_ok_130 :
    (checkStream 1 stream_130 0x69a7ffff 0x4003ffff).1 = true := by
  decide +kernel

private def stream_131 : Nat := 0x2f4212
private theorem chunk_ok_131 :
    (checkStream 1 stream_131 0x29a7ffff 0x2003ffff).1 = true := by
  decide +kernel

private def stream_132 : Nat := 0x2f3212
private theorem chunk_ok_132 :
    (checkStream 1 stream_132 0x9a7ffff 0x803ffff).1 = true := by
  decide +kernel

private def stream_133 : Nat := 0xb540a
private theorem chunk_ok_133 :
    (checkStream 1 stream_133 0x1a7ffff 0x103ffff).1 = true := by
  decide +kernel

private def stream_134 : Nat := 0xb440a
private theorem chunk_ok_134 :
    (checkStream 1 stream_134 0xa7ffff 0x83ffff).1 = true := by
  decide +kernel

private def stream_135 : Nat := 0xb340a
private theorem chunk_ok_135 :
    (checkStream 1 stream_135 0x27ffff 0x23ffff).1 = true := by
  decide +kernel

private def stream_136 : Nat := 0x6a2220000006cc19300000015630300000011e34300000011e54300000035c58b00000031d58b007d4ceb533e000009c8d7040000000003b0001d4cf4eb560005554cf4ee0000000003b0000000000338000000000458000000000450000000b9531b00000000044000000095e50b0000000004280000000003c80000000003500000000002c0000000b953030000000002b8000000b8a15b000000000230000000b5e443000000000218000000d8c0d30000000001e80000000001e0000000b8a11b0000000001b8000000b1e4430000000001a0000000b5a30300000000016000000015e30300000058d11b00000078570b00000015e50300000059511b00000035c58b00000031d58b0005554cf4ee00054cf4ec8e00000000042800000000045800000000045000000091e54b0000000004400000000003c80000000003b0000000000360000000000350000000000338000000b8a15b000000000230000000b5e443000000000218000000b8a11b0000000001b8000000b1e4430000000001a0000000b0a15b0000000001380000000000f800000000eb110000000000f000000015630300000011e34300000078c75301aceb397156012ceb597156000000000338000000000458000000b5e5030000000003b00000000003500000000002c0000000d8c0d30000000001e8000000b8a11b0000000001b8000000b5a30300000000016000000015e30300000078570b00000035e50b00000078d713000cf4897956000000000450000000000428000000000360000000000338000000b8a15b000000000230000000b0a15b0000000001380000000000f80000000000e800000027322a0000000001080000000f52220000000001100000002732220000000001000000002b580a0000000000c000000007222202a9716959560000000b581a00000000010000000015c38300000015c58300000035e50b002d1c89695600000eac458c042cdc8969560000000001d00000000004500000000004280000000003d8000000000360000000d8d1130000000002d8000000b0a15b000000000138000000b5c44300000000012000000074670b00000015c38300000074671300000015c58300000039d50b00000035e50b0005251c948e00000eac458c010524dc948e0000000001d000000000045000000099c54b0000000004380000000004280000000004200000000003d80000000003c0000000000360000000000348000000d8d1130000000002d8000000b0a19b0000000001b0000000b9c443000000000198000000b0a15b000000000138000000b5c4430000000001200000000001000000000000f800000027322a00000000010802a9716959560000000b581a00000019c34300000019c54300000039d50b002d2491715e00000ecc454c042cac91715e0000000001580000000004380000000004200000000003c000000000034800000098454b0000000002f0000000b0a19b0000000001b0000000b9c44300000000019800000000010800000000010000000015c38300000015c58300000035e50b002d1c896956000000b1635b0000000004500000000004280000000003d8000000000360000000b0a15b000000000138000000b5c4430000000001200000002b581a00000000010800000074670b00000015c38300000074671300000015c58300000039d50b00000035e50b0005251c948e000000b1635b00000000045000000099c54b0000000004380000000004280000000004200000000003d80000000003c0000000000360000000000348000000b0a19b0000000001b0000000b9c443000000000198000000b0a15b000000000138000000b5c44300000000012000000019c34300000078570b00000019c54300000078571300000039d50b00000035e50b0005251c948e00000ecc454c01051cac948e00000000015800000000043800000095c58b0000000004500000000004280000000004200000000003d80000000003c000000000036000000000034800000098454b0000000002f0000000b0a19b0000000001b0000000b9c443000000000198000000b0a15b000000000138000000b5c4430000000001200000000001080000000001000000000000f80000000000c00000000000e80000000000b80000000000e0
private theorem chunk_ok_136 :
    (checkStream 261 stream_136 0xe7fffff 0x7ffff).1 = true := by
  decide +kernel

private def stream_137 : Nat := 0x26b222
private theorem chunk_ok_137 :
    (checkStream 1 stream_137 0x8e7fffff 0x47ffff).1 = true := by
  decide +kernel

private def stream_138 : Nat := 0xb580a0000000722220000002f522200000007222a0000006cc15300000019530300000011d38300000011d58300000031e54b007d34bb4b36000000b5631b0000000004580000000004400000000003e0000000d067530000000003a8000000000368000000d0674b000000000330000000b563030000000002c00000000002b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000006cc15300000019530300000011d38300000011d58300000039c54b00000031e54b007d34bb4b36000009a8e7040000000003a8001d34c4bb4e00053d34c4be0000000003a8000000000330000000b5631b00000000045800000000044000000000043800000099d50b0000000004200000000003e0000000000368000000b563030000000002c00000000002b8000000b4a19b000000000228000000b9d443000000000210000000b9a3030000000001d8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d443000000000128000000000108000000006b1900000019d30300000074670b00000078474b00000019d50300000078475300000039c54b00000031e54b00053d34c4be000534c4bc9600000000042000000091d58b0000000004580000000004400000000004380000000003e00000000003a8000000000368000000000348000000000330000000b4a19b000000000228000000b9d443000000000210000000b0a19b0000000001b0000000b4a11b000000000140000000b1d44300000000012800000000010800000000010000000019530300000011d38300000031e54b01acbb31695e012cbb61695e000000000330000000000440000000b9d5030000000003a80000000003680000000002b8000000b9a3030000000001d8000000d4c0d3000000000170000000b4a11b000000000140000000006b1900000019d30300000074670b00000039d50b00000074e713000cc491815e000000000438000000000420000000000348000000000330000000b4a19b000000000228000000b0a19b0000000001b00000000001080000000001000000000000e00000000000f00000000001100000000000e80000000000c0
private theorem chunk_ok_138 :
    (checkStream 137 stream_138 0x8effffff 0x8047ffff).1 = true := by
  decide +kernel

private def stream_139 : Nat := 0x6cc19300000030558b00000011e34300000078474b00000011e54300000035c58b00000031d58b007d4ceb533e007cecbb533e000000000440000009c8d7040000000003b0005cf4eb5b560005554cf4ee000554f4ecbe0000000004400000000003b0000000000338007d4ceb3b36007cecbb3b36000000000440005cf4eb5b36000000000338000001ace5040000000003b00000000002b800000000045800000000045000000095e50b0000000004280000000003c8000000000368000000000350000000d0674b0000000003300000000002c0000000b8a15b000000000230000000b5e443000000000218000000d8c0d30000000001e80000000001e0000000b8a11b0000000001b8000000b1e4430000000001a0000000d4c0d3000000000170000000b5a303000000000160000000b4a11b00000000014000000030654b00000078c15300000011e34300000078474b00000031e54b00000078c753007cecbb3b36005cecbb5b36000000000338000000000458000000000440000000f9415b0000000003b0000000000368000000000350000000d0674b0000000003300000000002c00000000002b8000000d8c0d30000000001e8000000b8a11b0000000001b8000000d4c0d3000000000170000000b5a303000000000160000000b4a11b0000000001400000000000f00000000b581200000019530300000078c15300000011e34300000078474b00000031e54b00000078c753007cecbb3b36005cecbb5b36000000000338000000000458000000000440000000b5e5030000000003b0000000000368000000000350000000d0674b0000000003300000000002c00000000002b8000000d8c0d30000000001e8000000b8a11b0000000001b8000000d4c0d3000000000170000000b5a303000000000160000000b4a11b0000000001400000000000f00000000000e80000006cc19300000015630300000011e34300000078474b00000011e54300000035c58b00000031d58b007d4ceb533e007cecbb533e000000000440000009c8d7040000000003b0005cf4eb5b560005554cf4ee000554f4ecbe0000000004400000000003b0000000000338007d4ceb3b36007cecbb3b36000000000440005cf4eb5b36000000000338000001ace5040000000003b00000000002b800000000045800000000045000000095e50b0000000004280000000003c8000000000368000000000350000000d0674b0000000003300000000002c0000000b8a15b000000000230000000b5e443000000000218000000d8c0d30000000001e80000000001e0000000b8a11b0000000001b8000000b1e4430000000001a0000000d4c0d3000000000170000000b5a303000000000160000000b4a11b0000000001400000002b58120000000000f000000019530300000015630300000011e34300000078474b00000019531b00000031d58b007cecbb3b36005cecbb5b36000000000338000000000458000000000440000000b5e5030000000003b0000000000368000000000350000000d0674b0000000003300000000002c00000000002b8000000d8c0d30000000001e8000000b8a11b0000000001b8000000d4c0d3000000000170000000b5a303000000000160000000b4a11b00000000014000000019530300000015630300000011e34300000078474b00000031e54b00000078c753007cecbb3b36005cecbb5b36000000000338000000000458000000000440000000b5e5030000000003b0000000000368000000000350000000d0674b0000000003300000000002c00000000002b8000000d8c0d30000000001e8000000b8a11b0000000001b8000000d4c0d3000000000170000000b5a303000000000160000000b4a11b0000000001400000000000f00000000000e80000000000e000000027322a00000000010800000007222a0000006cc15300000030654b00000058d11b00000011d38300000011d58300000031e54b007d34bb4b36007cecbb4b36000000000458007d34bb3b36007cecbb3b360000000004580000000002c00000000004400000000003e0000000d067530000000003a8000000000368000000000350000000f8c15b000000000338000000d0674b0000000003300000000002b8000000d8c0d30000000001e8000000b8a11b0000000001b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000006cc15300000030654b00000058d11b00000011d38300000011d58300000039c54b00000031e54b007d34bb4b36007cecbb4b36000000000458000009a8e7040000000003a8005cc4bb634e00053d34c4be00053cecc4be0000000004580000000003a8000000000330007d34bb3b36007cecbb3b36000000000458005cc4bb633e000000000330000001ccd5040000000003a80000000002c000000000044000000000043800000099d50b0000000004200000000003e0000000000368000000000350000000d0578b0000000003380000000002b8000000b4a19b000000000228000000b9d443000000000210000000d8c0d30000000001e8000000b9a3030000000001d8000000b8a11b0000000001b8000000d4c0d3000000000170000000000168000000b4a11b000000000140000000b1d4430000000001280000000001080000002b581200000019530300000015630300000058d11b00000011d38300000031e54b00000015631b007cecbb3b36000000000458000000000440000000000368000000000350000000f8c15b000000000338000000d0674b0000000003300000000002c00000000002b8000000d8c0d30000000001e8000000b8a11b0000000001b8000000d4c0d3000000000170000000b4a11b00000000014000000019530300000015630300000058d11b00000011d38300000031e54b00000015631b007cecbb3b36005cecbb633e000000000330000000000458000000000440000000b9d5030000000003a8000000000368000000000350000000d0578b0000000003380000000002c00000000002b8000000d8c0d30000000001e8000000b9a3030000000001d8000000b8a11b0000000001b8000000d4c0d3000000000170000000b4a11b0000000001400000000001080000000000e80000000000e00000000000f00000000000c0000000273222000000000100
private theorem chunk_ok_139 :
    (checkStream 385 stream_139 0x8effffff 0x80c7ffff).1 = true := by
  decide +kernel

private def stream_140 : Nat := 0x7221a
private theorem chunk_ok_140 :
    (checkStream 1 stream_140 0xe3fffff 0x807ffff).1 = true := by
  decide +kernel

private def stream_141 : Nat := 0x1191100fe00000078c15b00000078474b00000011e543000009ace50405835b5119160000000001e0000555491916000554b919160000000004400000000003b005835b3119160185533119160000000003b00000000002b800000095e50b0000000004280000000003c8000000000368000000000338000000f4c19b000000000330000000b5e443000000000218000000b1e4430000000001a0000000d4c0d3000000000170000000b5a303000000000160000000b4a11b00000000014000000030654b00000078c15b05835b311916000000f9415b0000000003b0000000000338000000f4c19b0000000003300000000002b8000000d4c0d3000000000170000000b5a3030000000001600000000000f000000019530300000078c15b05835b311916000000b5e5030000000003b0000000000338000000f4c19b0000000003300000000002b8000000d4c0d3000000000170000000b5a3030000000001600000000000e80000000000d800000026b2220000000000f800000006a2220001191100fe00000078c15b00000011e54301054b5919160005554919160000000003b0000000b9531b00000000044000000095e50b0000000004280000000003c8000000000338000000b5e443000000000218000000b1e4430000000001a0000000b5a30300000000016000000078570b00000015e50300000059511b00055549191600054c89191600000000042800000091e54b0000000004400000000003c80000000003b0000000000360000000b5e443000000000218000000b1e4430000000001a0000000b0a15b0000000001380000000000f800000000eb110000000000f00281715119160081795119160000000000f80000000000e80000000000d80000000f52220000000001100000000000e00000000000b00000000f521a0000000001080000000f421a0000000001000000002b560a0000000000c00000002b460a0000000000b8
private theorem chunk_ok_141 :
    (checkStream 119 stream_141 0x63fffff 0x27ffff).1 = true := by
  decide +kernel

private def stream_142 : Nat := 0x6a21a
private theorem chunk_ok_142 :
    (checkStream 1 stream_142 0x61fffff 0x407ffff).1 = true := by
  decide +kernel

private def stream_143 : Nat := 0x2ac60a
private theorem chunk_ok_143 :
    (checkStream 1 stream_143 0x25fffff 0x17ffff).1 = true := by
  decide +kernel

private def stream_144 : Nat := 0xec21a
private theorem chunk_ok_144 :
    (checkStream 1 stream_144 0x825fffff 0x57ffff).1 = true := by
  decide +kernel

private def stream_145 : Nat := 0xb560a00000007221a0000002f521a00000007222a0089211108fe00000074c19b00000058d11b00000011d583000009ccd504058b63492116000000000168000d3d312116000d3ce921160000000004580000000003a8058b63392116018d3b3921160000000003a80000000002c000000099d50b0000000004200000000003e0000000000350000000f8c15b000000000338000000000330000000b9d443000000000210000000d8c0d30000000001e8000000b9a3030000000001d8000000b8a11b0000000001b8000000b1d44300000000012800000015630300000074c19b058b63392116000000b9d5030000000003a8000000f8c15b0000000003380000000003300000000002c0000000d8c0d30000000001e8000000b9a3030000000001d80000000000e00000000000d00000002732220000000001000089211108fe00000074c19b00000011d583010d33612116000d3d3121160000000003a8000000b5631b00000000045800000099d50b0000000004200000000003e0000000000330000000b9d443000000000210000000b9a3030000000001d8000000b1d44300000000012800000074670b00000019d503000000784753000d3d312116000d3491211600000000042000000091d58b0000000004580000000003e00000000003a8000000000348000000b9d443000000000210000000b0a19b0000000001b0000000b1d4430000000001280000000001000289695921160089815921160000000001000000000000e00000000000d00000000000b80000000000f00000000001080000000000d80000000000c0
private theorem chunk_ok_145 :
    (checkStream 99 stream_145 0x827fffff 0x8057ffff).1 = true := by
  decide +kernel

private def stream_146 : Nat := 0x2b460a
private theorem chunk_ok_146 :
    (checkStream 1 stream_146 0x82ffffff 0x8077ffff).1 = true := by
  decide +kernel

private def stream_147 : Nat := 0xf421a
private theorem chunk_ok_147 :
    (checkStream 1 stream_147 0x182ffffff 0x80f7ffff).1 = true := by
  decide +kernel

private def stream_148 : Nat := 0x7222a00000007322a0000001162c300000030358b00000004579300000015e2830000002c654b00000030654b0000001662c30000001a54c30000001664c300000030675300000039435b055554f302ee000009c8d7040000000003b005535b3b02ee0553533b02ee0000000003b00000000003380754e34b02ee00000c8c558c0000000004580000000002c00000048c558c0554f4e302fe0554e33b02fe000000000338000000000458000009ad630405535b4b02fe0553534b02fe0000000003b00000000003380000000002c0000000000248000000b5c58b0000000004500000000004280000000003a80000000003980000000003900000000003200000000002b80000000002400000000002300000000002180000000001e80000009064cb0000000001e00000000001d0000000b942c30000000001c80000009054cb000000000168000000b5a303000000000160000000b542c300000000015000000000e8d10000000000e80000001162c300000015e2830000001662c30000001a54c300000075419b050cf2e920fe050b5ae920fe0000000003380000048c558c050ce2f920fe000000000458000000000248050b4ae920fe050b4af920fe0000000002480000000002c0000000b5c58b000000000450000000f9415b0000000003b00000000003a80000000003900000000003200000000002300000000001d00000009054cb000000000168000000b5a303000000000160000000b542c30000000001500000001162c300000015e2830000001662c30000001a54c300000075419b050cf2e920fe050b5ae920fe0000000003380000048c558c050ce2f920fe000000000458000000000248050b4ae920fe050b4af920fe0000000002480000000002c000000098d713000000000450000000b5e5030000000003b00000000003a80000000003900000000003200000000002300000000001d00000009054cb000000000168000000b5a303000000000160000000b542c30000000001500000000000e80000000000d800000000d8d10000000000e00000002b561200000038a15b0000001562c300000030674b00000055631b0504f4e1211e0504e359211e0000000003380584f339211e000009ad63040000000001e805036359211e01053b59211e0000000003a80000000003380000000002c0000000000458000000b5c58b000000000450000000b5439b000000000420000000d057930000000003b0000000000330000000000248000000000230000000e46753000000000210000000b9a3030000000001d8000000b5a30300000000016000000038a15b0000001562c300000030674b00000055631b0504f4e1211e0504e359211e0000000003380584f339211e000009ad63040000000001e805036359211e01053b59211e0000000003a80000000003380000000002c0000000000458000000f1635b000000000450000000b5439b000000000420000000b5e5030000000003b0000000000330000000000248000000000230000000e46753000000000210000000b9a3030000000001d8000000b5a3030000000001600000000000e80000002b581200000015630300000030674b05836339211e000009ad63040000000001e805036359211e000000000338000000b5e5030000000003b0000000b9d5030000000003a80000000003300000000002c0000000b9a3030000000001d8000000b5a3030000000001600000000000e80000000000e00000000000d80000000000d00000000001080000000000f0
private theorem chunk_ok_148 :
    (checkStream 215 stream_148 0x183ffffff 0x180f7ffff).1 = true := by
  decide +kernel

private def stream_149 : Nat := 0x1152c300000030354b00000004675300000019d2830000002c558b00000030558b0000001a52c30000001a54c30000001664c300000030579300000035439b05553cc2fae6000009a8e7040000000003a805536332fae605534b32fae60000000003a80000000003300754b352fae600000c8c654c0000000004400000000002b80000048c654c0554c4b302fe0554b33302fe000000000330000000000440000009cd53040553635302fe0553534b02fe0000000003a80000000003300000000002b8000000000240000000b9c54b0000000004380000000004200000000003b00000000003980000000003900000000003180000000002c00000000002480000000002280000000002100000009064cb0000000001e0000000b9a3030000000001d8000000b942c30000000001c80000000001700000009054cb000000000168000000000158000000b542c30000000001500000001152c300000030354b0000002c558b00000030558b0000001a52c300000030674b0000001a54c30000001664c300000030675300000079415b05534b32fae60553534afae60000000002b805534b3302fe0553534b02fe0000000002b80000000002400000000003b00000000003a80000000003980000000003900000000003300000000003180000000002c00000000002480000009064cb0000000001e0000000b942c30000000001c80000000001700000009054cb000000000168000000000158000000b542c300000000015000000000010800000007342a0000002c654b00000078b15300000030654b00000078c15300000078c15b0000001a54c30000001664c300000030675305535b4b02fe0553534b02fe0000000003b00000000003a80000000003980000000003900000000003380000000002c00000000002b80000000002480000000002400000009064cb0000000001e0000000b942c30000000001c80000009054cb000000000168000000b5a303000000000160000000b542c30000000001500000000001080000000000f000000000e8d10000000000e80000000b56120000002f541a00000078b15300000078c1530000001a54c300000075419b050b4af920fe0000000003a80000000003900000000002c00000000002480000009054cb000000000168000000b542c30000000001500000000001080000000000f00000000000d800000000d8d10000000000e00000001152c300000019d2830000001a52c30000001664c300000079415b0504c2e118fe050362e118fe0000000003300000048c654c0504b30118fe000000000440000000000240050352e118fe0503530118fe0000000002400000000002b8000000b9c54b0000000004380000000003b0000000f5419b0000000003a80000000003980000000003180000000002280000009064cb0000000001e0000000b9a3030000000001d8000000b942c30000000001c80000000001580000001152c300000019d2830000001a52c30000001664c300000079415b0504c2e118fe050362e118fe0000000003300000048c654c0504b30118fe000000000440000000000240050352e118fe0503530118fe0000000002400000000002b800000094e7130000000004380000000003b0000000b9d5030000000003a80000000003980000000003180000000002280000009064cb0000000001e0000000b9a3030000000001d8000000b942c30000000001c80000000001580000000000e00000000f541a0000000001080000002b56120000000000f000000000e8d10000000000e800000034a19b0000001952c300000030578b00000059531b0504c4b1211e0504b361211e0000000003300584c331211e000009cd530400000000017005036359211e01055361211e0000000003b00000000003300000000002b8000000000440000000b9c54b000000000438000000b9435b000000000428000000d067530000000003a8000000000338000000000240000000000228000000e45793000000000218000000b9a3030000000001d8000000b5a30300000000016000000027342a00000000010800000034a19b00000030578b0504c359211e05036359211e000000000330000000b9c54b000000000438000000f9415b0000000003b0000000d067530000000003a8000000000338000000000228000000b9a3030000000001d8000000b5a30300000000016000000030674b00000078c15b05036359211e01053b59211e0000000003a8000000b5439b000000000420000000d057930000000003b0000000000338000000000330000000e46753000000000210000000b9a3030000000001d8000000b5a3030000000001600000000001080000000000f00000000b581200000034a19b00000030578b0504c359211e05036359211e000000000330000000b9c54b000000000438000000b5e5030000000003b0000000d067530000000003a8000000000338000000000228000000b9a3030000000001d8000000b5a30300000000016000000030674b00000078c15b05036359211e01053b59211e0000000003a8000000b5439b000000000420000000b5e5030000000003b0000000000338000000000330000000e46753000000000210000000b9a3030000000001d8000000b5a3030000000001600000000001080000000000f00000000000e800000034a19b0000001952c300000030578b00000059531b0504c4b1211e0504b361211e0000000003300584c331211e000009cd530400000000017005036359211e01055361211e0000000003b00000000003300000000002b8000000000440000000f1539b000000000438000000b9435b000000000428000000b9d5030000000003a8000000000338000000000240000000000228000000e45793000000000218000000b9a3030000000001d8000000b5a30300000000016000000027342a0000000001080000002b58120000000000f000000019530300000030578b05835b31211e000009cd530400000000017005036359211e000000000330000000b5e5030000000003b0000000b9d5030000000003a80000000003380000000002b8000000b9a3030000000001d8000000b5a30300000000016000000030674b00000078c15b05036359211e000000b5e5030000000003b0000000b9d5030000000003a8000000000338000000000330000000b9a3030000000001d8000000b5a3030000000001600000000001080000000000e80000000000e00000000000d80000000000d0
private theorem chunk_ok_149 :
    (checkStream 393 stream_149 0x183ffffff 0x181f7ffff).1 = true := by
  decide +kernel

private def stream_150 : Nat := 0x6221a
private theorem chunk_ok_150 :
    (checkStream 1 stream_150 0x20fffff 0x207ffff).1 = true := by
  decide +kernel

private def stream_151 : Nat := 0xac60a00000006a21a0000002ec21a00000006a2220000001542c300000004671300000019c2830000002c458b0000001ac2c30000001ac4c300000031539b05552492f2de0575249302f6000003b0e4c40000000003980000000001c8000000000438000000b9d50b0000000004200000009467130000000003c000000000038800000094670b000000000348000000000310000000b952c30000000002400000000001d00000000001b0000000000198000000b152c30000000001580000000001500000001542c30000002c458b0000001ac2c30000001ac4c30502f2d96956070302f16956000003b0e4c40000000003980000000001c8000000000388000000000310000000b952c30000000002400000000001d0000000b152c30000000001580000000001500000000001000000000734220000002c650b00000078b1130000001ac4c3070302f1796e000000b93163000000000398000000000388000000b952c30000000002400000000001d00000000001c8000000b152c30000000001580000000001000000000000e800000000ead10000000000f00000000b46120000002f441a0029796921060000000001000000000000e80000000000d80000001542c300000019c2830000001ac2c3050492d91106058493011106000003b0e4c40000000003980000000001c8000000b9d50b00000000042000000094670b000000000348000000000310000000b952c30000000002400000000001b00000000001500000000f441a00000000010000000030a19b0000001942c300000059435b052494812116000000000428000000b9d50b00000000042000000094670b00000000034800000094650b0000000002d00000000001c80000000001b000000027342200000000010000000000eb110000000000f000a1795121160021796921160000000001000000000000e80000000000d80000000000c800000007222200000007322200000004479300000011e2830000002c650b0000001562c30000001ac4c300000039531b057d4ceb02ee05754ceb02f60000000001d0000000b1d58b000000000458000000000440000000d9511b0000000003c8000000b93163000000000398000000000388000000d8d11b000000000350000000b8b163000000000320000000000248000000b952c30000000002400000000001c80000000001b80000000001a0000000b152c300000000015800000000ead10000000000f000000011e2830000001562c30000001ac4c305aceae92106052ceaf121060000000001d000000098c753000000000458000000000388000000d8d11b000000000350000000b8b1630000000003200000000002480000000001b8000000b152c30000000001580000000000d80000002b46120000001162c300000074671300000051635b012524d92116000000000450000000b1539b0000000004380000000003c0000000d8d1130000000002d80000000001d0000000e467130000000001980000000000d80000000000c80000000001000000000000e80000000000b800000027422a0000000001100000000f521a0000000001080000002b560a0000000000c00000000b460a00000007221a0000002f421a00000007222202a92119090600000074671300000015c583002d2519211e00000eac458c012d24d9211e0000000001d000000000045000000099c54b0000000004380000000003d80000000003c0000000d8d1130000000002d8000000b9c443000000000198000000b5c4430000000001200000000000c800000027322a00000000010802a92119090600000074671300000015c583002d2519211e000000b1635b00000000045000000099c54b0000000004380000000003d80000000003c0000000b9c443000000000198000000b5c44300000000012000000019c543000000785713002d2519211e00000ecc454c012d1ca9211e00000000015800000000043800000095c58b0000000004500000000003d80000000003c000000098454b0000000002f0000000b9c443000000000198000000b5c4430000000001200000000001080000000000c80000000000c00000000000e80000000001000000000000d80000000000b80000000000a80000000000e00000000000f80000000000d00000000000b0
private theorem chunk_ok_151 :
    (checkStream 261 stream_151 0x1fffff 0xfffff).1 = true := by
  decide +kernel

private def stream_152 : Nat := 0xb460a0000000b560a00000007221a0000002f421a0000002f521a00000007222200000007222a0000002f522200000004571300000015c2830000002c454b0000001942c300000031635b057d1c8af2de057d1c8afaf6000003d0d4c4000000000390000000000150000000000450000000b5e50b0000000004280000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000cc6b0b000000000310000000b562c3000000000248000000b162c30000000001d00000000001c80000000001580000000001380000000001200000002c454b0000001942c30782f2d9715e0782faf1715e000003d0d4c4000000000390000000000150000000cc6b13000000000388000000cc6b0b000000000310000000b562c3000000000248000000b162c30000000001d00000000001c80000000001580000000000f800000006b4220000002c550b00000074b1130782faf18176000000b531a3000000000390000000cc6b13000000000388000000b562c3000000000248000000b162c30000000001d00000000001580000000001500000000000f80000000000e00000000ac6120000002ec41a00298171190e0000000000f80000000000e00000000000d000000015c2830000001942c305a48ad9110e05a48af9110e000003d0d4c4000000000390000000000150000000b5e50b00000000042800000098570b000000000360000000cc6b0b000000000310000000b562c30000000002480000000001c80000000001380000000ec41a0000000000f800000030a15b0000001542c300000055439b052c8c791916000000b5e50b00000000042800000000042000000098570b00000000036000000098550b0000000002e800000000015000000000013800000026b4220000000000f800a9815919160029817119160000000000f80000000000e00000000000d00000000000c800000000011000000006a22200000006b22200000004475300000011d2830000002c550b0000001952c300000035631b057d34bafae6057d34bafaf6000003d4c4c4000000000388000000000158000000000458000000b1e54b0000000004400000009847530000000003e0000000cc695300000000039000000098474b000000000368000000cc694b000000000318000000b562c3000000000248000000000240000000b162c30000000001d000000000015000000000014000000000012800000004475300000011d2830000002c550b0000001952c300000035631b057d34bafae6057d34bafaf6000000000158000000000458000000b1e54b0000000004400000009847530000000003e0000000b531a3000000000390000000cc6b1300000000038800000098474b000000000368000000b4b1a3000000000318000000b562c3000000000248000000000240000000b162c30000000001d000000000015000000000014000000000012800000000011000000011d2830000001952c305acbae1190e05acbaf1190e000003d4c4c4000000000388000000000158000000b1e54b00000000044000000098474b000000000368000000cc694b000000000318000000000240000000b162c30000000001d000000000014000000011d2830000001952c305acbae1190e05acbaf1190e000000000158000000b1e54b000000000440000000cc6b1300000000038800000098474b000000000368000000b4b1a3000000000318000000000240000000b162c30000000001d00000000001400000000001100000000000d00000002ac61200000034a11b0000001152c300000051539b052cbca91916000000b1e54b00000000044000000000043800000098474b00000000036800000098454b0000000002f00000000001580000000001400000000000d00000000000c80000000000f80000000000e00000000000b00000000000f00000000000e80000000001080000000001000000000000d80000000000c00000000000b8
private theorem chunk_ok_152 :
    (checkStream 241 stream_152 0x3fffff 0x1fffff).1 = true := by
  decide +kernel

private def stream_153 : Nat := 0x7222a00000007322a00000004475300000011d2830000002c550b00000011e2830000002c654b00000019c54b00000038d713057cecbafae6057d34bafae6000000000458057cbcaafaf6000003d4c4c4000000000388000000000158057cecbaeae6057d34baeae6000000000458057cbcaaf2ee000003d4c4c4000000000388000000000158000003b162c400000000032000000000024800000bd4c4c4055cdcbaf2e60000000003880554ecdcbcae055534dcbcae0000000004580000000001580000000001d0000000000450000000b1e54b0000000004400000000004380000009847530000000003e0000000cc695300000000039000000098474b000000000368000000b1e343000000000350000000cc694b00000000031800000098454b0000000002f0000000b163430000000002d80000000002400000000001b800000000015000000000014000000000012800000004475300000011d2830000002c550b00000011e2830000002c654b00000019c54b00000038d713057cecbafae6057d34bafae6000000000458057cbcaafaf600000000015800000bb162c40000000001d0057cecbaeae6057d34baeae600000000045800000bd4c4c40000000001d0057cbcaaf2ee0554ecdcbcae055534dcbcae0000000004580000000001d0000000000158000000000248000000000450000000b1e54b0000000004400000000004380000009847530000000003e0000000b531a3000000000390000000cc6b1300000000038800000098474b000000000368000000b1e343000000000350000000cc598b000000000320000000b4b1a300000000031800000098454b0000000002f0000000b163430000000002d80000000002400000000001b80000000001500000000001400000000001280000000001100000002b561200000011d28300000011e2830000001952c30000001562c300000019c54b00000071635b057cecbaeae6000003b162c4000000000320055cecdcbae60000000001d0055cecbcaaee000003b162c40000000003200554ecdcbcae0000000001d0000000000158000000f5631b000000000458000000000450000000b1e54b00000000044000000000043800000098474b000000000368000000b1e343000000000350000000cc694b00000000031800000098454b0000000002f0000000b163430000000002d80000000002480000000002400000000001b800000000014000000011d28300000011e2830000001952c30000001562c300000019c54b00000071635b057cecbaeae600000bd4c4c40000000001d0055cecbcaaee0554ecdcbcae0000000001d0000000000158000000f5631b000000000458000000000450000000b1e54b000000000440000000000438000000cc6b1300000000038800000098474b000000000368000000b1e343000000000350000000cc598b000000000320000000b4b1a300000000031800000098454b0000000002f0000000b163430000000002d80000000002480000000002400000000001b80000000001400000000001100000000000d80000000000d00000002ac61200000034a11b0000001152c300000038a11b0000001162c300000078571300000019c54b01551cecbcae0554ecdcbcae000000000450000000d8c753000000000458000000b1e54b0000000004400000000004380000000003d800000098474b000000000368000000b1e34300000000035000000098454b0000000002f0000000b163430000000002d80000000001d00000000001b8000000000158000000000140000000e457130000000001200000000000d00000000000c80000000001080000000000f0
private theorem chunk_ok_153 :
    (checkStream 223 stream_153 0x1b1ffffff 0x3fffff).1 = true := by
  decide +kernel

private def stream_154 : Nat := 0x27422a
private theorem chunk_ok_154 :
    (checkStream 1 stream_154 0x5b1ffffff 0x13fffff).1 = true := by
  decide +kernel

private def stream_155 : Nat := 0x2ac6120000002b461200000034a11b0000001152c300000038a11b0000001162c300000074671300000015c58b015524ecdcbe0554ecdcbcae000000000438000000b1d58b000000000458000000000450000000d4c7930000000004400000000003c0000000b1d383000000000368000000d8d11b000000000350000000b153830000000002f0000000d8d1130000000002d80000000001d00000000001b8000000e4671300000000019800000000015800000000014000000027342a00000000010800000034a11b0000001152c300000038a11b0000001162c300000074671300000015c58b015524ecdcbe0554ecdcbcae000000000438000000f5631b000000000458000000000450000000b1e54b0000000004400000000003c0000000b1d383000000000368000000d8d11b000000000350000000b153830000000002f0000000d8d1130000000002d80000000001d00000000001b8000000e4671300000000019800000000015800000000014000000034a11b0000001152c300000038a11b0000001162c300000019c54b00000051635b0554ecdcbcae000000f5631b000000000458000000000450000000b1e54b000000000440000000000438000000b1d383000000000368000000d8d11b000000000350000000b153830000000002f0000000d8d1130000000002d80000000001d00000000001b80000000001580000000001400000000001080000000000f00000000000d80000000000d0
private theorem chunk_ok_155 :
    (checkStream 91 stream_155 0x5b3ffffff 0x4013fffff).1 = true := by
  decide +kernel

private def stream_156 : Nat := 0x11d28300000004479300000011e2830000002c650b0000002c558b0000001ac4c300000034e71300000015c58b057cecbb02ee057d4ceb02ee0000000004400574ecdb02f60000000001d000000bd152c4000000000158057cecbaeae6057d4ceaeae6000000000440055cecdaf2e60000000001d0000003d4c4c40554ecdcbcae05554cecdcae0000000004400000000001d0000000000158000000000240000000b1d58b000000000458000000000450000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000001c80000000001b80000000001a000000000014000000011d28300000004479300000011e2830000002c650b0000002c558b0000002c6b1300000019c54b00000038d713057cecbb02ee057d4ceb02ee0000000004400574ecdb02f60000000001d000000bd152c4000000000158057cecbaeae6057d4ceaeae6000000000440055cecdaf2e60000000001d0000003d4c4c40554ecdcbcae05554cecdcae0000000004400000000001d0000000000158000000000240000000b1d58b000000000458000000000450000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000001c80000000001b80000000001a000000000014000000000010800000007342a00000011d28300000011e2830000002c654b00000078b15300000019c54b00000038d713057cecbaeae6055cecdcbae60000000001d0055cecbcaaee0554ecdcbcae0000000001d000000000015800000098c753000000000458000000000450000000b1e54b000000000440000000000438000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000002400000000001b80000000001400000000001080000000000f00000000b56120000002f541a00000011d28300000011e2830000001952c300000078b15300000019c54b00000038d713057cecbaeae6055cecdcbae60000000001d0055cecbcaaee0554ecdcbcae0000000001d000000000015800000098c753000000000458000000000450000000b1e54b000000000440000000000438000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000002400000000001b80000000001400000000001080000000000f00000000000d800000011d28300000004479300000011e2830000002c650b0000001562c30000001ac4c300000034e71300000015c58b057cecbb02ee057d4ceb02ee0000000004400574ecdb02f60000000001d000000bd152c4000000000158057cecbaeae6057d4ceaeae6000000000440055cecdaf2e60000000001d0000003d4c4c40554ecdcbcae05554cecdcae0000000004400000000001d0000000000158000000000240000000b1d58b000000000458000000000450000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000001c80000000001b80000000001a00000000001400000000f541a0000000001080000002b56120000000000f000000011d28300000011e2830000001952c30000001562c30000001ac4c300000071539b00000015c58b057cecbaeae6055cecbaf2e60000000001d0000003d4c4c40554ecdcbcae0000000001d0000000000158000000b1d58b000000000458000000000450000000f9531b000000000440000000000438000000000388000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000002400000000001b800000000014000000027342a00000000010800000011d28300000011e2830000001952c30000001562c30000001ac4c300000071539b00000015c58b057cecbaeae6055cecbaf2e60000000001d0000003d4c4c40554ecdcbcae0000000001d000000000015800000098c753000000000458000000000450000000b1e54b000000000440000000000438000000000388000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000002400000000001b800000000014000000011d28300000011e2830000001952c30000001562c300000019c54b057cecbaeae600000bd4c4c4055cecbaf2e60000000003880000000001d0055cecbcaaee000004ac458c0554ecdcbcae0000000004500000000001d000000000015800000098c753000000000458000000b1e54b000000000440000000000438000000b1d383000000000368000000d8d11b000000000350000000b8b163000000000320000000cc694b000000000318000000b153830000000002f0000000d8d1130000000002d80000000002480000000002400000000001b80000000001400000000001080000000000f00000000000d80000000000d0
private theorem chunk_ok_156 :
    (checkStream 359 stream_156 0x5b3ffffff 0x4033fffff).1 = true := by
  decide +kernel

private def stream_157 : Nat := 0x73222
private theorem chunk_ok_157 :
    (checkStream 1 stream_157 0x1b0ffffff 0x1003fffff).1 = true := by
  decide +kernel

private def stream_158 : Nat := 0x72222
private theorem chunk_ok_158 :
    (checkStream 1 stream_158 0xb0ffffff 0x203fffff).1 = true := by
  decide +kernel

private def stream_159 : Nat := 0x2b580a
private theorem chunk_ok_159 :
    (checkStream 1 stream_159 0x91ffffff 0xbfffff).1 = true := by
  decide +kernel

private def stream_160 : Nat := 0xf5222
private theorem chunk_ok_160 :
    (checkStream 1 stream_160 0x491ffffff 0x1bfffff).1 = true := by
  decide +kernel

private def stream_161 : Nat := 0x2ac6120000001542c30000001152c300000019c28300000019d2830000001ac2c30000001a52c300000015e50b00000079531b0554c492e2de0554c4b492de0000000002400554c49482e60554c4b494860000000002400000000001c8000000000440000000f1539b000000000438000000000428000000b9d50b00000000042000000094670b000000000348000000b9d30300000000033000000000031800000000031000000094650b0000000002d0000000b953030000000002b80000000002280000000001b000000000015800000000015000000000eb190000000001080000000f441a00000000010000000000eb110000000000f00000002b46120000000000e800000034a11b00000030a19b0000001942c300000034a19b0000001952c300000015e50b0554c4bc94860554c4b49486000000000440000000d4e713000000000438000000000428000000b9d50b00000000042000000098474b00000000036800000094670b000000000348000000b9d30300000000033000000094650b0000000002d0000000b953030000000002b80000000002400000000002280000000001c80000000001b000000000014000000000eb1900000000010800000027342200000000010000000000eb110000000000f000000030a19b00000034a19b050cc4917956000000d4e713000000000438000000b9d50b00000000042000000094670b000000000348000000b9d3030000000003300000000002280000000001b000000034a11b0000001152c3000000746713010524b9796e0504bca9796e000000000438000000d4c7930000000004400000000003c0000000b1d383000000000368000000b153830000000002f0000000e4671300000000019800000000015800000000014000000000010000000027342a00000000010800000030a19b00000034a19b050cc4917956000000d4e713000000000438000000b9d50b00000000042000000094670b000000000348000000b9d3030000000003300000000002280000000001b000000000eb1900000000010800000034a11b0000001152c3000000746713010524b9796e0504bca9796e000000000438000000b1e54b0000000004400000000003c0000000b1d383000000000368000000b153830000000002f0000000e467130000000001980000000001580000000001400000000001000000000000f00000000000e80000000000d80000000000d0
private theorem chunk_ok_161 :
    (checkStream 149 stream_161 0x493ffffff 0x401bfffff).1 = true := by
  decide +kernel

private def stream_162 : Nat := 0x2c550b00000004671300000019c2830000002c458b00000019d2830000001ac2c30000001a52c30000001ac4c300000015e50b00000034c793000000cc454c05552492f2de0000000004380554c492e2de0554ac92e2de00000000043800000bb0e4c40554b49302de0000000003980000000002400000000001580574948302f6000003b0e4c4000000000398000003d152c40000000002400574948302e6000003b0e4c40000000003980554c4b494860554b4ac94860000000004380000000002400000000001580000000001c8000000000440000000000428000000b9d50b0000000004200000009467130000000003c000000000038800000094670b000000000348000000b9d30300000000033000000000031800000000031000000098454b0000000002f000000094650b0000000002d0000000b953030000000002b80000000002280000000001d00000000001b000000000019800000000015000000000eb190000000001080000002c550b0000002c458b0000001ac2c30000001ac4c300000015e50b00000034e71300000079531b0502f2d969560504aad96956000000000158058483016956000003b0e4c40000000003980000000001c80504b2d969560504b48169560000000001c800000000024000000000044000000000043800000000042800000000038800000000031000000098454b0000000002f000000094650b0000000002d0000000b953030000000002b80000000001d00000000001500000002c550b0000002c458b0000002c6b0b0000002c6b1300000015e50b00000019c54b00000079531b0502f2d969560504aad96956000000000158058483016956000003b0e4c40000000003980000000001c80504b2d969560504b48169560000000001c800000000024000000000044000000000043800000000042800000000038800000000031000000098454b0000000002f000000094650b0000000002d0000000b953030000000002b80000000001d000000000015000000000010800000000010000000000eb110000000000f000000007342200000011d2830000000447930000002c650b00000078b1130000001ac4c300000034e713070302f1796e0584ab01796e0000000001580582f2e1796e000003d152c40000000003180504bca9796e05054ca9796e000000000440000000000158000000000240000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000b153830000000002f00000000001d00000000001c80000000001a000000000014000000011d2830000000447930000002c650b00000078b1130000002c6b1300000019c54b070302f1796e0584ab01796e0000000001580582f2e1796e000003d152c40000000003180504bca9796e05054ca9796e000000000440000000000158000000000240000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000b153830000000002f00000000001d00000000001c80000000001a000000000014000000000010800000007342a00000011d2830000002c654b00000019c54b0584bae1796e000003d152c40000000003180504bca9796e000000000158000000b1e54b000000000440000000000438000000b1d383000000000368000000b153830000000002f00000000002400000000001400000000001080000000000f00000000001000000000000e80000000b46120000000b56120000002f441a0000002f541a00000011d2830000001952c300000019c54b0584bae1796e000003d152c40000000003180504bca9796e000000000158000000b1e54b000000000440000000000438000000b1d383000000000368000000b153830000000002f00000000002400000000001400000000001080000000001000000000000f00000000000e80000000000d80000001542c300000004671300000019c2830000002c458b00000019d2830000001ac2c30000001a52c30000001ac4c300000015e50b00000034c793000000cc454c05552492f2de0000000004380554c492e2de0554ac92e2de00000000043800000bb0e4c40554b49302de0000000003980000000002400000000001580574948302f6000003b0e4c4000000000398000003d152c40000000002400574948302e6000003b0e4c40000000003980554c4b494860554b4ac94860000000004380000000002400000000001580000000001c8000000000440000000000428000000b9d50b0000000004200000009467130000000003c000000000038800000094670b000000000348000000b9d30300000000033000000000031800000000031000000098454b0000000002f000000094650b0000000002d0000000b953030000000002b80000000002280000000001d00000000001b00000000001980000000001500000001542c30000002c458b0000001ac2c30000001ac4c300000015e50b00000034e71300000079531b0502f2d969560504aad96956000000000158058483016956000003b0e4c40000000003980000000001c80504b2d969560504b48169560000000001c800000000024000000000044000000000043800000000042800000000038800000000031000000098454b0000000002f000000094650b0000000002d0000000b953030000000002b80000000001d000000000015000000000010000000007342200000011d2830000000447930000002c650b00000078b1130000001ac4c300000034e713070302f1796e0584ab01796e0000000001580582f2e1796e000003d152c40000000003180504bca9796e05054ca9796e000000000440000000000158000000000240000000000438000000d9511b0000000003c8000000b93163000000000398000000000388000000b1d383000000000368000000b153830000000002f00000000001d00000000001c80000000001a00000000001400000000001000000000000e80000000f541a0000000001080000002b56120000000000f00000000b46120000002f441a00000011d28300000078b1130000001ac4c300000071539b0504baf1796e0504bca9796e000000000158000000f9531b000000000440000000000438000000000388000000b1d383000000000368000000b153830000000002f00000000001d000000000014000000027342a00000000010800000011d28300000078b1130000001ac4c300000071539b0504baf1796e0504bca9796e000000000158000000b1e54b000000000440000000000438000000000388000000b1d383000000000368000000b153830000000002f00000000001d000000000014000000011d2830000001952c300000019c54b0584bae1796e000003d152c40000000003180504bca9796e000000000158000000b1e54b000000000440000000000438000000b1d383000000000368000000b153830000000002f00000000002400000000001400000000001080000000000f00000000001000000000000e80000000000d80000000000d0
private theorem chunk_ok_162 :
    (checkStream 429 stream_162 0x493ffffff 0x403bfffff).1 = true := by
  decide +kernel

private def stream_163 : Nat := 0x6b222
private theorem chunk_ok_163 :
    (checkStream 1 stream_163 0x907fffff 0x803fffff).1 = true := by
  decide +kernel

private def stream_164 : Nat := 0x6a222
private theorem chunk_ok_164 :
    (checkStream 1 stream_164 0x107fffff 0x103fffff).1 = true := by
  decide +kernel

private def stream_165 : Nat := 0xb580a0000000722220000000732220000002f522200000007222a00000007322a00000004571300000015c2830000002c454b0000002c650b00000015e2830000001662c300000019d50b00000038c753000000ac458c057d1c8af2de000000000450055cf48aeade055cdc8aeade00000000045000000bd0d4c4055ce48afade0000000003900000000002480000000001d0057c8c7afaf6000003d0d4c4000000000390000003b162c400000000024805748c7afaee000003d0d4c40000000003900554f4e48c7e0554e4dc8c7e0000000004500000000002480000000001d0000000000150000000000458000000b5e50b0000000004280000000004200000009857130000000003d8000000cc6b1300000000038800000098570b000000000360000000b5e303000000000338000000000320000000cc6b0b00000000031000000098550b0000000002e8000000d8d1130000000002d8000000b563030000000002c00000000002300000000001c80000000001580000000001380000000001200000002c454b0000002c650b00000019d50b00000038d71300000075631b0782f2d9715e0584dad9715e0000000001d005847af9715e000003d0d4c40000000003900000000001500584e2d9715e0504e479715e000000000150000000000248000000000458000000000450000000000420000000cc6b13000000000388000000cc6b0b00000000031000000098550b0000000002e8000000d8d1130000000002d8000000b563030000000002c00000000001c80000000001580000000000f800000006b4220000000447530000002c550b00000074b11300000011e28300000038d7130782faf181760584daf981760000000001d00782f2e98176000003b162c40000000003200504ecd98176050534d981760000000004580000000001d00000000002480000000004500000009847530000000003e0000000b531a3000000000390000000cc6b13000000000388000000b1e343000000000350000000b163430000000002d80000000001b80000000001580000000001500000000001280000000000f80000000000e00000000ac6120000002ec41a00000074b11300000011e28300000071635b0584eaf181760504ecd981760000000001d0000000f5631b000000000458000000000450000000cc6b13000000000388000000b1e343000000000350000000b163430000000002d80000000001b80000000001580000000000f80000000000e00000000000d00000002b461200000015c2830000001942c30000001162c300000015e2830000001662c300000019d50b00000075631b055cf48aeade055cf4e48ade0000000002480554f48c7aee0554f4e48c7e000000000248000000000150000000000458000000f1635b000000000450000000b5e50b00000000042800000000042000000098570b000000000360000000b5e303000000000338000000000320000000cc6b0b00000000031000000098550b0000000002e8000000b563030000000002c00000000002300000000001d00000000001c80000000001380000000ec41a0000000000f80000002ac6120000000000e000000030a15b0000001542c300000038a11b00000038a15b0000001562c300000019d50b0554f4ec8c7e0554f4e48c7e000000000458000000d8d713000000000450000000b5e50b00000000042800000000042000000098570b000000000360000000d8d11b000000000350000000b5e30300000000033800000098550b0000000002e8000000b563030000000002c00000000002480000000002300000000001b800000000015000000000013800000026b4220000000000f800000030a15b00000038a15b050cf489815e000000d8d713000000000450000000b5e50b00000000042800000098570b000000000360000000b5e30300000000033800000000023000000000013800000038a11b0000001162c300000078571301051ce981760504ecd98176000000000450000000d8c7530000000004580000000003d8000000b1e343000000000350000000b163430000000002d80000000001d00000000001b8000000e457130000000001200000000000f80000000000e00000000000d00000000000d80000000000c80000000001080000000000f00000000001100000000001000000000000e80000000000c0
private theorem chunk_ok_165 :
    (checkStream 265 stream_165 0xffffff 0x7fffff).1 = true := by
  decide +kernel

private def stream_166 : Nat := 0x2b561200000030a15b0000001542c300000030a19b00000038a15b0000001562c300000030674b00000011d58b0554f4e4948e0554f4e48c7e000000000420000001ad63040554e48b5b3e0000000001e8000000000338055cf48b633e055cf48b4b3e0000000003a8000009ad63040000000001e80554948b635e00000e8467540000000004200554948b5b4e05548c7b5b4e0000000004200000000003a80000000003380000000002c0000000000458000000b5c58b000000000450000000d0d793000000000428000000d057930000000003b0000000b5c38300000000036000000094670b000000000348000000000330000000b543830000000002e8000000000248000000000230000000e46753000000000210000000b9a3030000000001d80000000001b0000000b53303000000000168000000b5a30300000000016000000000015000000000013800000027342200000000010000000030a15b0000001542c300000030a19b00000038a15b0000001562c300000030674b00000011d58b0554f4e4948e0554f4e48c7e000000000420000001ad63040554e48b5b3e0000000001e8000000000338055cf48b633e055cf48b4b3e0000000003a8000009ad63040000000001e80554948b635e00000e8467540000000004200554948b5b4e05548c7b5b4e0000000004200000000003a80000000003380000000002c0000000000458000000f1635b000000000450000000b5e50b000000000428000000b5e5030000000003b0000000b5c38300000000036000000094670b000000000348000000000330000000b543830000000002e8000000000248000000000230000000e46753000000000210000000b9a3030000000001d80000000001b0000000b53303000000000168000000b5a30300000000016000000000015000000000013800000030a15b0000001542c300000038a15b0000001562c300000019d50300000019d50b00000055631b0554f4e48c7e0554e48c7b5e0000000003380554f48c7b4e05548c7b5b4e0000000003380000000002c0000000000458000000f1635b000000000450000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000b543830000000002e8000000000248000000000230000000b53303000000000168000000b5a3030000000001600000000001500000000001380000000001000000000000e800000026b4220000000000f80000002b581200000030a15b00000030a19b00000015630300000030674b055c948b633e000009ad63040000000001e80554948b635e000000000338000000b5e50b000000000428000000b9d50b000000000420000000b5e5030000000003b0000000b9d5030000000003a8000000b5c38300000000036000000094670b0000000003480000000003300000000002c0000000b9a3030000000001d80000000001b0000000b5a30300000000016000000000013800000030a15b00000015630305848b39816e000009ad63040000000001e805048b59816e000000000338000000b5e50b000000000428000000b5e5030000000003b0000000b5c3830000000003600000000002c0000000b5a3030000000001600000000001380000000001000000002b581a00018179716e0000000001000000000000f80000000000e80000000000e00000000000d8
private theorem chunk_ok_166 :
    (checkStream 207 stream_166 0x647ffffff 0xffffff).1 = true := by
  decide +kernel

private def stream_167 : Nat := 0x15c2830000001162c300000030358b00000004579300000015e2830000002c654b00000030654b0000001662c30000001a54c30000001664c300000030675300000030e75300000011d58b000000ac650c055554f302ee000009c8d7040000000003b005535b3b02ee0553533b02ee0000000003b000000000033800000c8c558c0000000002c00554f4e302fe0554e33b02fe000000000338000009ad630405535b4b02fe0553534b02fe0000000003b00000000003380000000002c0000000000248000000000428055cf48aeade055cf482eade000000000428055b5b3aeade055b533aeade0000000003b000000000033800000c8c558c0000000002c0055cf4e2fade055ce33afade000000000338000009ad6304055b5b4afade055b534afade0000000003b00000000003380000000002c00000000002480000000001c800000bd542c4000003d0d4c40554f4e48c7e0554f4e4847e0000000004280554e47b5b3e0554e47b533e0000000003b0000000000338000009ad630405548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000003380000000002c00000000002480000000001c8000000000150000000000458000000b5c58b0000000004500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e800000094650b0000000002d00000000002b80000000002400000000002300000000002180000000001e8000000b933030000000001e00000000001d0000000b53303000000000168000000b5a3030000000001600000000001380000000f441a0000000001000000002b46120000000000e800000015c2830000001942c30000001162c300000015e2830000001662c30000001a54c300000075419b00000075439b00000011d58b055cf48aeade055c8b5aeade000000000338055ce48afade000000000248000003d0d4c40554f4e48c7e0554e48c7b5e00000000033800000000024800000000015000000c8c558c055c8b4afade0554f48c7b4e05548c7b5b4e0000000003380000000001500000000002480000000002c0000000000458000000b5c58b000000000450000000f9435b000000000428000000000420000000f9415b0000000003b00000000003a8000000000390000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e80000000002300000000001d00000000001c8000000b53303000000000168000000b5a30300000000016000000000013800000027342200000000010000000015c2830000001942c30000001162c300000015e2830000001662c30000001a54c300000075419b00000075439b00000011d58b055cf48aeade055c8b5aeade000000000338055ce48afade000000000248000003d0d4c40554f4e48c7e0554e48c7b5e00000000033800000000024800000000015000000c8c558c055c8b4afade0554f48c7b4e05548c7b5b4e0000000003380000000001500000000002480000000002c000000000045800000098d713000000000450000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000000390000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e80000000002300000000001d00000000001c8000000b53303000000000168000000b5a30300000000016000000000013800000015c2830000001942c30000001162c300000015e2830000001662c300000019d50300000019d50b055cf48aeade055c8b5aeade00000000033805748c7afaee000003d0d4c40000000003900000000001500000048c558c00000bd0d4c4055ce48afade0000000003900554f4e48c7e0554e48c7b5e00000000033800000000015000000000045800000bd0d4c4055c8b4afade0000000003900554f48c7b4e05548c7b5b4e0000000003380000000001500000000002c000000000024800000098d713000000000450000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e80000000002300000000001d00000000001c8000000b53303000000000168000000b5a3030000000001600000000001380000000001000000000000e80000000000d80000000ec41a0000000000f80000002ac6120000000000e0
private theorem chunk_ok_167 :
    (checkStream 279 stream_167 0x647ffffff 0x4ffffff).1 = true := by
  decide +kernel

private def stream_168 : Nat := 0xac6120000002b56120000000b46120000002ec41a0000002f441a00018179716e0000000001000000000000f80000000000e80000000000d80000000000e0
private theorem chunk_ok_168 :
    (checkStream 11 stream_168 0x647ffffff 0x2ffffff).1 = true := by
  decide +kernel

private def stream_169 : Nat := 0xb46120000002f441a00000015c2830000001942c300000078b1130000000d630300000015e2830000001662c300000019d50300000019d50b00000038c753055cf48aeade055c8b3aeade00000000033800000c8c558c0000000002c000000bd0d4c4055ce48afade055c8b4afade0000000002c000000000039000000000024805748c7afaee000003d0d4c40000000003900554f4e48c7e0554e48c7b3e000000000338000009ad630405548c7b5b4e0000000003380000000002c000000000024800000000015000000000045800000098d713000000000450000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e80000000002300000000001e80000000001d00000000001c8000000b53303000000000168000000b5a3030000000001600000000001380000001942c300000078b1130000000d630300000038b16300000015e30300000019d50300000019d50b0582ead9797605047ae9797600000000015000000bd0d4c40582fad9797600000000039005047b39797605047b4979760000000002c00000000001500000000002480000000004200000000003a8000000000338000000000320000000cc6b0b000000000310000000b543830000000002e80000000001e80000000001d00000000001c8000000b533030000000001680000000000f800000006b42200018179716e0000000000f80000000000e00000000001000000000000e8
private theorem chunk_ok_169 :
    (checkStream 97 stream_169 0x64fffffff 0x6ffffff).1 = true := by
  decide +kernel

private def stream_170 : Nat := 0x15c2830000002c458b0000000d630300000004579300000015e2830000002c654b00000030654b0000001662c30000001a54c30000001664c300000030675300000030e75300000011d58b000000ac650c055554f302ee000009c8d7040000000003b005535b3b02ee0553533b02ee0000000003b000000000033800000c8c558c0000000002c00554f4e302fe0554e33b02fe000000000338000009ad630405535b4b02fe0553534b02fe0000000003b00000000003380000000002c0000000000248000000000428055cf48aeade055cf482eade000000000428055b5b3aeade055b533aeade0000000003b000000000033800000c8c558c0000000002c0055cf4e2fade055ce33afade000000000338000009ad6304055b5b4afade055b534afade0000000003b00000000003380000000002c00000000002480000000001c800000bd542c4000003d0d4c40554f4e48c7e0554f4e4847e0000000004280554e47b5b3e0554e47b533e0000000003b0000000000338000009ad630405548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000003380000000002c00000000002480000000001c8000000000150000000000458000000b5c58b0000000004500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e800000094650b0000000002d00000000002b80000000002400000000002300000000002180000000001e8000000b933030000000001e00000000001d0000000b53303000000000168000000b5a30300000000016000000000013800000015c2830000002c458b0000000d630300000004579300000015e2830000002c654b00000030654b0000001662c30000002c69530000001664c300000019d50300000019d50b00000038c753000000ac650c055554f302ee000009c8d7040000000003b005535b3b02ee0553533b02ee0000000003b000000000033800000c8c558c0000000002c00554f4e302fe0554e33b02fe000000000338000009ad630405535b4b02fe0553534b02fe0000000003b00000000003380000000002c0000000000248000000000428055cf48aeade055cf482eade000000000428055b5b3aeade055b533aeade0000000003b000000000033800000c8c558c0000000002c0055cf4e2fade055ce33afade000000000338000009ad6304055b5b4afade055b534afade0000000003b00000000003380000000002c00000000002480000000001c800000bd542c4000003d0d4c40554f4e48c7e0554f4e4847e0000000004280554e47b5b3e0554e47b533e0000000003b0000000000338000009ad630405548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000003380000000002c00000000002480000000001c8000000000150000000000458000000b5c58b0000000004500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e800000094650b0000000002d00000000002b80000000002400000000002300000000002180000000001e8000000b933030000000001e00000000001d0000000b53303000000000168000000b5a3030000000001600000000001380000000001000000002b581a0000002c458b0000000d63030000002c654b00000030654b00000038b16300000015e3030000002c695300000039316300000019d50300000015e50300000019d50b00000015e50b0553533b02ee0553534b02ee0000000002c0055c8352eade0000000001c8000003d0d4c40000000001500553533b02fe0553534b02fe0000000002c0055c8352fade0000000001c800000bd542c40554847b533e0554847b534e0000000002c00000000001c80000000001500000000002480000000004280000000004200000000003b00000000003a8000000000398000000000390000000000338000000000320000000cc6b0b000000000310000000b543830000000002e800000094650b0000000002d00000000002b80000000002400000000001e8000000b933030000000001e00000000001d0000000b533030000000001680000000001000000000000f800000007342200000015c2830000002c650b00000078b1130000000d630300000015e2830000001662c300000019d50300000019d50b00000038c753055cf48aeade055c8b3aeade00000000033800000c8c558c0000000002c000000bd0d4c4055ce48afade055c8b4afade0000000002c000000000039000000000024805748c7afaee000003d0d4c40000000003900554f4e48c7e0554e48c7b3e000000000338000009ad630405548c7b5b4e0000000003380000000002c000000000024800000000015000000000045800000098d713000000000450000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000320000000cc6b0b000000000310000000b543830000000002e80000000002300000000001e80000000001d00000000001c8000000b53303000000000168000000b5a3030000000001600000000001380000002c650b00000078b1130000000d630300000038b16300000015e30300000019d50300000019d50b0582ead9797605047ae9797600000000015000000bd0d4c40582fad9797600000000039005047b39797605047b4979760000000002c00000000001500000000002480000000004200000000003a8000000000338000000000320000000cc6b0b000000000310000000b543830000000002e80000000001e80000000001d00000000001c8000000b533030000000001680000000000f80000000001000000000000e80000002b581200000006b4220000002b581a00018179716e0000000001000000000000f80000000000e80000000000e0
private theorem chunk_ok_170 :
    (checkStream 367 stream_170 0x64fffffff 0xeffffff).1 = true := by
  decide +kernel

private def stream_171 : Nat := 0x7422a
private theorem chunk_ok_171 :
    (checkStream 1 stream_171 0x641ffffff 0x400ffffff).1 = true := by
  decide +kernel

private def stream_172 : Nat := 0x7322a
private theorem chunk_ok_172 :
    (checkStream 1 stream_172 0x241ffffff 0x200ffffff).1 = true := by
  decide +kernel

private def stream_173 : Nat := 0x7222a
private theorem chunk_ok_173 :
    (checkStream 1 stream_173 0x41ffffff 0x40ffffff).1 = true := by
  decide +kernel

private def stream_174 : Nat := 0x30a15b00000030a19b0000001942c300000034a19b0000001952c300000030578b00000011e54b0554c4b4948e0554c4b49486000000000428000001cd53040554b4936336000000000170000000000330055cc4935b36055cc49353360000000003b0000009cd53040000000001700554948b635e00000e8457940000000004280554948b63560554948363560000000004280000000003b00000000003300000000002b8000000000440000000b9c54b000000000438000000d0e753000000000420000000d067530000000003a800000098570b000000000360000000b9c343000000000348000000000338000000b943430000000002d0000000000240000000000228000000e45793000000000218000000b933030000000001e0000000b9a3030000000001d80000000001c80000000001b0000000b5a30300000000016000000000013800000027342a00000000010800000030a15b00000030a19b00000034a19b00000030578b0554c4948b5e0554948b635e000000000330000000b9c54b000000000438000000f9435b000000000428000000d0e753000000000420000000f9415b0000000003b0000000d067530000000003a800000098570b000000000360000000b9c343000000000348000000000338000000000228000000b9a3030000000001d80000000001b0000000b5a30300000000016000000000013800000030a15b0000001542c300000030a19b00000078c15300000030674b00000078c15b0554948b635e00000e8467540000000004200554948b5b4e05548c7b5b4e0000000004200000000003a8000000d0d793000000000428000000d057930000000003b0000000b5c38300000000036000000094670b000000000348000000000338000000000330000000b543830000000002e80000000002c0000000e46753000000000210000000b9a3030000000001d80000000001b0000000b53303000000000168000000b5a3030000000001600000000001500000000001380000000001080000000000f00000002734220000000001000000000b58120000002f542200000030a15b00000030a19b00000034a19b00000030578b0554c4948b5e0554948b635e000000000330000000b9c54b000000000438000000b5e50b000000000428000000d0e753000000000420000000b5e5030000000003b0000000d067530000000003a800000098570b000000000360000000b9c343000000000348000000000338000000000228000000b9a3030000000001d80000000001b0000000b5a30300000000016000000000013800000030a15b0000001542c300000030a19b00000078c15300000030674b00000078c15b0554948b635e00000e8467540000000004200554948b5b4e05548c7b5b4e0000000004200000000003a8000000b5e50b000000000428000000b5e5030000000003b0000000b5c38300000000036000000094670b000000000348000000000338000000000330000000b543830000000002e80000000002c0000000e46753000000000210000000b9a3030000000001d80000000001b0000000b53303000000000168000000b5a303000000000160000000000150000000000138000000000108000000006b1900000030a15b0000001542c300000078c15300000078c15b00000019d50300000019d50b05548c7b5b4e000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000338000000b543830000000002e80000000002c0000000b53303000000000168000000b5a3030000000001600000000001500000000001380000000001080000000001000000000001100000000000f00000000000e800000026b4220000000000f800000030a15b00000030a19b0000001942c300000034a19b0000001952c300000030578b00000011e54b0554c4b4948e0554c4b49486000000000428000001cd53040554b4936336000000000170000000000330055cc4935b36055cc49353360000000003b0000009cd53040000000001700554948b635e00000e8457940000000004280554948b63560554948363560000000004280000000003b00000000003300000000002b8000000000440000000f1539b000000000438000000b9d50b000000000420000000b9d5030000000003a800000098570b000000000360000000b9c343000000000348000000000338000000b943430000000002d0000000000240000000000228000000e45793000000000218000000b933030000000001e0000000b9a3030000000001d80000000001c80000000001b0000000b5a30300000000016000000000013800000030a19b0000001942c300000034a19b0000001952c300000015e50300000015e50b00000059531b0554c4b494860554b49483660000000003300554c49483560554948363560000000003300000000002b8000000000440000000f1539b000000000438000000000428000000b9d50b0000000004200000000003b0000000b9d5030000000003a8000000b9c343000000000348000000b943430000000002d0000000000240000000000228000000b933030000000001e0000000b9a3030000000001d80000000001c80000000001b00000000000f800000027342a0000000001080000002734220000000001000000002b58120000000000f000000030a15b00000030a19b00000019530300000030578b055c948b5b36000009cd53040000000001700554948b635e000000000330000000b5e50b000000000428000000b9d50b000000000420000000b5e5030000000003b0000000b9d5030000000003a800000098570b000000000360000000b9c3430000000003480000000003380000000002b8000000b9a3030000000001d80000000001b0000000b5a30300000000016000000000013800000030a15b00000030a19b00000030674b00000078c15b0554948b635e000000b5e50b000000000428000000b9d50b000000000420000000b5e5030000000003b0000000b9d5030000000003a8000000b5c38300000000036000000094670b000000000348000000000338000000000330000000b9a3030000000001d80000000001b0000000b5a3030000000001600000000001380000000001080000000b581a00000030a15b00000078c15b05048b59816e000000b5e50b000000000428000000b5e5030000000003b0000000b5c383000000000360000000000338000000b5a30300000000016000000000013800000000010800000000010000000030a19b000000195303058493317976000009cd5304000000000170050493617976000000000330000000b9d50b000000000420000000b9d5030000000003a8000000b9c3430000000003480000000002b8000000b9a3030000000001d80000000001b00000002b581a00000000010800018179716e0000000001000000000000f80000000000e80000000000e0
private theorem chunk_ok_174 :
    (checkStream 421 stream_174 0xfffffff 0x1ffffff).1 = true := by
  decide +kernel

private def stream_175 : Nat := 0x1542c30000001152c300000019c28300000019d2830000001ac2c30000001a52c30000001664c300000079415b00000079435b00000011e54b0554c492e2de05549362e2de0000000003300554b49302de000000000240000003b0e4c40554c4b494860554b49483660000000003300000000002400000000001c800000c8c654c0554935302de0554c49483560554948363560000000003300000000001c80000000002400000000002b8000000000440000000b9c54b000000000438000000000428000000f5439b0000000004200000000003b0000000f5419b0000000003a8000000000398000000b9c343000000000348000000000318000000000310000000b943430000000002d0000000000228000000b933030000000001e0000000b9a3030000000001d80000000001b000000000015800000000015000000026b4220000000000f80000001542c30000001152c300000019c28300000019d2830000001ac2c30000001a52c30000001664c300000079415b00000079435b00000011e54b0554c492e2de05549362e2de0000000003300554b49302de000000000240000003b0e4c40554c4b494860554b49483660000000003300000000002400000000001c800000c8c654c0554935302de0554c49483560554948363560000000003300000000001c80000000002400000000002b800000000044000000094e713000000000438000000000428000000b9d50b0000000004200000000003b0000000b9d5030000000003a8000000000398000000b9c343000000000348000000000318000000000310000000b943430000000002d0000000000228000000b933030000000001e0000000b9a3030000000001d80000000001b00000000001580000000001500000001542c30000001152c300000019c28300000019d2830000001ac2c30000001a52c300000015e50300000015e50b0554c492e2de05549362e2de0000000003300574948302e6000003b0e4c40000000003980000000001c80000048c654c00000bb0e4c40554b49302de0000000003980554c4b494860554b49483660000000003300000000001c800000000044000000bb0e4c40554935302de0000000003980554c49483560554948363560000000003300000000001c80000000002b800000000024000000094e713000000000438000000000428000000b9d50b0000000004200000000003b0000000b9d5030000000003a8000000b9c343000000000348000000000318000000000310000000b943430000000002d0000000000228000000b933030000000001e0000000b9a3030000000001d80000000001b00000000001580000000001500000000000f80000000000e00000000f541a0000000001080000000f441a0000000001000000002b56120000000000f00000002b46120000000000e8
private theorem chunk_ok_175 :
    (checkStream 173 stream_175 0xfffffff 0x9ffffff).1 = true := by
  decide +kernel

private def stream_176 : Nat := 0x1152c300000030354b00000019c28300000004675300000019d2830000002c558b00000030558b0000001ac2c30000001a52c30000001a54c30000001664c300000030579300000030d79300000011e54b000000cc550c05553cc2fae6000009a8e7040000000003a805536332fae605534b32fae60000000003a800000000033000000c8c654c0000000002b80554c4b302fe0554b33302fe000000000330000009cd53040553635302fe0553534b02fe0000000003a80000000003300000000002b8000000000240000000000420000003d542c40000000001c80554c492e2de0554c47ae2de00000000042005536332e2de05534b32e2de0000000003a800000000033000000c8c654c0000000002b80554c4b302de0554b33302de000000000330000009cd53040553635302de0553534b02de0000000003a80000000003300000000002b8000000000240000003b0e4c40554c4b494860554c4b4847e0000000004200554b48363360554b4834b360000000003a8000000000330000009cd53040554948363560554847b63560000000004200000068467540554847b534e0000000004200000000003a80000000003300000000002b80000000002400000000001c8000000000150000000000440000000b9c54b0000000004380000000004280000000003b0000000000398000000000390000000b9c34300000000034800000000031800000000031000000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000000228000000000210000000b933030000000001e0000000b9a3030000000001d80000000001b0000000000170000000b533030000000001680000000001580000001152c300000030354b0000002c558b00000030558b0000001a52c300000030674b0000001a54c30000001664c300000030675300000079415b00000030e75300000079435b00000011e54b05534b32fae600000c8c654c0000000002b805534b3302fe0553534b02fe0000000002b8000000000240055c834afade000003d542c40000000003100000000001c800000bd542c405547b4ae2de05547b4b02de0000000002400000000003100554847b4b360554847b534e0000000002b80000000001c80000000001500000000004400000000004280000000004200000000003b00000000003a800000000039800000000039000000000033000000000031800000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b5330300000000016800000000015800000000010800000007342a00000015c2830000000457930000002c654b00000078b15300000030654b00000078c15300000078c15b0000001a54c30000001664c300000030675300000030e75305535b4b02fe0553534b02fe0000000003b0055b5b4afade055b534afade0000000003b0000003d542c40000000003100000000001c800000bd542c405547b4b02de00000000031005548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000001c80000000001500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000338000000b543830000000002e800000094650b0000000002d00000000002c00000000002b8000000000248000000000240000000000218000000b933030000000001e0000000b53303000000000168000000b5a3030000000001600000000001380000000001080000000000f00000000f441a0000000001000000002b46120000000000e80000000b56120000002f541a00000015c28300000078b15300000078c15300000078c15b0000001a54c300000075419b00000075439b05548b5b4afe05548c7b5b4e000000000150000000f9435b000000000428000000000420000000f9415b0000000003b00000000003a8000000000390000000b5c383000000000360000000000338000000b543830000000002e80000000002c0000000000248000000b53303000000000168000000b5a30300000000016000000000013800000027342200000000010000000015c28300000078b15300000078c15300000078c15b0000001a54c300000075419b00000075439b05548b5b4afe05548c7b5b4e000000000150000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000000390000000b5c383000000000360000000000338000000b543830000000002e80000000002c0000000000248000000b53303000000000168000000b5a30300000000016000000000013800000015c2830000001942c300000078c15300000078c15b00000019d50300000019d50b055c8b5b4ade000003d542c400000000031005548c7b5b4e000000000150000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000338000000b543830000000002e80000000002c00000000001c8000000b53303000000000168000000b5a3030000000001600000000001380000000001000000000000e80000000001080000000000f00000000000d80000000ec41a0000000000f80000002ac6120000000000e0
private theorem chunk_ok_176 :
    (checkStream 323 stream_176 0x7ffffff 0x5ffffff).1 = true := by
  decide +kernel

private def stream_177 : Nat := 0xac6120000002ec41a0000001542c300000074b1130000000d530300000019c28300000019d2830000001ac2c30000001a52c300000015e50300000015e50b00000034c7930554c492e2de05549332e2de00000000033000000c8c654c0000000002b800000bb0e4c40554b49302de0554935302de0000000002b80000000003980000000002400574948302e6000003b0e4c40000000003980554c4b494860554b4948336000000000330000009cd53040554948363560000000003300000000002b80000000002400000000001c800000000044000000094e713000000000438000000000428000000b9d50b0000000004200000000003b0000000b9d5030000000003a8000000b9c343000000000348000000000318000000000310000000b943430000000002d0000000000228000000b933030000000001e0000000b9a3030000000001d80000000001b00000000001700000000001580000000001500000001542c300000074b1130000000d53030000001ac2c300000034b1a300000019d30300000015e50300000015e50b0502e2d9816e050482e1816e0000000001c800000bb0e4c4050302d9816e00000000039805048331816e05048351816e0000000002b80000000001c80000000002400000000004280000000003b0000000000330000000000318000000000310000000b943430000000002d0000000b933030000000001e000000000017000000000015800000000015000000000010000000007342200018179716e0000000001000000000000e80000000f541a0000000001080000002b56120000000000f00000000b46120000002f441a00018179716e0000000001000000000000e80000000000d80000000000f80000000000e0
private theorem chunk_ok_177 :
    (checkStream 107 stream_177 0x7ffffff 0x3ffffff).1 = true := by
  decide +kernel

private def stream_178 : Nat := 0xb46120000000b56120000002f441a0000002f541a00000015c2830000001942c300000078c15300000078c15b00000019d50300000019d50b055c8b5b4ade000003d542c400000000031005548c7b5b4e000000000150000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000338000000b543830000000002e80000000002c00000000001c8000000b53303000000000168000000b5a3030000000001600000000001380000001942c300000078c15300000019d50300000019d50b05834ad97976000003d542c400000000031005047b4979760000000001500000000004200000000003a8000000b543830000000002e80000000002c00000000001c8000000b533030000000001680000000000f800000006b42200018179716e0000000000f80000000000e00000000001080000000001000000000000f00000000000e8
private theorem chunk_ok_178 :
    (checkStream 59 stream_178 0xfffffff 0x7ffffff).1 = true := by
  decide +kernel

private def stream_179 : Nat := 0x6b4220000002c550b00000074b1130000000d530300000019c28300000019d2830000001ac2c30000001a52c300000015e50300000015e50b00000034c7930554c492e2de05549332e2de00000000033000000c8c654c0000000002b800000bb0e4c40554b49302de0554935302de0000000002b80000000003980000000002400574948302e6000003b0e4c40000000003980554c4b494860554b4948336000000000330000009cd53040554948363560000000003300000000002b80000000002400000000001c800000000044000000094e713000000000438000000000428000000b9d50b0000000004200000000003b0000000b9d5030000000003a8000000b9c343000000000348000000000318000000000310000000b943430000000002d0000000000228000000b933030000000001e0000000b9a3030000000001d80000000001b000000000017000000000015800000000015000000000eb190000000001080000002c550b00000074b1130000000d53030000002c6b0b00000034b1a300000019d30300000015e50300000015e50b0502e2d9816e050482e1816e0000000001c800000bb0e4c4050302d9816e00000000039805048331816e05048351816e0000000002b80000000001c80000000002400000000004280000000003b0000000000330000000000318000000000310000000b943430000000002d0000000b933030000000001e00000000001700000000001580000000001500000000001000000000f54220000000001100000002b58120000000000f000000007342200018179716e0000000001000000000000e80000000000f8
private theorem chunk_ok_179 :
    (checkStream 101 stream_179 0x1fffffff 0xfffffff).1 = true := by
  decide +kernel

private def stream_180 : Nat := 0xb581200000007342200000007342a00000015c2830000002c650b00000078c15300000078c15b00000019d50300000019d50b055c8b5b4ade000003d542c400000000031005548c7b5b4e000000000150000000b5e50b000000000428000000000420000000b5e5030000000003b00000000003a8000000b5c383000000000360000000000338000000b543830000000002e80000000002c00000000001c8000000b53303000000000168000000b5a3030000000001600000000001380000002c650b00000078c15300000019d50300000019d50b05834ad97976000003d542c400000000031005047b4979760000000001500000000004200000000003a8000000b543830000000002e80000000002c00000000001c8000000b533030000000001680000000000f80000000001080000000001000000000000f0
private theorem chunk_ok_180 :
    (checkStream 53 stream_180 0x3fffffff 0x1fffffff).1 = true := by
  decide +kernel

private def stream_181 : Nat := 0x7342a00000007442a00000015c2830000000457930000002c654b00000078b15300000030654b00000078c15300000078c15b0000001a54c30000001664c300000030675300000030e75305535b4b02fe0553534b02fe0000000003b0055b5b4afade055b534afade0000000003b0000003d542c40000000003100000000001c800000bd542c405547b4b02de00000000031005548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000001c80000000001500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000338000000b543830000000002e800000094650b0000000002d00000000002c00000000002b8000000000248000000000240000000000218000000b933030000000001e0000000b53303000000000168000000b5a30300000000016000000000013800000015c2830000000457930000002c654b00000078b15300000030654b00000078c15300000078c15b0000002c69530000001664c300000019d50300000019d50b05535b4b02fe0553534b02fe0000000003b0055b5b4afade055b534afade0000000003b0000003d542c40000000003100000000001c800000bd542c405547b4b02de00000000031005548c7b5b4e0554847b5b4e0000000004280000068457940554847b534e0000000004280000000003b00000000001c80000000001500000000004200000000003a8000000000398000000000390000000b5c383000000000360000000000338000000b543830000000002e800000094650b0000000002d00000000002c00000000002b8000000000248000000000240000000000218000000b933030000000001e0000000b53303000000000168000000b5a3030000000001600000000001380000000001000000002b581a0000002c654b00000078b15300000030654b00000078c1530000002c695300000039316300000019d50300000015e50300000019d50b00000015e50b0553534b02fe055483534afe0000000001c805547b534b060554847b534e0000000001c80000000001500000000004280000000004200000000003b00000000003a8000000000398000000000390000000b543830000000002e800000094650b0000000002d00000000002c00000000002b8000000000248000000000240000000b933030000000001e0000000b533030000000001680000000001000000000000f8000000000110000000000108
private theorem chunk_ok_181 :
    (checkStream 153 stream_181 0x7fffffff 0x3fffffff).1 = true := by
  decide +kernel

private def stream_182 : Nat := 0x2c454b0000000d530300000019c28300000004675300000019d2830000002c558b00000030558b0000001ac2c30000001a52c30000001a54c30000001664c300000030579300000030d79300000011e54b000000cc550c05553cc2fae6000009a8e7040000000003a805536332fae605534b32fae60000000003a800000000033000000c8c654c0000000002b80554c4b302fe0554b33302fe000000000330000009cd53040553635302fe0553534b02fe0000000003a80000000003300000000002b8000000000240000000000420000003d542c40000000001c80554c492e2de0554c47ae2de00000000042005536332e2de05534b32e2de0000000003a800000000033000000c8c654c0000000002b80554c4b302de0554b33302de000000000330000009cd53040553635302de0553534b02de0000000003a80000000003300000000002b8000000000240000003b0e4c40554c4b494860554c4b4847e0000000004200554b48363360554b4834b360000000003a8000000000330000009cd53040554948363560554847b63560000000004200000068467540554847b534e0000000004200000000003a80000000003300000000002b80000000002400000000001c8000000000150000000000440000000b9c54b0000000004380000000004280000000003b0000000000398000000000390000000b9c34300000000034800000000031800000000031000000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000000228000000000210000000b933030000000001e0000000b9a3030000000001d80000000001b0000000000170000000b533030000000001680000000001580000002c454b0000000d53030000002c558b00000030558b0000001a52c300000030674b0000001a54c30000001664c300000030675300000079415b00000030e75300000079435b00000011e54b05534b32fae600000c8c654c0000000002b805534b3302fe0553534b02fe0000000002b8000000000240055c834afade000003d542c40000000003100000000001c800000bd542c405547b4ae2de05547b4b02de0000000002400000000003100554847b4b360554847b534e0000000002b80000000001c80000000001500000000004400000000004280000000004200000000003b00000000003a800000000039800000000039000000000033000000000031800000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b533030000000001680000000001580000000001080000002f56220000002c454b0000000d53030000002c558b00000030558b0000002c694b00000019d3030000002c69530000001664c300000019d50300000079415b00000019d50b00000079435b00000011e54b05534b32fae600000c8c654c0000000002b805534b3302fe0553534b02fe0000000002b8000000000240055c834afade000003d542c40000000003100000000001c800000bd542c405547b4ae2de05547b4b02de0000000002400000000003100554847b4b360554847b534e0000000002b80000000001c80000000001500000000004400000000004280000000004200000000003b00000000003a800000000039800000000039000000000033000000000031800000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b533030000000001680000000001580000000001100000000001000000002c454b0000000d530300000019c28300000004675300000019d2830000002c558b00000030558b0000001ac2c30000001a52c30000001a54c30000002c599300000015e50300000015e50b00000034c793000000cc550c05553cc2fae6000009a8e7040000000003a805536332fae605534b32fae60000000003a800000000033000000c8c654c0000000002b80554c4b302fe0554b33302fe000000000330000009cd53040553635302fe0553534b02fe0000000003a80000000003300000000002b8000000000240000000000420000003d542c40000000001c80554c492e2de0554c47ae2de00000000042005536332e2de05534b32e2de0000000003a800000000033000000c8c654c0000000002b80554c4b302de0554b33302de000000000330000009cd53040553635302de0553534b02de0000000003a80000000003300000000002b8000000000240000003b0e4c40554c4b494860554c4b4847e0000000004200554b48363360554b4834b360000000003a8000000000330000009cd53040554948363560554847b63560000000004200000068467540554847b534e0000000004200000000003a80000000003300000000002b80000000002400000000001c8000000000150000000000440000000b9c54b0000000004380000000004280000000003b0000000000398000000000390000000b9c34300000000034800000000031800000000031000000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000000228000000000210000000b933030000000001e0000000b9a3030000000001d80000000001b0000000000170000000b533030000000001680000000001580000000f56220000000001100000002b581a0000000001080000002c454b0000000d53030000002c558b00000030558b0000002c6b0b00000034b1a300000019d3030000003531a30000002c599300000019d50300000015e50300000019d50b00000015e50b05534b32fae60553534afae60000000002b805547b4ae2de000000000150000003b0e4c40000000001c805534b3302fe0553534b02fe0000000002b8000003d542c40000000001c805547b4b02de0554847b4b360554847b534e0000000002b80000000001c80000000001500000000002400000000004280000000004200000000003b00000000003a800000000039800000000039000000000033000000000031800000000031000000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b533030000000001680000000001580000002c454b0000000d53030000002c558b00000030558b0000002c694b00000019d3030000002c695300000019d50300000015e50300000019d50b00000015e50b05534b32fae60553534afae60000000002b800000bd542c405547b4ae2de00000000031000000000015000000bb0e4c405534b3302fe0553534b02fe0000000002b800000bd542c405547b4b02de000000000310000000000150000000000398000000000240055c834afade000003d542c40000000003100554847b4b360554847b534e0000000002b80000000001500000000001c80000000004280000000004200000000003b00000000003a800000000039000000000033000000000031800000098550b0000000002e8000000b943430000000002d00000000002c0000000000248000000b933030000000001e0000000000170000000b533030000000001680000000001580000000001100000000001000000000000f8
private theorem chunk_ok_182 :
    (checkStream 439 stream_182 0x7fffffff 0x7fffffff).1 = true := by
  decide +kernel

private theorem top_ok :
    (checkTop 365 0x5b70000000005af0000000000f00000000005a70000000000e800000000059f0000000000e00000000005970000000000d800000000058f0000000000d000000000058700000000057f0000000005770000000000d80000000000d00000000000c800000000056f00000000056700000000055f00000000055700000000054f0000000000d80000000005470000000000d000000000053f0000000005370000000000d00000000000c80000000001100000000001080000000000f00000000000c000000000052f0000000000b800000000052700000000051f00000000051700000000050f0000000000c80000000005070000000001100000000004ff0000000000c00000000004f70000000004ef0000000004e70000000004df0000000000c80000000004d70000000001100000000004cf0000000000c00000000001000000000000e80000000000b80000000000f80000000000e00000000000b00000000004c70000000000a80000000004bf0000000000a00000000004b70000000004af0000000004a70000000000c000000000049f0000000001000000000004970000000000b800000000048f0000000000a80000000004870000000000f800000000047f0000000000b000000000047700000000046f00000000046700000000045f0000000004570000000000b800000000044f0000000000f80000000004470000000000b00000000000d80000000000a80000000000d00000000000a00000000000c800000000009800000000043f00000000043700000000042f00000000042700000000041f00000000041700000000040f0000000004070000000000980000000000f00000000000e80000000000d80000000000c00000000000b80000000000a80000000000900000000003ff0000000003f70000000003ef0000000003e70000000003df0000000003d70000000000900000000000e00000000000d00000000000b00000000000a00000000000880000000003cf0000000003c70000000003bf0000000003b70000000000a00000000003af0000000001000000000003a70000000000e800000000039f0000000000b800000000039700000000009000000000038f0000000000f80000000003870000000000e000000000037f0000000000b000000000037700000000036f00000000036700000000035f00000000035700000000034f00000000034700000000033f0000000000b80000000000b00000000000d80000000000a80000000000900000000000d00000000000a00000000000880000000000c800000000009800000000008000000000033700000000032f0000000000f00000000003270000000000e800000000031f0000000000e00000000003170000000000c000000000030f0000000000b80000000003070000000002ff0000000002f70000000002ef0000000000b80000000000f80000000000e00000000000b00000000002e70000000000d80000000002df0000000000a80000000002d70000000000900000000002cf0000000000d00000000002c70000000000a00000000002bf0000000002b70000000002af0000000002a700000000029f00000000029700000000028f00000000028700000000027f0000000000a00000000001000000000000e80000000000b80000000000900000000000f80000000000e00000000000b00000000000880000000002770000000000c800000000026f00000000009800000000026700000000025f0000000000c00000000002570000000000c800000000024f0000000000980000000002470000000000e800000000023f0000000000d80000000002370000000000b800000000022f0000000000a800000000022700000000021f00000000021700000000020f0000000002070000000001ff0000000000980000000001100000000001080000000000f00000000000c00000000000900000000001f70000000000e00000000001ef0000000000d00000000001e70000000000b00000000001df0000000000a00000000001d70000000001cf0000000000a00000000001c70000000000c80000000001bf0000000000980000000001b70000000000f00000000001af0000000000e80000000001a70000000000d800000000019f0000000000c00000000001970000000000b800000000018f0000000000a800000000018700000000017f0000000000f80000000001770000000000f000000000016f0000000000c00000000001670000000000e800000000015f0000000000b80000000001570000000000e000000000014f00000000014700000000013f0000000000b80000000000f80000000000b00000000001370000000000d800000000012f00000000012700000000011f00000000011700000000010f0000000001070000000000b00000000001080000000001000000000000c00000000000b80000000000a80000000000ff0000000000d00000000000f70000000000ef0000000000e70000000000df0000000000a80000000000f80000000000b00000000000a00000000000d70000000000c80000000000cf0000000000c70000000000c00000000000bf0000000000e80000000000b70000000001000000000000af0000000000d80000000000a70000000000b800000000009f0000000000a80000000000970000000000e000000000008f0000000000f80000000000870000000000d000000000007f0000000000b000000000007700000000006f0000000000670000000000c000000000005f0000000001000000000000570000000000e800000000004f00000000004700000000003f0000000000370000000000c80000000001100000000000c00000000000b800000000002f0000000000f80000000000270000000000e000000000001f00000000001700000000000f0000000000070000000000c80000000000c00000000000b80000000000b00000000000a80000000000a0000000000098000000000090000000000088000000000080000000000078 0x7fff 0x7fff).1 = true := by
  decide +kernel

private theorem all_chunks_sound :
    ∀ idx < 183, ∀ {q : Fin 7 → ℚ × ℚ}, regular q →
      agrees q (chunkMeta idx).1 (chunkMeta idx).2 →
      4 ≤ Set.ncard (covers (turns q) (sides q)) := by
  intro idx hbound q hreg hag
  by_cases hlt_91 : idx < 91
  · by_cases hlt_45 : idx < 45
    · by_cases hlt_22 : idx < 22
      · by_cases hlt_11 : idx < 11
        · by_cases hlt_5 : idx < 5
          · by_cases hlt_2 : idx < 2
            · by_cases hlt_1 : idx < 1
              · have hidx : idx = 0 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_0 hag
              · have hidx : idx = 1 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_1 hag
            · by_cases hlt_3 : idx < 3
              · have hidx : idx = 2 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_2 hag
              · by_cases hlt_4 : idx < 4
                · have hidx : idx = 3 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_3 hag
                · have hidx : idx = 4 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_4 hag
          · by_cases hlt_8 : idx < 8
            · by_cases hlt_6 : idx < 6
              · have hidx : idx = 5 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_5 hag
              · by_cases hlt_7 : idx < 7
                · have hidx : idx = 6 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_6 hag
                · have hidx : idx = 7 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_7 hag
            · by_cases hlt_9 : idx < 9
              · have hidx : idx = 8 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_8 hag
              · by_cases hlt_10 : idx < 10
                · have hidx : idx = 9 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_9 hag
                · have hidx : idx = 10 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_10 hag
        · by_cases hlt_16 : idx < 16
          · by_cases hlt_13 : idx < 13
            · by_cases hlt_12 : idx < 12
              · have hidx : idx = 11 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_11 hag
              · have hidx : idx = 12 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_12 hag
            · by_cases hlt_14 : idx < 14
              · have hidx : idx = 13 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_13 hag
              · by_cases hlt_15 : idx < 15
                · have hidx : idx = 14 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_14 hag
                · have hidx : idx = 15 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_15 hag
          · by_cases hlt_19 : idx < 19
            · by_cases hlt_17 : idx < 17
              · have hidx : idx = 16 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_16 hag
              · by_cases hlt_18 : idx < 18
                · have hidx : idx = 17 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_17 hag
                · have hidx : idx = 18 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_18 hag
            · by_cases hlt_20 : idx < 20
              · have hidx : idx = 19 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_19 hag
              · by_cases hlt_21 : idx < 21
                · have hidx : idx = 20 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_20 hag
                · have hidx : idx = 21 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_21 hag
      · by_cases hlt_33 : idx < 33
        · by_cases hlt_27 : idx < 27
          · by_cases hlt_24 : idx < 24
            · by_cases hlt_23 : idx < 23
              · have hidx : idx = 22 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_22 hag
              · have hidx : idx = 23 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_23 hag
            · by_cases hlt_25 : idx < 25
              · have hidx : idx = 24 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_24 hag
              · by_cases hlt_26 : idx < 26
                · have hidx : idx = 25 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_25 hag
                · have hidx : idx = 26 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_26 hag
          · by_cases hlt_30 : idx < 30
            · by_cases hlt_28 : idx < 28
              · have hidx : idx = 27 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_27 hag
              · by_cases hlt_29 : idx < 29
                · have hidx : idx = 28 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_28 hag
                · have hidx : idx = 29 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_29 hag
            · by_cases hlt_31 : idx < 31
              · have hidx : idx = 30 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_30 hag
              · by_cases hlt_32 : idx < 32
                · have hidx : idx = 31 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_31 hag
                · have hidx : idx = 32 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_32 hag
        · by_cases hlt_39 : idx < 39
          · by_cases hlt_36 : idx < 36
            · by_cases hlt_34 : idx < 34
              · have hidx : idx = 33 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_33 hag
              · by_cases hlt_35 : idx < 35
                · have hidx : idx = 34 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_34 hag
                · have hidx : idx = 35 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_35 hag
            · by_cases hlt_37 : idx < 37
              · have hidx : idx = 36 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_36 hag
              · by_cases hlt_38 : idx < 38
                · have hidx : idx = 37 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_37 hag
                · have hidx : idx = 38 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_38 hag
          · by_cases hlt_42 : idx < 42
            · by_cases hlt_40 : idx < 40
              · have hidx : idx = 39 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_39 hag
              · by_cases hlt_41 : idx < 41
                · have hidx : idx = 40 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_40 hag
                · have hidx : idx = 41 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_41 hag
            · by_cases hlt_43 : idx < 43
              · have hidx : idx = 42 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_42 hag
              · by_cases hlt_44 : idx < 44
                · have hidx : idx = 43 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_43 hag
                · have hidx : idx = 44 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_44 hag
    · by_cases hlt_68 : idx < 68
      · by_cases hlt_56 : idx < 56
        · by_cases hlt_50 : idx < 50
          · by_cases hlt_47 : idx < 47
            · by_cases hlt_46 : idx < 46
              · have hidx : idx = 45 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_45 hag
              · have hidx : idx = 46 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_46 hag
            · by_cases hlt_48 : idx < 48
              · have hidx : idx = 47 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_47 hag
              · by_cases hlt_49 : idx < 49
                · have hidx : idx = 48 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_48 hag
                · have hidx : idx = 49 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_49 hag
          · by_cases hlt_53 : idx < 53
            · by_cases hlt_51 : idx < 51
              · have hidx : idx = 50 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_50 hag
              · by_cases hlt_52 : idx < 52
                · have hidx : idx = 51 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_51 hag
                · have hidx : idx = 52 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_52 hag
            · by_cases hlt_54 : idx < 54
              · have hidx : idx = 53 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_53 hag
              · by_cases hlt_55 : idx < 55
                · have hidx : idx = 54 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_54 hag
                · have hidx : idx = 55 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_55 hag
        · by_cases hlt_62 : idx < 62
          · by_cases hlt_59 : idx < 59
            · by_cases hlt_57 : idx < 57
              · have hidx : idx = 56 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_56 hag
              · by_cases hlt_58 : idx < 58
                · have hidx : idx = 57 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_57 hag
                · have hidx : idx = 58 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_58 hag
            · by_cases hlt_60 : idx < 60
              · have hidx : idx = 59 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_59 hag
              · by_cases hlt_61 : idx < 61
                · have hidx : idx = 60 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_60 hag
                · have hidx : idx = 61 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_61 hag
          · by_cases hlt_65 : idx < 65
            · by_cases hlt_63 : idx < 63
              · have hidx : idx = 62 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_62 hag
              · by_cases hlt_64 : idx < 64
                · have hidx : idx = 63 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_63 hag
                · have hidx : idx = 64 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_64 hag
            · by_cases hlt_66 : idx < 66
              · have hidx : idx = 65 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_65 hag
              · by_cases hlt_67 : idx < 67
                · have hidx : idx = 66 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_66 hag
                · have hidx : idx = 67 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_67 hag
      · by_cases hlt_79 : idx < 79
        · by_cases hlt_73 : idx < 73
          · by_cases hlt_70 : idx < 70
            · by_cases hlt_69 : idx < 69
              · have hidx : idx = 68 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_68 hag
              · have hidx : idx = 69 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_69 hag
            · by_cases hlt_71 : idx < 71
              · have hidx : idx = 70 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_70 hag
              · by_cases hlt_72 : idx < 72
                · have hidx : idx = 71 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_71 hag
                · have hidx : idx = 72 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_72 hag
          · by_cases hlt_76 : idx < 76
            · by_cases hlt_74 : idx < 74
              · have hidx : idx = 73 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_73 hag
              · by_cases hlt_75 : idx < 75
                · have hidx : idx = 74 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_74 hag
                · have hidx : idx = 75 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_75 hag
            · by_cases hlt_77 : idx < 77
              · have hidx : idx = 76 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_76 hag
              · by_cases hlt_78 : idx < 78
                · have hidx : idx = 77 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_77 hag
                · have hidx : idx = 78 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_78 hag
        · by_cases hlt_85 : idx < 85
          · by_cases hlt_82 : idx < 82
            · by_cases hlt_80 : idx < 80
              · have hidx : idx = 79 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_79 hag
              · by_cases hlt_81 : idx < 81
                · have hidx : idx = 80 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_80 hag
                · have hidx : idx = 81 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_81 hag
            · by_cases hlt_83 : idx < 83
              · have hidx : idx = 82 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_82 hag
              · by_cases hlt_84 : idx < 84
                · have hidx : idx = 83 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_83 hag
                · have hidx : idx = 84 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_84 hag
          · by_cases hlt_88 : idx < 88
            · by_cases hlt_86 : idx < 86
              · have hidx : idx = 85 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_85 hag
              · by_cases hlt_87 : idx < 87
                · have hidx : idx = 86 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_86 hag
                · have hidx : idx = 87 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_87 hag
            · by_cases hlt_89 : idx < 89
              · have hidx : idx = 88 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_88 hag
              · by_cases hlt_90 : idx < 90
                · have hidx : idx = 89 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_89 hag
                · have hidx : idx = 90 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_90 hag
  · by_cases hlt_137 : idx < 137
    · by_cases hlt_114 : idx < 114
      · by_cases hlt_102 : idx < 102
        · by_cases hlt_96 : idx < 96
          · by_cases hlt_93 : idx < 93
            · by_cases hlt_92 : idx < 92
              · have hidx : idx = 91 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_91 hag
              · have hidx : idx = 92 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_92 hag
            · by_cases hlt_94 : idx < 94
              · have hidx : idx = 93 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_93 hag
              · by_cases hlt_95 : idx < 95
                · have hidx : idx = 94 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_94 hag
                · have hidx : idx = 95 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_95 hag
          · by_cases hlt_99 : idx < 99
            · by_cases hlt_97 : idx < 97
              · have hidx : idx = 96 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_96 hag
              · by_cases hlt_98 : idx < 98
                · have hidx : idx = 97 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_97 hag
                · have hidx : idx = 98 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_98 hag
            · by_cases hlt_100 : idx < 100
              · have hidx : idx = 99 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_99 hag
              · by_cases hlt_101 : idx < 101
                · have hidx : idx = 100 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_100 hag
                · have hidx : idx = 101 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_101 hag
        · by_cases hlt_108 : idx < 108
          · by_cases hlt_105 : idx < 105
            · by_cases hlt_103 : idx < 103
              · have hidx : idx = 102 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_102 hag
              · by_cases hlt_104 : idx < 104
                · have hidx : idx = 103 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_103 hag
                · have hidx : idx = 104 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_104 hag
            · by_cases hlt_106 : idx < 106
              · have hidx : idx = 105 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_105 hag
              · by_cases hlt_107 : idx < 107
                · have hidx : idx = 106 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_106 hag
                · have hidx : idx = 107 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_107 hag
          · by_cases hlt_111 : idx < 111
            · by_cases hlt_109 : idx < 109
              · have hidx : idx = 108 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_108 hag
              · by_cases hlt_110 : idx < 110
                · have hidx : idx = 109 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_109 hag
                · have hidx : idx = 110 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_110 hag
            · by_cases hlt_112 : idx < 112
              · have hidx : idx = 111 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_111 hag
              · by_cases hlt_113 : idx < 113
                · have hidx : idx = 112 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_112 hag
                · have hidx : idx = 113 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_113 hag
      · by_cases hlt_125 : idx < 125
        · by_cases hlt_119 : idx < 119
          · by_cases hlt_116 : idx < 116
            · by_cases hlt_115 : idx < 115
              · have hidx : idx = 114 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_114 hag
              · have hidx : idx = 115 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_115 hag
            · by_cases hlt_117 : idx < 117
              · have hidx : idx = 116 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_116 hag
              · by_cases hlt_118 : idx < 118
                · have hidx : idx = 117 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_117 hag
                · have hidx : idx = 118 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_118 hag
          · by_cases hlt_122 : idx < 122
            · by_cases hlt_120 : idx < 120
              · have hidx : idx = 119 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_119 hag
              · by_cases hlt_121 : idx < 121
                · have hidx : idx = 120 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_120 hag
                · have hidx : idx = 121 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_121 hag
            · by_cases hlt_123 : idx < 123
              · have hidx : idx = 122 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_122 hag
              · by_cases hlt_124 : idx < 124
                · have hidx : idx = 123 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_123 hag
                · have hidx : idx = 124 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_124 hag
        · by_cases hlt_131 : idx < 131
          · by_cases hlt_128 : idx < 128
            · by_cases hlt_126 : idx < 126
              · have hidx : idx = 125 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_125 hag
              · by_cases hlt_127 : idx < 127
                · have hidx : idx = 126 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_126 hag
                · have hidx : idx = 127 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_127 hag
            · by_cases hlt_129 : idx < 129
              · have hidx : idx = 128 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_128 hag
              · by_cases hlt_130 : idx < 130
                · have hidx : idx = 129 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_129 hag
                · have hidx : idx = 130 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_130 hag
          · by_cases hlt_134 : idx < 134
            · by_cases hlt_132 : idx < 132
              · have hidx : idx = 131 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_131 hag
              · by_cases hlt_133 : idx < 133
                · have hidx : idx = 132 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_132 hag
                · have hidx : idx = 133 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_133 hag
            · by_cases hlt_135 : idx < 135
              · have hidx : idx = 134 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_134 hag
              · by_cases hlt_136 : idx < 136
                · have hidx : idx = 135 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_135 hag
                · have hidx : idx = 136 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_136 hag
    · by_cases hlt_160 : idx < 160
      · by_cases hlt_148 : idx < 148
        · by_cases hlt_142 : idx < 142
          · by_cases hlt_139 : idx < 139
            · by_cases hlt_138 : idx < 138
              · have hidx : idx = 137 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_137 hag
              · have hidx : idx = 138 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_138 hag
            · by_cases hlt_140 : idx < 140
              · have hidx : idx = 139 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_139 hag
              · by_cases hlt_141 : idx < 141
                · have hidx : idx = 140 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_140 hag
                · have hidx : idx = 141 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_141 hag
          · by_cases hlt_145 : idx < 145
            · by_cases hlt_143 : idx < 143
              · have hidx : idx = 142 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_142 hag
              · by_cases hlt_144 : idx < 144
                · have hidx : idx = 143 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_143 hag
                · have hidx : idx = 144 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_144 hag
            · by_cases hlt_146 : idx < 146
              · have hidx : idx = 145 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_145 hag
              · by_cases hlt_147 : idx < 147
                · have hidx : idx = 146 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_146 hag
                · have hidx : idx = 147 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_147 hag
        · by_cases hlt_154 : idx < 154
          · by_cases hlt_151 : idx < 151
            · by_cases hlt_149 : idx < 149
              · have hidx : idx = 148 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_148 hag
              · by_cases hlt_150 : idx < 150
                · have hidx : idx = 149 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_149 hag
                · have hidx : idx = 150 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_150 hag
            · by_cases hlt_152 : idx < 152
              · have hidx : idx = 151 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_151 hag
              · by_cases hlt_153 : idx < 153
                · have hidx : idx = 152 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_152 hag
                · have hidx : idx = 153 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_153 hag
          · by_cases hlt_157 : idx < 157
            · by_cases hlt_155 : idx < 155
              · have hidx : idx = 154 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_154 hag
              · by_cases hlt_156 : idx < 156
                · have hidx : idx = 155 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_155 hag
                · have hidx : idx = 156 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_156 hag
            · by_cases hlt_158 : idx < 158
              · have hidx : idx = 157 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_157 hag
              · by_cases hlt_159 : idx < 159
                · have hidx : idx = 158 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_158 hag
                · have hidx : idx = 159 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_159 hag
      · by_cases hlt_171 : idx < 171
        · by_cases hlt_165 : idx < 165
          · by_cases hlt_162 : idx < 162
            · by_cases hlt_161 : idx < 161
              · have hidx : idx = 160 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_160 hag
              · have hidx : idx = 161 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_161 hag
            · by_cases hlt_163 : idx < 163
              · have hidx : idx = 162 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_162 hag
              · by_cases hlt_164 : idx < 164
                · have hidx : idx = 163 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_163 hag
                · have hidx : idx = 164 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_164 hag
          · by_cases hlt_168 : idx < 168
            · by_cases hlt_166 : idx < 166
              · have hidx : idx = 165 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_165 hag
              · by_cases hlt_167 : idx < 167
                · have hidx : idx = 166 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_166 hag
                · have hidx : idx = 167 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_167 hag
            · by_cases hlt_169 : idx < 169
              · have hidx : idx = 168 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_168 hag
              · by_cases hlt_170 : idx < 170
                · have hidx : idx = 169 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_169 hag
                · have hidx : idx = 170 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_170 hag
        · by_cases hlt_177 : idx < 177
          · by_cases hlt_174 : idx < 174
            · by_cases hlt_172 : idx < 172
              · have hidx : idx = 171 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_171 hag
              · by_cases hlt_173 : idx < 173
                · have hidx : idx = 172 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_172 hag
                · have hidx : idx = 173 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_173 hag
            · by_cases hlt_175 : idx < 175
              · have hidx : idx = 174 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_174 hag
              · by_cases hlt_176 : idx < 176
                · have hidx : idx = 175 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_175 hag
                · have hidx : idx = 176 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_176 hag
          · by_cases hlt_180 : idx < 180
            · by_cases hlt_178 : idx < 178
              · have hidx : idx = 177 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_177 hag
              · by_cases hlt_179 : idx < 179
                · have hidx : idx = 178 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_178 hag
                · have hidx : idx = 179 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_179 hag
            · by_cases hlt_181 : idx < 181
              · have hidx : idx = 180 := by omega
                subst hidx
                exact checkStream_sound hreg chunk_ok_180 hag
              · by_cases hlt_182 : idx < 182
                · have hidx : idx = 181 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_181 hag
                · have hidx : idx = 182 := by omega
                  subst hidx
                  exact checkStream_sound hreg chunk_ok_182 hag

end OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro q hreg hrad
  exact OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H2.checkTop_sound
    OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H2.all_chunks_sound
    hreg
    OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H2.top_ok
    (OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H2.agrees_init q hrad)

