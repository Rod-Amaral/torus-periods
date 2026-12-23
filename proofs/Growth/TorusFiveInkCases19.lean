import TorusFiveInkCheck
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem case19_1_1 : Mono 19 1 1 :=
  Cert.mono 1 (.branch 12
    (.branch 18
    (.next 18 5 58 (.next 59 12 23 (.next 18 22 57 (.next 18 22 61 (.next 22 5 26 (.next 27 60 31 (.next 27 56 71 (.next 30 70 5 (.clash 5)))))))))
    (.next 12 19 32 (.next 19 12 27 (.next 26 5 22 (.next 23 12 59 (.next 33 58 41 (.next 40 19 64 (.next 65 26 53 (.next 19 52 7 (.next 6 33 62 (.next 12 63 8 (.next 19 40 11 (.next 10 58 25 (.next 9 65 42 (.next 12 24 43 (.clash 43))))))))))))))))
    (.next 5 13 38 (.next 5 13 54 (.branch 22
    (.next 5 22 45 (.next 13 22 69 (.next 22 5 26 (.next 22 13 58 (.next 44 59 24 (.next 27 68 51 (.next 50 25 30 (.next 31 55 44 (.clash 44)))))))))
    (.next 23 39 8 (.next 23 39 52 (.next 23 55 28 (.next 23 55 48 (.next 29 53 10 (.next 29 53 70 (.next 49 53 6 (.next 49 53 18 (.next 55 71 60 (.next 55 71 64 (.next 7 39 16 (.next 5 49 62 (.next 5 49 66 (.next 7 63 32 (.next 7 63 36 (.next 9 13 34 (.next 11 19 40 (.next 11 23 72 (.next 9 33 46 (.next 9 49 58 (.next 9 49 74 (.next 11 59 24 (.next 11 59 44 (.next 11 67 20 (.next 9 65 30 (.next 9 65 42 (.next 11 67 56 (.next 13 29 50 (.next 13 33 26 (.next 21 45 14 (.next 23 59 68 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_2_0 : Mono 19 2 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 25 (.next 10 5 46 (.branch 18
    (.next 10 18 29 (.next 18 5 70 (.next 24 28 71 (.clash 71))))
    (.next 19 47 68 (.next 19 24 67 (.next 24 19 60 (.next 61 10 37 (.next 47 36 63 (.next 62 66 69 (.clash 69))))))))))
    (.branch 12
    (.next 11 12 35 (.next 12 11 68 (.next 5 34 37 (.next 5 69 14 (.next 5 69 26 (.next 15 36 31 (.next 12 27 72 (.next 27 36 23 (.next 22 30 73 (.clash 73))))))))))
    (.next 5 13 18 (.next 5 13 70 (.next 11 19 20 (.next 11 19 28 (.next 13 21 30 (.next 13 21 66 (.next 19 67 24 (.next 19 67 60 (.next 21 61 6 (.next 21 61 38 (.next 25 29 74 (.next 31 39 48 (.next 29 61 14 (.next 29 61 34 (.next 35 67 36 (.next 35 71 52 (.next 35 71 72 (.next 37 53 22 (.next 37 53 26 (.next 37 61 42 (.next 39 71 16 (.next 39 71 40 (.next 43 71 44 (.next 41 73 46 (.next 43 75 56 (.next 45 49 54 (.next 47 71 8 (.next 47 71 64 (.next 49 57 62 (.next 57 65 50 (.next 63 67 68 (.next 63 75 32 (.next 5 53 58 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_2_1 : Mono 19 2 1 :=
  Cert.mono 1 (.branch 8
    (.branch 12
    (.next 8 12 31 (.next 8 12 59 (.next 58 5 18 (.next 30 5 70 (.next 5 30 41 (.next 8 71 28 (.next 12 19 20 (.next 30 21 14 (.next 15 40 55 (.next 21 54 49 (.next 29 58 25 (.next 24 48 71 (.clash 71)))))))))))))
    (.next 5 13 22 (.next 5 13 26 (.next 8 27 28 (.next 8 23 60 (.next 23 8 15 (.next 14 5 46 (.next 13 61 10 (.next 13 61 66 (.next 29 61 42 (.next 67 8 39 (.next 43 47 48 (.next 49 38 69 (.next 61 38 53 (.next 52 68 11 (.clash 11))))))))))))))))
    (.next 5 9 34 (.next 5 9 50 (.branch 12
    (.next 12 35 44 (.next 51 12 43 (.next 42 45 10 (.next 9 45 66 (.next 11 67 12 (.clash 12))))))
    (.next 5 13 22 (.next 5 13 26 (.next 9 13 30 (.next 9 13 58 (.next 23 51 28 (.next 23 51 36 (.next 23 59 16 (.next 23 59 64 (.next 27 35 56 (.next 27 35 60 (.next 31 35 24 (.next 29 61 42 (.next 29 65 10 (.next 29 65 38 (.next 35 43 20 (.next 35 43 52 (.next 39 51 40 (.next 37 61 6 (.next 61 65 18 (.next 61 65 46 (.next 5 21 62 (.next 5 21 66 (.next 5 25 54 (.next 5 37 14 (.next 5 41 70 (.next 7 47 32 (.next 7 47 68 (.next 7 51 44 (.next 7 71 48 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_3_0 : Mono 19 3 0 :=
  Cert.mono 1 (.branch 8
    (.branch 26
    (.next 5 26 37 (.next 8 36 23 (.next 22 5 70 (.next 26 5 42 (.next 43 8 63 (.next 62 5 46 (.next 47 71 36 (.clash 36))))))))
    (.next 8 27 20 (.next 27 8 39 (.next 5 38 61 (.next 8 60 59 (.next 8 60 71 (.next 58 5 14 (.next 21 58 37 (.next 36 60 7 (.next 38 70 57 (.next 60 15 44 (.next 45 6 65 (.next 56 64 27 (.clash 27))))))))))))))
    (.next 5 9 18 (.next 5 9 66 (.branch 20
    (.next 19 20 7 (.next 9 6 73 (.next 19 72 35 (.next 20 19 40 (.next 20 72 31 (.next 41 30 25 (.next 24 67 56 (.next 30 34 57 (.clash 57)))))))))
    (.next 9 21 26 (.next 9 21 38 (.next 19 27 56 (.next 19 27 64 (.next 19 39 12 (.next 19 39 68 (.next 57 69 42 (.next 57 69 54 (.next 5 57 50 (.next 5 69 30 (.next 5 69 74 (.next 9 65 62 (.next 19 43 32 (.next 19 43 60 (.next 19 55 24 (.next 19 55 28 (.next 21 29 46 (.next 27 43 36 (.next 25 61 34 (.next 27 63 48 (.next 27 63 52 (.next 25 65 14 (.next 25 65 70 (.next 29 33 10 (.next 31 47 40 (.next 31 55 44 (.next 29 53 58 (.next 31 67 16 (.next 33 69 6 (.next 39 55 72 (.next 41 57 22 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_3_1 : Mono 19 3 1 :=
  Cert.mono 1 (.branch 12
    (.branch 16
    (.next 12 16 23 (.next 22 5 26 (.next 27 16 43 (.next 27 12 75 (.next 42 74 5 (.clash 5))))))
    (.next 5 17 46 (.next 12 47 28 (.next 17 29 42 (.next 43 12 19 (.next 18 5 58 (.next 29 18 45 (.next 44 59 40 (.next 43 59 68 (.next 41 69 18 (.clash 18)))))))))))
    (.next 5 13 34 (.next 5 13 50 (.branch 18
    (.next 5 18 65 (.next 13 18 9 (.next 8 51 16 (.next 8 64 27 (.next 8 35 72 (.next 13 17 22 (.next 17 26 29 (.next 18 73 54 (.next 18 5 58 (.next 28 55 20 (.next 21 26 33 (.next 23 59 32 (.clash 32)))))))))))))
    (.next 19 35 28 (.next 19 35 44 (.next 19 51 20 (.next 19 51 24 (.next 21 29 54 (.next 21 29 66 (.next 25 29 22 (.next 25 29 74 (.next 35 55 40 (.next 35 55 64 (.next 41 45 58 (.next 51 55 32 (.next 51 59 60 (.next 51 67 56 (.next 55 75 16 (.next 59 67 8 (.next 59 67 52 (.next 67 75 48 (.next 5 17 14 (.next 5 17 46 (.next 5 33 42 (.next 5 49 10 (.next 5 57 26 (.next 5 61 30 (.next 5 61 70 (.next 9 17 62 (.next 11 35 68 (.next 11 67 72 (.next 9 69 6 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_4_0 : Mono 19 4 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 57 (.next 10 5 66 (.branch 12
    (.next 12 67 8 (.next 12 56 19 (.next 18 5 26 (.next 18 9 54 (.next 27 55 48 (.next 27 56 71 (.next 55 12 31 (.next 30 70 49 (.clash 49)))))))))
    (.next 10 13 6 (.next 7 56 43 (.next 7 67 72 (.next 5 73 42 (.clash 42))))))))
    (.branch 12
    (.next 12 11 36 (.branch 50
    (.next 5 50 61 (.next 37 50 17 (.next 16 60 11 (.clash 11))))
    (.next 11 51 28 (.next 51 12 75 (.next 5 29 74 (.clash 74))))))
    (.next 5 13 30 (.next 5 13 54 (.next 11 55 20 (.next 11 55 68 (.branch 18
    (.next 18 13 22 (.next 18 69 34 (.next 18 21 42 (.next 23 43 60 (.next 21 18 53 (.next 21 61 66 (.next 52 67 24 (.next 25 18 73 (.next 31 35 72 (.clash 72))))))))))
    (.next 11 19 24 (.next 11 19 72 (.next 19 31 40 (.next 19 31 60 (.next 19 55 8 (.next 19 55 36 (.next 21 61 34 (.next 21 61 66 (.next 21 73 14 (.next 21 73 70 (.next 25 37 42 (.next 31 35 16 (.next 31 71 32 (.next 31 71 48 (.next 33 37 26 (.next 33 69 58 (.next 33 73 22 (.next 33 73 46 (.next 37 49 74 (.next 41 69 62 (.next 47 63 28 (.next 49 73 6 (.next 55 67 44 (.next 59 63 64 (.next 61 65 38 (.next 63 71 52 (.next 65 73 50 (.next 7 43 56 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_4_1 : Mono 19 4 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 73 (.next 14 5 46 (.branch 16
    (.next 16 47 8 (.next 9 14 57 (.next 16 56 31 (.next 16 72 67 (.next 30 66 9 (.clash 9))))))
    (.next 5 17 50 (.next 14 17 42 (.next 43 51 72 (.clash 72)))))))
    (.branch 16
    (.next 15 16 43 (.next 16 15 44 (.next 42 5 74 (.next 5 42 69 (.next 15 68 35 (.next 16 75 40 (.next 34 41 58 (.next 75 16 39 (.next 45 38 65 (.next 64 68 59 (.clash 59)))))))))))
    (.next 5 17 34 (.next 5 17 50 (.next 15 35 36 (.next 15 35 68 (.next 17 37 22 (.next 17 37 70 (.next 23 51 60 (.next 23 51 64 (.next 35 71 28 (.next 35 71 72 (.next 37 65 42 (.next 37 65 62 (.next 43 51 56 (.next 61 69 6 (.next 61 69 10 (.next 65 69 54 (.next 65 69 58 (.next 7 35 8 (.next 7 55 40 (.next 7 59 44 (.next 7 59 48 (.next 5 61 18 (.next 5 69 74 (.next 5 73 46 (.next 7 75 52 (.next 11 23 12 (.next 9 29 38 (.next 11 47 20 (.next 9 61 30 (.next 9 61 66 (.next 15 71 32 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_5_0 : Mono 19 5 0 :=
  Cert.mono 1 (.branch 8
    (.branch 26
    (.next 5 26 49 (.next 8 48 31 (.next 8 48 47 (.next 30 5 42 (.next 46 5 58 (.next 8 43 12 (.next 46 13 10 (.next 11 59 24 (.next 11 59 68 (.next 13 25 38 (.next 30 69 14 (.next 15 39 8 (.clash 8)))))))))))))
    (.next 8 27 16 (.next 27 8 75 (.next 74 5 50 (.next 5 74 65 (.next 8 51 20 (.next 8 64 59 (.next 17 21 58 (.clash 58)))))))))
    (.next 5 9 14 (.next 5 9 38 (.branch 48
    (.next 39 48 19 (.next 48 15 72 (.next 73 18 53 (.next 5 73 10 (.next 11 39 52 (.clash 52))))))
    (.next 5 49 26 (.next 5 49 34 (.next 9 49 30 (.next 9 49 46 (.next 15 31 56 (.next 15 31 68 (.next 27 39 32 (.next 27 39 40 (.next 35 39 12 (.next 35 39 24 (.next 35 47 16 (.next 35 47 60 (.next 33 49 10 (.next 33 57 6 (.next 41 61 50 (.next 49 61 18 (.next 57 61 22 (.next 57 61 66 (.next 61 69 54 (.next 7 15 28 (.next 7 15 52 (.next 5 25 62 (.next 7 31 72 (.next 5 33 42 (.next 5 41 58 (.next 7 59 64 (.next 7 63 44 (.next 5 65 74 (.next 7 75 36 (.next 5 73 70 (.next 11 47 20 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_5_1 : Mono 19 5 1 :=
  Cert.mono 1 (.branch 12
    (.branch 26
    (.next 5 26 69 (.next 12 68 39 (.next 12 68 43 (.next 38 5 54 (.next 55 12 47 (.next 5 42 29 (.next 46 5 14 (.next 15 55 28 (.clash 28)))))))))
    (.next 27 12 71 (.next 70 5 30 (.next 12 31 60 (.next 61 70 21 (.next 27 31 20 (.clash 20)))))))
    (.next 5 13 62 (.next 5 13 66 (.branch 68
    (.next 68 67 8 (.next 68 63 16 (.next 63 68 35 (.next 67 68 75 (.next 5 34 21 (.next 9 17 70 (.next 71 20 11 (.next 10 74 13 (.clash 13)))))))))
    (.next 5 69 22 (.next 5 69 26 (.next 13 69 38 (.next 13 69 42 (.next 23 43 16 (.next 23 43 60 (.next 39 63 8 (.next 39 63 20 (.next 39 67 24 (.next 5 21 34 (.next 5 21 50 (.next 5 25 30 (.next 5 25 70 (.next 5 61 54 (.next 9 17 14 (.next 9 61 6 (.next 9 69 74 (.next 13 17 46 (.next 15 47 52 (.next 15 55 28 (.next 13 61 18 (.next 15 63 36 (.next 19 23 44 (.next 19 23 64 (.next 19 39 40 (.next 19 39 72 (.next 19 43 32 (.next 21 61 10 (.next 23 75 48 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_6_0 : Mono 19 6 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 13 (.next 10 5 22 (.branch 36
    (.next 12 36 63 (.next 23 36 19 (.next 18 62 5 (.clash 5))))
    (.next 5 37 54 (.next 5 37 58 (.next 23 59 24 (.next 25 10 65 (.next 37 10 41 (.next 40 64 55 (.clash 55))))))))))
    (.branch 16
    (.next 11 16 43 (.next 16 11 44 (.next 42 5 50 (.next 5 42 69 (.next 11 51 52 (.next 42 53 14 (.next 15 51 20 (.next 16 68 59 (.next 21 45 58 (.clash 58))))))))))
    (.next 5 17 26 (.next 5 17 70 (.next 11 71 36 (.next 11 71 40 (.next 5 37 54 (.next 5 37 58 (.next 11 55 60 (.next 11 55 72 (.next 17 61 14 (.next 17 61 66 (.next 27 55 32 (.next 27 55 44 (.next 33 37 30 (.next 33 37 74 (.next 33 41 46 (.next 33 61 38 (.next 39 47 20 (.next 37 45 34 (.next 39 55 56 (.next 39 67 24 (.next 41 45 6 (.next 41 45 50 (.next 41 73 22 (.next 47 71 12 (.next 47 71 52 (.next 47 75 28 (.next 55 75 48 (.next 57 61 18 (.next 59 67 8 (.next 59 71 64 (.next 57 73 42 (.next 59 75 68 (.next 5 73 62 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_6_1 : Mono 19 6 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 33 (.next 14 5 46 (.branch 30
    (.next 5 30 45 (.next 30 5 70 (.next 32 44 7 (.next 32 44 11 (.next 47 71 72 (.next 6 73 50 (.next 44 51 12 (.next 13 73 10 (.clash 10)))))))))
    (.next 32 31 8 (.next 14 9 50 (.next 32 51 20 (.next 21 14 69 (.next 31 47 68 (.clash 68)))))))))
    (.branch 26
    (.next 5 26 37 (.next 15 36 31 (.next 30 5 70 (.next 36 15 56 (.next 57 26 65 (.next 71 36 7 (.next 57 6 9 (.next 15 8 51 (.next 50 57 18 (.next 19 71 64 (.clash 64)))))))))))
    (.next 15 27 28 (.next 15 27 40 (.branch 50
    (.next 5 50 25 (.next 15 24 11 (.next 10 29 42 (.next 15 43 20 (.next 21 50 33 (.next 50 41 22 (.next 24 32 23 (.clash 23))))))))
    (.next 15 51 8 (.next 15 51 52 (.next 27 51 12 (.next 27 51 44 (.next 29 53 34 (.next 29 53 46 (.next 35 51 24 (.next 41 53 6 (.next 41 53 38 (.next 45 53 42 (.next 45 53 66 (.next 47 67 20 (.next 5 21 10 (.next 5 45 30 (.next 7 47 56 (.next 5 45 70 (.next 7 51 16 (.next 7 51 72 (.next 5 53 18 (.next 5 53 58 (.next 7 71 36 (.next 5 73 54 (.next 9 17 22 (.next 9 17 74 (.next 11 27 64 (.next 11 55 68 (.next 15 39 48 (.next 15 47 32 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_7_0 : Mono 19 7 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 29 (.next 10 5 42 (.branch 32
    (.next 32 43 24 (.next 25 10 61 (.next 28 32 63 (.next 28 32 71 (.next 43 60 39 (.next 38 70 49 (.next 43 32 47 (.next 46 62 57 (.next 48 56 43 (.clash 43))))))))))
    (.next 5 33 38 (.next 5 33 58 (.next 10 33 30 (.next 28 39 20 (.next 21 10 53 (.next 31 59 40 (.next 31 52 67 (.next 39 52 35 (.next 34 66 41 (.clash 41)))))))))))))
    (.branch 26
    (.next 5 26 61 (.next 60 11 24 (.next 26 5 74 (.next 11 60 7 (.branch 32
    (.next 11 32 31 (.next 25 30 65 (.next 30 5 50 (.next 32 75 44 (.next 32 60 15 (.next 32 11 68 (.next 51 64 43 (.next 69 14 41 (.next 40 11 72 (.next 45 73 42 (.clash 42)))))))))))
    (.next 5 33 38 (.next 60 39 16 (.next 17 6 73 (.next 26 33 22 (.next 23 72 43 (.next 25 33 42 (.clash 42))))))))))))
    (.next 11 27 20 (.next 11 27 52 (.branch 14
    (.next 5 14 45 (.next 11 44 19 (.next 21 18 13 (.next 14 53 46 (.next 27 47 12 (.clash 12))))))
    (.next 15 27 28 (.next 15 27 72 (.next 21 29 38 (.next 21 73 46 (.next 21 73 58 (.next 27 47 8 (.next 27 47 12 (.next 39 59 32 (.next 5 29 42 (.next 5 73 30 (.next 5 73 50 (.next 9 21 54 (.next 11 31 68 (.next 9 69 22 (.next 9 73 62 (.next 13 21 18 (.next 13 21 34 (.next 13 29 66 (.next 13 29 74 (.next 15 39 40 (.next 15 47 36 (.next 15 51 16 (.next 15 51 24 (.next 15 63 44 (.next 15 67 56 (.next 13 69 6 (.next 17 53 70 (.next 19 59 60 (.next 19 59 64 (.next 23 27 48 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_7_1 : Mono 19 7 1 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 5 18 49 (.next 18 5 58 (.next 59 8 43 (.next 5 42 25 (.next 8 24 23 (.next 18 42 21 (.next 22 5 26 (.next 20 48 35 (.next 27 8 31 (.next 27 59 68 (.next 30 34 69 (.clash 69))))))))))))
    (.next 8 19 64 (.next 19 8 51 (.next 50 5 34 (.next 35 8 75 (.next 50 74 17 (.next 5 74 25 (.next 5 65 30 (.next 16 24 31 (.clash 31))))))))))
    (.next 5 9 38 (.next 5 9 54 (.branch 30
    (.next 9 30 57 (.next 56 39 20 (.next 21 30 61 (.next 30 5 70 (.next 71 60 35 (.next 34 9 74 (.next 39 75 56 (.clash 56))))))))
    (.next 31 39 32 (.next 31 39 40 (.next 31 55 36 (.next 31 55 72 (.next 33 37 26 (.next 33 37 74 (.next 39 75 20 (.next 39 75 56 (.next 57 73 6 (.next 57 73 70 (.next 5 33 62 (.next 5 33 66 (.next 5 37 10 (.next 7 39 64 (.next 7 39 68 (.next 7 67 60 (.next 11 27 28 (.next 11 27 48 (.next 9 41 34 (.next 11 55 24 (.next 9 61 42 (.next 9 61 58 (.next 9 65 18 (.next 9 65 50 (.next 11 75 44 (.next 19 67 52 (.next 25 57 46 (.next 29 53 22 (.next 31 67 16 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_8_0 : Mono 19 8 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 45 (.next 10 5 38 (.branch 20
    (.next 20 44 27 (.next 20 39 52 (.next 26 5 58 (.next 53 26 33 (.next 39 20 71 (.next 59 32 47 (.next 46 70 5 (.clash 5))))))))
    (.next 5 21 66 (.next 5 21 74 (.next 10 21 34 (.next 67 44 31 (.next 35 39 40 (.next 41 10 33 (.next 32 75 52 (.next 41 53 30 (.clash 30))))))))))))
    (.branch 16
    (.next 11 16 67 (.next 16 11 28 (.next 5 66 21 (.next 5 29 58 (.next 16 59 12 (.next 13 29 6 (.next 16 20 7 (.clash 7))))))))
    (.next 5 17 30 (.next 5 17 62 (.next 11 31 12 (.next 11 31 48 (.next 13 17 54 (.next 13 17 58 (.branch 20
    (.next 11 20 35 (.next 17 34 25 (.next 20 24 59 (.clash 59))))
    (.next 5 21 66 (.next 5 21 74 (.next 11 67 28 (.next 13 29 6 (.next 13 29 22 (.next 17 21 50 (.next 23 55 72 (.next 23 63 52 (.next 23 63 56 (.next 21 73 34 (.next 23 75 36 (.next 31 35 64 (.next 29 37 42 (.next 29 37 46 (.next 31 43 68 (.next 31 67 8 (.next 31 67 44 (.next 29 65 70 (.next 29 69 38 (.next 31 75 60 (.next 35 39 40 (.next 35 71 24 (.next 37 49 18 (.next 37 69 26 (.next 41 53 14 (.next 43 71 32 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_8_1 : Mono 19 8 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 14 5 46 (.next 47 8 19 (.next 18 5 58 (.next 59 8 55 (.next 5 54 21 (.next 8 20 47 (.clash 47)))))))
    (.next 8 15 48 (.next 5 49 26 (.next 8 27 16 (.next 17 49 58 (.next 27 8 67 (.next 59 8 55 (.next 54 66 49 (.clash 49)))))))))
    (.next 5 9 30 (.next 5 9 70 (.branch 20
    (.next 20 31 44 (.next 71 20 59 (.next 5 45 58 (.clash 58))))
    (.next 5 21 38 (.next 5 21 54 (.next 9 21 18 (.next 9 21 46 (.next 19 55 28 (.next 19 55 64 (.next 21 65 58 (.next 31 47 12 (.next 31 47 36 (.next 31 55 56 (.next 29 57 26 (.next 37 57 10 (.next 37 57 62 (.next 39 71 48 (.next 47 59 60 (.next 49 65 42 (.next 55 59 24 (.next 55 63 68 (.next 55 63 72 (.next 57 61 6 (.next 57 61 50 (.next 57 65 14 (.next 65 73 22 (.next 7 31 40 (.next 7 59 52 (.next 7 63 16 (.next 7 63 44 (.next 5 61 74 (.next 9 17 66 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_9_0 : Mono 19 9 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 61 (.next 10 5 18 (.branch 56
    (.next 19 56 67 (.next 66 5 22 (.next 56 23 24 (.next 56 60 71 (.next 10 70 25 (.clash 25))))))
    (.next 5 57 38 (.next 10 57 14 (.next 15 60 47 (.next 39 60 31 (.next 30 46 5 (.clash 5)))))))))
    (.branch 24
    (.next 11 24 71 (.next 24 11 52 (.branch 62
    (.next 5 62 65 (.next 11 64 43 (.next 53 42 13 (.next 12 64 75 (.next 24 64 39 (.next 38 74 5 (.clash 5)))))))
    (.next 11 63 44 (.next 70 45 22 (.next 24 23 56 (.next 45 53 14 (.next 45 70 65 (.next 57 70 61 (.next 60 64 15 (.clash 15)))))))))))
    (.next 5 25 42 (.next 5 25 58 (.next 11 43 64 (.next 11 59 12 (.next 11 59 32 (.next 13 65 6 (.next 13 65 74 (.next 25 33 54 (.next 25 33 66 (.next 25 65 18 (.next 25 65 38 (.next 39 43 44 (.next 39 59 28 (.next 39 59 40 (.next 39 75 56 (.next 43 55 8 (.next 43 55 60 (.next 41 57 62 (.next 43 63 52 (.next 43 75 68 (.next 45 53 14 (.next 45 53 26 (.next 45 65 22 (.next 45 65 70 (.next 61 65 46 (.next 63 71 16 (.next 63 71 72 (.next 67 71 20 (.next 71 75 36 (.next 5 37 30 (.next 7 39 48 (.next 5 65 34 (.next 9 69 50 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_9_1 : Mono 19 9 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 49 (.next 14 5 46 (.branch 22
    (.next 5 22 17 (.next 14 22 69 (.next 16 48 71 (.next 16 68 67 (.next 22 70 53 (.next 52 47 24 (.next 47 68 35 (.next 34 66 25 (.clash 25)))))))))
    (.next 23 48 35 (.next 48 23 44 (.next 45 14 61 (.next 60 23 52 (.next 53 34 73 (.next 60 72 47 (.clash 47))))))))))
    (.branch 18
    (.next 5 18 41 (.next 15 40 35 (.next 18 5 58 (.next 34 5 50 (.next 51 59 32 (.next 51 59 72 (.next 73 34 53 (.next 5 33 38 (.next 18 33 10 (.next 11 39 52 (.clash 52)))))))))))
    (.next 15 19 44 (.next 15 19 60 (.branch 52
    (.next 15 52 7 (.next 45 6 9 (.next 8 52 19 (.clash 19))))
    (.next 5 53 62 (.next 5 53 66 (.next 19 63 24 (.next 19 63 56 (.next 19 67 20 (.next 21 53 6 (.next 21 61 26 (.next 21 61 54 (.next 25 53 42 (.next 25 53 46 (.next 27 63 32 (.next 27 67 40 (.next 27 67 72 (.next 25 73 70 (.next 33 53 74 (.next 33 73 50 (.next 33 73 58 (.next 43 51 68 (.next 41 57 34 (.next 43 71 16 (.next 41 69 38 (.next 43 71 48 (.next 45 49 22 (.next 45 53 10 (.next 47 71 36 (.next 47 71 64 (.next 51 75 8 (.next 51 75 12 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_10_0 : Mono 19 10 0 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 61 (.next 8 60 67 (.next 8 60 75 (.next 14 5 42 (.next 14 74 57 (.next 43 56 27 (.next 26 66 5 (.clash 5))))))))
    (.next 8 15 32 (.next 15 8 71 (.next 70 5 58 (.next 5 70 21 (.next 8 59 36 (.next 15 20 35 (.next 70 37 26 (.next 27 20 75 (.next 34 5 38 (.next 33 74 69 (.next 39 20 55 (.next 54 5 50 (.next 51 59 68 (.clash 68)))))))))))))))
    (.next 5 9 50 (.next 5 9 54 (.branch 16
    (.next 51 16 11 (.next 16 55 44 (.next 45 10 69 (.next 51 68 59 (.next 55 16 71 (.next 58 70 5 (.clash 5)))))))
    (.next 5 17 46 (.next 5 17 74 (.next 9 17 22 (.next 9 17 30 (.next 23 47 40 (.next 23 47 68 (.next 31 75 48 (.next 47 51 32 (.next 47 51 52 (.next 49 53 14 (.next 49 53 38 (.next 5 41 26 (.next 5 41 66 (.next 5 69 34 (.next 9 33 70 (.next 9 41 62 (.next 15 23 28 (.next 15 23 64 (.next 15 35 20 (.next 15 55 36 (.next 15 55 72 (.next 15 75 24 (.next 15 75 56 (.next 17 33 42 (.next 17 33 58 (.next 17 69 6 (.next 23 35 12 (.next 21 37 10 (.next 23 39 44 (.next 23 39 60 (.next 21 49 18 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_10_1 : Mono 19 10 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 29 (.next 14 5 46 (.branch 36
    (.next 28 36 71 (.next 70 5 30 (.next 36 47 40 (.next 36 31 44 (.next 41 45 70 (.clash 70))))))
    (.next 5 37 18 (.next 14 37 42 (.next 19 28 27 (.next 26 5 22 (.next 23 28 63 (.next 43 28 35 (.next 34 62 37 (.clash 37)))))))))))
    (.branch 18
    (.next 5 18 37 (.next 18 5 58 (.next 36 15 32 (.next 18 33 6 (.next 7 36 23 (.next 7 59 60 (.next 5 61 22 (.clash 22))))))))
    (.next 15 19 64 (.next 15 19 68 (.branch 50
    (.next 5 50 41 (.next 15 40 67 (.next 66 69 26 (.next 40 27 36 (.next 37 50 45 (.next 40 44 19 (.clash 19)))))))
    (.next 15 51 16 (.next 15 51 56 (.next 19 51 52 (.next 19 51 60 (.next 17 53 66 (.next 17 65 38 (.next 17 65 42 (.next 17 69 30 (.next 17 69 58 (.next 31 51 36 (.next 31 51 44 (.next 39 51 12 (.next 39 51 72 (.next 37 53 34 (.next 37 53 62 (.next 37 57 6 (.next 37 57 22 (.next 39 59 40 (.next 39 59 48 (.next 41 45 70 (.next 45 65 26 (.next 49 53 46 (.next 49 53 74 (.next 51 63 32 (.next 59 67 20 (.next 57 73 54 (.next 63 67 24 (.next 7 67 28 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_11_0 : Mono 19 11 0 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 41 (.next 8 40 7 (.next 8 40 31 (.next 14 30 65 (.next 14 30 73 (.next 14 5 70 (.next 40 64 11 (.next 72 71 60 (.next 5 10 17 (.next 6 61 46 (.next 8 16 47 (.clash 47))))))))))))
    (.next 15 8 67 (.next 66 5 50 (.next 8 51 16 (.next 51 8 47 (.next 46 66 25 (.next 5 17 10 (.next 11 15 24 (.clash 24)))))))))
    (.next 5 9 26 (.next 5 9 62 (.branch 16
    (.next 16 27 60 (.next 27 16 55 (.next 54 5 42 (.next 43 63 44 (.next 45 61 66 (.next 63 67 16 (.clash 16)))))))
    (.next 5 17 10 (.next 5 17 58 (.next 9 17 46 (.next 9 17 50 (.next 11 47 48 (.next 11 47 68 (.next 11 63 32 (.next 9 69 14 (.next 9 69 66 (.next 15 59 28 (.next 15 59 36 (.next 17 33 22 (.next 17 49 30 (.next 17 49 42 (.next 23 59 12 (.next 23 59 64 (.next 23 67 40 (.next 27 31 20 (.next 27 59 52 (.next 31 47 56 (.next 29 49 6 (.next 31 51 44 (.next 29 49 74 (.next 29 57 18 (.next 29 65 54 (.next 31 75 24 (.next 33 53 70 (.next 37 57 34 (.next 43 59 72 (.next 41 65 38 (.next 59 67 60 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_11_1 : Mono 19 11 1 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 5 18 33 (.next 8 32 43 (.next 8 32 63 (.next 18 42 53 (.next 32 52 7 (.next 42 5 74 (.next 62 5 66 (.next 67 75 12 (.next 6 42 13 (.clash 13))))))))))
    (.next 19 8 67 (.next 66 5 62 (.next 8 63 32 (.next 33 66 61 (.next 63 8 43 (.next 42 5 74 (.next 8 60 75 (.clash 75)))))))))
    (.next 5 9 14 (.next 5 9 46 (.branch 38
    (.next 5 38 57 (.next 38 9 26 (.next 27 47 56 (.clash 56))))
    (.next 15 39 32 (.next 15 39 44 (.next 39 47 52 (.next 39 47 72 (.next 5 33 18 (.next 5 33 58 (.next 5 45 34 (.next 5 45 50 (.next 5 73 62 (.next 5 73 66 (.next 9 33 42 (.next 15 43 48 (.next 15 63 16 (.next 15 63 20 (.next 15 67 28 (.next 19 35 12 (.next 17 33 30 (.next 17 33 54 (.next 19 35 64 (.next 19 39 60 (.next 19 43 36 (.next 17 53 22 (.next 19 67 40 (.next 17 73 26 (.next 21 29 10 (.next 21 29 74 (.next 23 39 24 (.next 27 47 56 (.next 25 57 6 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_12_0 : Mono 19 12 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 33 (.next 10 5 54 (.branch 42
    (.next 10 42 53 (.next 32 52 63 (.next 42 62 5 (.clash 5))))
    (.next 32 43 36 (.next 37 10 49 (.next 43 55 12 (.next 48 43 44 (.next 45 10 57 (.next 55 56 75 (.next 5 13 74 (.clash 74)))))))))))
    (.branch 12
    (.next 11 12 39 (.next 5 38 17 (.next 11 16 15 (.next 12 16 31 (.next 14 30 5 (.clash 5))))))
    (.next 5 13 58 (.next 5 13 74 (.next 11 59 36 (.next 11 59 48 (.next 13 37 18 (.next 13 37 66 (.next 13 49 34 (.next 13 49 70 (.next 19 75 24 (.next 19 75 44 (.next 35 59 16 (.next 35 59 52 (.next 35 75 40 (.next 35 75 68 (.next 37 53 30 (.next 37 69 22 (.next 37 69 54 (.next 41 45 38 (.next 41 49 46 (.next 45 49 14 (.next 45 49 42 (.next 45 69 6 (.next 47 71 20 (.next 47 71 32 (.next 55 59 60 (.next 55 75 56 (.next 55 75 64 (.next 61 65 50 (.next 7 19 28 (.next 7 23 72 (.next 7 47 8 (.next 5 53 26 (.next 5 57 62 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_12_1 : Mono 19 12 1 :=
  Cert.mono 1 (.branch 12
    (.branch 18
    (.next 5 18 29 (.next 12 28 27 (.next 12 28 39 (.next 18 38 65 (.next 18 5 58 (.next 26 5 22 (.next 23 59 36 (.next 23 59 44 (.next 26 45 30 (.next 37 18 25 (.next 24 23 40 (.next 26 41 54 (.next 31 55 64 (.clash 64))))))))))))))
    (.next 19 12 11 (.next 12 19 52 (.next 5 10 41 (.next 5 53 42 (.next 5 53 74 (.next 40 75 20 (.next 21 53 46 (.next 43 47 12 (.clash 12))))))))))
    (.next 5 13 30 (.next 5 13 70 (.branch 52
    (.next 31 52 27 (.next 26 13 38 (.next 31 39 72 (.next 5 73 26 (.clash 26)))))
    (.next 5 53 42 (.next 5 53 74 (.next 13 53 10 (.next 13 53 18 (.next 19 31 20 (.next 19 31 56 (.next 21 53 46 (.next 31 43 68 (.next 31 47 8 (.next 31 47 24 (.next 47 71 16 (.next 47 71 40 (.next 47 75 36 (.next 5 69 38 (.next 5 69 54 (.next 9 41 14 (.next 11 43 60 (.next 11 43 64 (.next 11 55 44 (.next 11 55 72 (.next 9 65 22 (.next 9 73 62 (.next 13 17 58 (.next 15 23 32 (.next 13 25 34 (.next 13 57 6 (.next 15 71 28 (.next 17 21 66 (.next 17 69 26 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_13_0 : Mono 19 13 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 49 (.next 10 5 74 (.branch 18
    (.next 10 18 33 (.next 18 5 54 (.next 32 48 55 (.clash 55))))
    (.next 19 48 43 (.next 42 5 22 (.next 23 75 28 (.next 29 42 45 (.next 44 48 23 (.clash 23)))))))))
    (.branch 16
    (.next 11 16 7 (.next 16 11 64 (.branch 32
    (.next 11 32 19 (.next 18 65 34 (.next 16 32 75 (.next 16 35 40 (.next 18 74 41 (.clash 41))))))
    (.next 5 33 66 (.next 11 67 40 (.next 16 67 24 (.next 25 41 6 (.clash 6))))))))
    (.next 5 17 22 (.next 5 17 42 (.next 11 23 24 (.next 11 23 36 (.next 17 25 58 (.next 17 25 66 (.next 17 37 14 (.next 17 37 70 (.next 43 59 12 (.next 43 59 20 (.next 43 71 56 (.next 59 71 40 (.next 59 71 52 (.next 5 21 26 (.next 5 21 50 (.next 5 41 30 (.next 11 67 60 (.next 13 25 18 (.next 15 27 48 (.next 15 31 32 (.next 13 49 46 (.next 13 49 62 (.next 13 57 6 (.next 13 61 74 (.next 17 41 34 (.next 19 43 72 (.next 19 71 8 (.next 23 31 44 (.next 21 41 54 (.next 23 75 28 (.next 25 41 38 (.next 27 59 64 (.next 27 67 68 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_13_1 : Mono 19 13 1 :=
  Cert.mono 1 (.branch 12
    (.branch 16
    (.next 12 16 71 (.next 70 5 30 (.next 5 70 33 (.next 12 32 59 (.next 12 32 67 (.next 16 31 36 (.next 58 5 18 (.next 32 19 48 (.next 37 49 66 (.clash 66))))))))))
    (.next 5 17 62 (.next 5 17 66 (.next 12 67 32 (.next 63 12 31 (.next 5 33 30 (.clash 30)))))))
    (.next 5 13 42 (.next 5 13 74 (.branch 16
    (.next 16 43 36 (.next 16 75 48 (.next 43 16 31 (.next 30 13 62 (.next 37 49 66 (.next 63 67 16 (.clash 16)))))))
    (.next 5 17 62 (.next 5 17 66 (.next 13 17 6 (.next 13 17 70 (.next 43 67 8 (.next 43 67 56 (.next 43 71 20 (.next 7 43 60 (.next 5 57 10 (.next 11 43 24 (.next 11 43 72 (.next 9 61 50 (.next 11 67 52 (.next 11 71 40 (.next 9 73 22 (.next 9 73 58 (.next 13 41 18 (.next 13 41 54 (.next 13 61 34 (.next 13 73 30 (.next 17 25 14 (.next 19 63 32 (.next 19 63 48 (.next 19 71 36 (.next 21 49 38 (.next 23 63 64 (.next 23 63 68 (.next 23 71 28 (.next 33 61 26 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_14_0 : Mono 19 14 0 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 5 18 41 (.next 18 5 38 (.next 39 8 55 (.next 5 54 57 (.next 54 5 14 (.next 18 54 21 (.next 20 40 59 (.next 20 15 44 (.next 39 56 35 (.next 34 5 74 (.next 58 45 42 (.next 43 75 60 (.next 45 61 18 (.clash 18))))))))))))))
    (.next 8 19 52 (.next 19 8 51 (.next 5 53 42 (.next 8 43 44 (.next 45 50 13 (.next 19 43 12 (.clash 12))))))))
    (.next 5 9 34 (.next 5 9 74 (.branch 50
    (.next 5 50 25 (.next 35 24 7 (.next 9 6 29 (.next 75 24 11 (.next 28 35 16 (.next 50 9 18 (.next 17 10 57 (.next 24 56 19 (.clash 19)))))))))
    (.next 35 51 12 (.next 35 51 44 (.next 51 75 28 (.next 51 75 56 (.next 5 13 46 (.next 5 57 14 (.next 5 57 54 (.next 9 29 6 (.next 9 45 42 (.next 9 45 58 (.next 13 29 10 (.next 13 29 62 (.next 15 35 36 (.next 15 35 48 (.next 15 59 52 (.next 15 59 64 (.next 29 53 26 (.next 29 53 38 (.next 35 39 60 (.next 35 63 20 (.next 37 45 66 (.next 37 57 22 (.next 37 57 70 (.next 43 47 16 (.next 43 55 24 (.next 43 63 72 (.next 43 67 32 (.next 45 57 30 (.next 45 61 18 (.next 47 67 40 (.next 51 55 68 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_14_1 : Mono 19 14 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 25 (.next 8 24 7 (.next 8 24 39 (.next 14 5 46 (.next 38 5 54 (.next 47 55 20 (.next 55 24 51 (.next 6 50 21 (.clash 21)))))))))
    (.next 15 8 59 (.next 58 5 18 (.next 15 19 52 (.next 19 8 35 (.next 34 58 53 (.clash 53)))))))
    (.next 5 9 22 (.next 5 9 26 (.branch 14
    (.next 5 14 25 (.next 23 24 11 (.next 9 14 37 (.next 14 5 46 (.next 23 47 48 (.next 36 23 32 (.next 33 49 10 (.clash 10))))))))
    (.next 15 23 28 (.next 15 23 44 (.next 15 27 56 (.next 15 27 72 (.next 29 57 10 (.next 29 57 54 (.next 5 57 34 (.next 5 57 50 (.next 11 23 24 (.next 11 23 68 (.next 9 25 6 (.next 9 25 38 (.next 11 35 12 (.next 11 35 20 (.next 11 51 60 (.next 9 57 70 (.next 9 57 74 (.next 9 61 18 (.next 11 71 32 (.next 9 69 42 (.next 11 71 48 (.next 9 73 30 (.next 15 19 40 (.next 15 19 52 (.next 13 49 58 (.next 13 53 62 (.next 15 59 36 (.next 21 37 46 (.next 23 47 16 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_15_0 : Mono 19 15 0 :=
  Cert.mono 1 (.branch 12
    (.branch 22
    (.next 22 5 50 (.next 51 12 39 (.next 38 5 66 (.next 51 67 68 (.next 67 12 55 (.next 5 69 54 (.clash 54)))))))
    (.next 12 23 36 (.next 23 12 47 (.next 46 5 54 (.next 5 37 18 (.next 5 46 69 (.next 19 68 11 (.next 10 46 57 (.next 12 56 55 (.clash 55))))))))))
    (.next 5 13 34 (.next 5 13 42 (.branch 36
    (.next 43 36 7 (.next 6 13 58 (.next 13 6 53 (.next 35 52 19 (.next 36 59 32 (.next 35 59 40 (.next 35 59 64 (.next 35 36 71 (.next 33 6 73 (.next 41 18 45 (.next 44 72 55 (.next 54 70 65 (.clash 65)))))))))))))
    (.next 5 37 14 (.next 5 37 18 (.next 13 37 22 (.next 13 37 46 (.next 15 43 24 (.next 15 43 72 (.next 15 47 32 (.next 15 47 48 (.next 19 23 40 (.next 19 23 44 (.next 19 35 52 (.next 19 35 60 (.next 23 43 8 (.next 23 43 56 (.next 25 37 30 (.next 25 37 54 (.next 25 41 70 (.next 25 61 58 (.next 31 43 64 (.next 31 71 16 (.next 33 37 62 (.next 35 71 20 (.next 33 73 6 (.next 33 73 10 (.next 37 61 66 (.next 41 53 26 (.next 41 53 50 (.next 41 61 38 (.next 41 61 74 (.next 47 55 68 (.next 47 59 28 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_15_1 : Mono 19 15 1 :=
  Cert.mono 1 (.branch 8
    (.branch 22
    (.next 5 22 53 (.next 8 52 35 (.next 22 5 26 (.next 22 34 37 (.next 22 34 65 (.next 27 64 47 (.next 27 8 63 (.next 36 27 28 (.next 29 62 57 (.next 36 56 43 (.next 42 46 29 (.clash 29))))))))))))
    (.next 8 23 12 (.next 23 8 55 (.next 54 5 38 (.next 5 13 10 (.next 5 54 29 (.next 11 39 72 (.next 11 28 67 (.next 13 66 21 (.next 39 20 15 (.next 14 66 73 (.clash 73))))))))))))
    (.next 5 9 42 (.next 5 9 74 (.branch 54
    (.next 5 54 29 (.next 9 54 13 (.next 12 75 40 (.next 54 9 22 (.next 28 23 32 (.next 33 41 54 (.clash 54)))))))
    (.next 43 55 36 (.next 43 55 56 (.next 55 75 48 (.next 55 75 68 (.next 5 37 62 (.next 5 37 66 (.next 37 49 30 (.next 49 57 14 (.next 49 57 22 (.next 55 67 32 (.next 55 67 40 (.next 63 75 28 (.next 5 29 38 (.next 9 41 26 (.next 15 39 20 (.next 15 63 44 (.next 15 63 52 (.next 15 67 72 (.next 15 75 60 (.next 15 75 64 (.next 21 29 46 (.next 21 33 10 (.next 21 33 58 (.next 23 43 24 (.next 21 49 70 (.next 23 55 12 (.next 21 57 50 (.next 21 73 34 (.next 25 69 6 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_16_0 : Mono 19 16 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 21 (.next 10 5 62 (.branch 30
    (.next 10 30 57 (.next 10 30 65 (.next 64 63 12 (.next 20 56 27 (.next 26 30 13 (.clash 13))))))
    (.next 20 31 16 (.next 17 10 41 (.next 63 40 23 (.next 31 20 39 (.next 31 63 44 (.next 31 63 72 (.next 38 73 34 (.next 35 63 36 (.next 37 45 22 (.clash 22)))))))))))))
    (.branch 16
    (.next 11 16 27 (.next 16 11 40 (.branch 30
    (.next 5 30 25 (.next 11 24 55 (.next 41 54 13 (.next 12 11 72 (.next 26 30 61 (.next 24 60 39 (.next 30 73 62 (.next 38 73 34 (.next 35 63 36 (.next 37 41 30 (.clash 30)))))))))))
    (.next 11 31 56 (.next 16 31 20 (.next 21 57 26 (.clash 26)))))))
    (.next 5 17 14 (.next 5 17 34 (.next 11 35 48 (.next 11 35 60 (.next 17 61 6 (.next 17 61 74 (.next 7 15 8 (.next 7 15 20 (.next 5 21 62 (.next 5 49 42 (.next 5 49 46 (.next 11 43 12 (.next 11 43 72 (.next 9 49 54 (.next 9 49 58 (.next 11 55 24 (.next 11 75 28 (.next 11 75 36 (.next 13 21 50 (.next 13 21 70 (.next 13 49 22 (.next 13 49 38 (.next 15 51 52 (.next 15 55 44 (.next 15 55 68 (.next 13 61 26 (.next 13 61 30 (.next 15 63 32 (.next 15 63 56 (.next 15 75 64 (.next 17 53 66 (.next 21 45 18 (.next 23 63 40 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_16_1 : Mono 19 16 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 14 5 46 (.next 47 8 75 (.next 5 74 45 (.next 8 44 35 (.next 14 34 49 (.next 34 74 37 (.next 36 48 47 (.clash 47))))))))
    (.next 8 15 32 (.next 15 8 55 (.next 5 54 41 (.next 8 40 59 (.next 58 5 18 (.next 19 8 71 (.next 33 58 25 (.next 24 19 60 (.next 33 61 70 (.clash 70)))))))))))
    (.next 5 9 62 (.next 5 9 66 (.branch 14
    (.next 5 14 61 (.next 9 14 33 (.next 14 5 46 (.next 32 67 16 (.next 47 32 27 (.next 26 17 58 (.next 59 32 31 (.next 30 5 70 (.next 32 60 71 (.clash 71))))))))))
    (.next 15 63 28 (.next 15 63 64 (.next 15 67 24 (.next 15 67 56 (.next 25 65 54 (.next 25 65 74 (.next 63 75 32 (.next 5 29 10 (.next 5 65 34 (.next 5 65 50 (.next 9 29 46 (.next 11 35 40 (.next 11 35 72 (.next 9 41 58 (.next 11 47 12 (.next 11 55 16 (.next 11 55 36 (.next 11 67 44 (.next 11 67 48 (.next 13 17 38 (.next 15 35 52 (.next 15 47 60 (.next 13 49 6 (.next 13 49 30 (.next 13 53 70 (.next 13 57 42 (.next 17 53 26 (.next 27 55 68 (.next 25 61 18 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_17_0 : Mono 19 17 0 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 73 (.next 8 72 19 (.next 14 18 33 (.next 14 5 66 (.next 18 5 46 (.next 32 72 51 (.next 47 8 39 (.next 38 50 21 (.next 47 67 20 (.clash 20))))))))))
    (.next 8 15 56 (.next 15 8 35 (.next 5 34 21 (.next 15 20 43 (.next 20 15 28 (.next 29 34 25 (.next 24 15 48 (.next 42 57 30 (.next 29 49 70 (.next 31 71 40 (.next 34 41 46 (.next 49 42 33 (.next 32 15 64 (.next 42 65 38 (.next 39 47 8 (.clash 8)))))))))))))))))
    (.next 5 9 42 (.next 5 9 70 (.branch 30
    (.next 9 30 33 (.next 30 5 26 (.next 27 71 32 (.clash 32))))
    (.next 31 43 36 (.next 31 43 56 (.next 31 71 40 (.next 31 71 72 (.next 37 41 34 (.next 37 41 46 (.next 37 73 6 (.next 37 73 58 (.next 41 57 26 (.next 43 59 52 (.next 43 59 60 (.next 41 61 14 (.next 41 61 54 (.next 47 55 12 (.next 47 55 24 (.next 5 37 10 (.next 5 37 50 (.next 5 41 22 (.next 5 41 74 (.next 7 71 20 (.next 7 71 64 (.next 5 73 66 (.next 11 47 16 (.next 11 47 32 (.next 11 55 44 (.next 9 61 38 (.next 11 71 28 (.next 11 71 48 (.next 9 73 18 (.next 13 45 62 (.next 19 75 68 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_17_1 : Mono 19 17 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 14 5 46 (.next 8 47 48 (.next 14 49 58 (.next 59 8 19 (.next 47 59 20 (.next 18 21 34 (.next 21 14 61 (.next 35 59 60 (.clash 60)))))))))
    (.next 8 15 68 (.next 15 8 31 (.next 5 30 37 (.next 5 69 34 (.next 8 36 35 (.clash 35)))))))
    (.next 5 9 18 (.next 5 9 58 (.branch 34
    (.next 5 34 69 (.next 9 34 37 (.next 36 68 59 (.clash 59))))
    (.next 19 35 20 (.next 19 35 40 (.next 35 59 60 (.next 35 59 72 (.next 41 61 38 (.next 41 61 70 (.next 59 71 28 (.next 59 71 32 (.next 5 41 14 (.next 5 41 46 (.next 9 29 22 (.next 9 29 42 (.next 9 33 50 (.next 15 35 24 (.next 15 35 44 (.next 15 39 64 (.next 15 59 48 (.next 19 43 56 (.next 21 25 62 (.next 21 25 74 (.next 23 39 12 (.next 21 45 6 (.next 21 61 66 (.next 21 73 10 (.next 21 73 26 (.next 23 75 68 (.next 27 35 36 (.next 27 63 16 (.next 33 57 30 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_18_0 : Mono 19 18 0 :=
  Cert.mono 1 (.branch 8
    (.branch 12
    (.next 8 12 7 (.next 8 12 55 (.next 54 5 70 (.next 5 54 29 (.next 8 28 19 (.next 12 71 44 (.next 18 5 34 (.next 18 45 38 (.next 45 6 21 (.next 35 39 20 (.clash 20)))))))))))
    (.next 5 13 26 (.next 5 13 38 (.next 8 39 52 (.next 27 8 19 (.next 18 5 34 (.next 35 39 64 (.next 53 65 18 (.clash 18)))))))))
    (.next 5 9 22 (.next 5 9 46 (.branch 12
    (.next 12 47 56 (.next 23 12 51 (.next 50 57 34 (.next 35 12 75 (.next 50 74 9 (.clash 9))))))
    (.next 5 13 26 (.next 5 13 38 (.next 9 13 6 (.next 9 13 54 (.next 39 47 24 (.next 39 47 48 (.next 5 25 18 (.next 7 27 16 (.next 5 25 34 (.next 7 27 32 (.next 7 47 40 (.next 7 47 64 (.next 5 65 30 (.next 5 65 58 (.next 9 17 14 (.next 9 17 42 (.next 9 25 50 (.next 9 25 74 (.next 9 49 66 (.next 15 27 56 (.next 13 25 62 (.next 15 27 60 (.next 15 39 72 (.next 13 41 10 (.next 15 47 28 (.next 15 47 68 (.next 15 59 44 (.next 15 75 20 (.next 19 23 52 (.next 19 31 36 (.next 17 49 70 .full)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case19_18_1 : Mono 19 18 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 21 (.next 14 5 46 (.branch 34
    (.next 5 34 73 (.next 14 34 9 (.next 47 72 19 (.next 18 5 58 (.next 34 5 50 (.next 51 59 8 (.clash 8)))))))
    (.next 20 35 24 (.next 25 14 33 (.next 35 47 64 (.next 5 65 54 (.next 20 32 55 (.clash 55)))))))))
    (.branch 28
    (.next 15 28 35 (.next 34 5 50 (.next 5 34 73 (.next 15 51 36 (.next 15 51 60 (.next 15 72 59 (.next 72 15 16 (.next 34 17 46 (.next 37 34 57 (.next 56 47 48 (.next 49 61 58 (.clash 58))))))))))))
    (.next 5 29 62 (.next 5 29 66 (.branch 72
    (.next 15 72 59 (.next 58 5 18 (.next 19 67 44 (.next 29 58 69 (.next 58 45 50 (.next 51 63 68 (.clash 68)))))))
    (.next 5 73 34 (.next 5 73 50 (.next 15 35 8 (.next 15 51 36 (.next 15 51 60 (.next 29 61 26 (.next 29 61 46 (.next 29 73 22 (.next 29 73 38 (.next 35 47 16 (.next 35 47 64 (.next 39 47 68 (.next 39 63 12 (.next 39 63 48 (.next 47 51 52 (.next 49 61 58 (.next 51 63 56 (.next 49 61 70 (.next 49 69 18 (.next 51 71 24 (.next 57 61 54 (.next 61 65 6 (.next 61 65 30 (.next 63 71 32 (.next 61 69 74 (.next 7 23 44 (.next 7 35 20 (.next 5 61 10 .full)))))))))))))))))))))))))))))))))
    (by decide +kernel)

theorem verified19 (a b:ℕ) (ha:0<a) (la:a<19) (lb:b≤1) (non:a≠1 ∨ b≠0) :
    Mono 19 a b := by
  interval_cases a <;> interval_cases b
  · omega
  · exact case19_1_1
  · exact case19_2_0
  · exact case19_2_1
  · exact case19_3_0
  · exact case19_3_1
  · exact case19_4_0
  · exact case19_4_1
  · exact case19_5_0
  · exact case19_5_1
  · exact case19_6_0
  · exact case19_6_1
  · exact case19_7_0
  · exact case19_7_1
  · exact case19_8_0
  · exact case19_8_1
  · exact case19_9_0
  · exact case19_9_1
  · exact case19_10_0
  · exact case19_10_1
  · exact case19_11_0
  · exact case19_11_1
  · exact case19_12_0
  · exact case19_12_1
  · exact case19_13_0
  · exact case19_13_1
  · exact case19_14_0
  · exact case19_14_1
  · exact case19_15_0
  · exact case19_15_1
  · exact case19_16_0
  · exact case19_16_1
  · exact case19_17_0
  · exact case19_17_1
  · exact case19_18_0
  · exact case19_18_1

#print axioms verified19

end Torus.Mirror.Spin.Ink
