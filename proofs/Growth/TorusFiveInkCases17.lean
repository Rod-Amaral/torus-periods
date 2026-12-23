import TorusFiveInkCheck
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem case17_1_1 : Mono 17 1 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 14 5 42 (.next 43 8 63 (.next 62 5 50 (.next 8 43 28 (.next 29 14 61 (.next 43 51 60 (.clash 60)))))))
    (.next 8 15 24 (.next 15 8 19 (.next 18 5 30 (.next 31 8 67 (.next 66 5 38 (.next 5 66 33 (.next 8 39 12 (.next 8 31 20 (.next 8 32 55 (.next 13 25 58 (.next 13 66 49 (.next 21 54 17 (.next 16 48 59 (.clash 59)))))))))))))))
    (.next 5 9 22 (.next 5 9 58 (.branch 28
    (.next 23 28 51 (.next 28 59 64 (.next 59 28 35 (.next 50 9 38 (.next 39 59 52 (.next 65 50 37 (.next 50 5 62 (.next 59 63 20 (.next 34 21 6 (.next 7 36 43 (.next 5 53 42 (.clash 42))))))))))))
    (.next 5 29 46 (.next 5 29 54 (.next 9 29 42 (.next 9 29 62 (.next 23 47 32 (.next 23 47 36 (.next 23 55 12 (.next 23 55 64 (.next 29 65 34 (.next 35 55 44 (.next 33 65 14 (.next 37 45 66 (.next 37 65 50 (.next 43 51 60 (.next 43 67 16 (.next 43 67 24 (.next 45 61 10 (.next 45 61 26 (.next 47 63 52 (.next 47 63 56 (.next 51 55 20 (.next 51 63 40 (.next 61 65 18 (.next 61 65 38 (.next 63 67 48 (.next 5 45 30 (.next 13 37 6 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_2_0 : Mono 17 2 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 25 (.next 10 5 42 (.branch 20
    (.next 20 24 31 (.next 20 43 52 (.next 30 53 26 (.next 27 20 39 (.next 53 38 41 (.next 40 27 56 (.next 53 57 10 (.clash 10))))))))
    (.next 5 21 34 (.next 10 21 62 (.next 35 63 24 (.clash 24)))))))
    (.branch 12
    (.next 11 12 31 (.next 12 11 60 (.next 30 5 46 (.next 5 61 18 (.next 12 47 28 (.next 19 47 64 (.next 19 12 67 (.next 29 61 42 (.next 30 65 62 (.next 30 66 9 (.next 43 63 8 (.clash 8))))))))))))
    (.next 5 13 26 (.next 5 13 54 (.branch 28
    (.next 11 28 59 (.next 13 58 17 (.next 55 16 15 (.next 14 58 5 (.clash 5)))))
    (.next 5 29 22 (.next 5 29 66 (.next 13 29 46 (.next 27 47 8 (.next 27 47 60 (.next 29 61 6 (.next 29 61 42 (.next 43 47 16 (.next 43 67 20 (.next 43 67 52 (.next 47 55 24 (.next 47 55 32 (.next 55 67 48 (.next 5 21 34 (.next 7 23 36 (.next 5 21 50 (.next 5 33 62 (.next 7 51 40 (.next 7 51 64 (.next 7 55 56 (.next 5 61 18 (.next 5 65 14 (.next 7 67 44 (.next 5 65 58 (.next 9 25 38 (.next 9 41 30 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_2_1 : Mono 17 2 1 :=
  Cert.mono 1 (.branch 12
    (.branch 16
    (.next 12 16 31 (.next 12 16 55 (.next 54 5 46 (.next 12 47 8 (.next 9 30 33 (.next 16 32 47 (.clash 47)))))))
    (.next 5 17 22 (.next 5 17 58 (.next 59 12 11 (.next 23 12 27 (.next 26 5 34 (.next 35 12 47 (.next 10 46 61 (.next 23 60 15 (.next 14 46 17 (.clash 17)))))))))))
    (.next 5 13 50 (.next 5 13 62 (.branch 16
    (.next 51 16 7 (.next 16 51 24 (.next 16 63 36 (.next 37 6 21 (.next 20 51 40 (.next 25 41 34 (.next 35 63 16 (.clash 16))))))))
    (.next 5 17 22 (.next 5 17 58 (.next 13 17 30 (.next 13 17 54 (.next 23 55 32 (.next 23 55 48 (.next 31 51 36 (.next 31 51 52 (.next 49 53 14 (.next 49 53 38 (.next 59 63 8 (.next 59 63 24 (.next 5 33 10 (.next 5 37 42 (.next 9 13 34 (.next 9 13 46 (.next 9 33 26 (.next 11 47 60 (.next 11 63 28 (.next 11 63 44 (.next 15 27 20 (.next 15 27 56 (.next 13 29 18 (.next 15 31 40 (.next 17 25 6 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_3_0 : Mono 17 3 0 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 14 5 30 (.next 31 8 63 (.next 62 5 58 (.next 8 59 28 (.next 8 31 52 (.next 14 53 18 (.next 14 62 25 (.next 19 8 39 (.next 24 19 20 (.next 21 29 38 (.clash 38)))))))))))
    (.next 8 15 16 (.next 15 8 67 (.next 66 5 50 (.next 5 66 61 (.next 15 60 47 (.next 17 46 57 (.next 46 5 38 (.next 39 51 28 (.next 66 29 42 (.next 56 60 35 (.next 34 17 6 (.next 5 46 33 (.next 7 43 32 (.clash 32)))))))))))))))
    (.next 5 9 34 (.next 5 9 42 (.branch 14
    (.next 5 14 49 (.next 9 14 17 (.next 43 16 11 (.next 10 5 54 (.next 14 9 66 (.next 16 35 24 (.next 16 55 36 (.next 25 37 50 (.next 35 51 52 (.next 48 67 32 (.next 33 53 14 (.clash 14))))))))))))
    (.next 15 35 20 (.next 15 35 44 (.branch 18
    (.next 9 18 13 (.next 18 5 22 (.next 23 12 27 (.next 23 35 40 (.next 21 41 26 (.clash 26))))))
    (.next 15 19 32 (.next 15 19 52 (.next 19 43 56 (.next 33 45 22 (.next 33 45 30 (.next 45 53 38 (.next 45 53 66 (.next 5 33 46 (.next 9 53 62 (.next 15 31 48 (.next 15 47 40 (.next 15 47 60 (.next 15 63 24 (.next 15 67 16 (.next 19 23 36 (.next 17 25 6 (.next 17 33 26 (.next 19 39 12 (.next 17 37 54 (.next 17 37 58 (.next 17 57 50 (.next 17 61 10 (.next 19 63 28 (.next 19 63 64 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_3_1 : Mono 17 3 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 21 (.next 14 5 42 (.branch 64
    (.next 20 64 51 (.next 43 64 63 (.next 50 62 5 (.clash 5))))
    (.next 5 65 18 (.next 20 19 8 (.next 14 65 38 (.next 14 9 46 (.next 39 47 20 (.clash 20)))))))))
    (.branch 16
    (.next 15 16 39 (.next 16 15 64 (.next 5 38 29 (.next 5 65 18 (.next 28 15 8 (.next 9 38 57 (.next 19 56 23 (.next 16 28 59 (.next 22 58 5 (.clash 5))))))))))
    (.next 5 17 46 (.next 5 17 54 (.next 15 47 8 (.next 15 47 28 (.next 17 29 50 (.next 17 29 58 (.next 47 51 36 (.next 47 51 40 (.next 47 59 48 (.next 47 59 52 (.next 55 59 60 (.next 55 59 64 (.next 53 61 10 (.next 53 61 30 (.next 5 29 38 (.next 5 29 66 (.next 5 53 62 (.next 5 65 18 (.next 9 49 22 (.next 11 55 12 (.next 11 59 20 (.next 9 61 6 (.next 9 61 42 (.next 11 63 56 (.next 15 19 44 (.next 13 61 26 (.next 19 43 24 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_4_0 : Mono 17 4 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 57 (.next 10 5 26 (.branch 12
    (.next 12 27 32 (.next 12 56 31 (.next 12 56 43 (.next 30 33 46 (.next 42 33 62 (.next 47 63 12 (.clash 12)))))))
    (.next 5 13 18 (.next 19 56 7 (.next 13 10 29 (.next 19 27 52 (.next 28 19 20 (.next 21 53 6 (.clash 6))))))))))
    (.branch 12
    (.next 11 12 39 (.next 38 5 34 (.next 35 12 51 (.next 5 38 65 (.next 11 35 44 (.next 45 50 9 (.next 8 64 27 (.next 26 38 45 (.clash 45)))))))))
    (.next 5 13 18 (.next 5 13 58 (.branch 44
    (.next 11 44 35 (.next 19 44 51 (.next 34 50 13 (.clash 13))))
    (.next 5 45 22 (.next 5 45 62 (.next 11 63 16 (.next 11 63 52 (.next 13 45 54 (.next 13 45 66 (.next 19 55 32 (.next 19 55 36 (.next 19 67 20 (.next 19 67 28 (.next 21 53 6 (.next 23 55 24 (.next 21 53 50 (.next 23 55 60 (.next 23 59 64 (.next 21 61 14 (.next 23 67 48 (.next 29 33 42 (.next 29 53 34 (.next 33 53 30 (.next 33 53 46 (.next 35 63 40 (.next 35 63 56 (.next 43 55 8 (.next 41 53 26 (.next 45 61 38 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_4_1 : Mono 17 4 1 :=
  Cert.mono 1 (.branch 18
    (.next 5 18 41 (.next 18 5 30 (.branch 20
    (.next 20 31 64 (.next 31 20 63 (.next 62 5 50 (.next 5 65 10 (.next 11 51 40 (.clash 40))))))
    (.next 5 21 26 (.next 21 18 13 (.next 12 40 27 (.clash 27)))))))
    (.branch 20
    (.next 19 20 11 (.next 20 19 12 (.next 5 10 65 (.next 20 64 31 (.next 20 64 63 (.next 62 13 42 (.next 64 43 60 (.next 5 62 25 (.next 10 61 22 (.next 23 24 15 (.next 14 30 61 (.clash 61))))))))))))
    (.next 5 21 26 (.next 5 21 34 (.next 19 35 8 (.next 19 35 52 (.branch 58
    (.next 5 58 33 (.next 9 58 65 (.next 58 9 14 (.next 53 58 17 (.next 16 64 55 (.next 21 54 41 (.next 40 15 24 (.next 27 64 43 (.next 25 54 49 (.next 32 15 56 (.next 48 35 36 (.next 37 57 42 (.clash 42)))))))))))))
    (.next 19 59 28 (.next 19 59 60 (.next 27 59 12 (.next 27 59 40 (.next 35 59 36 (.next 35 59 48 (.next 37 61 14 (.next 37 61 30 (.next 41 49 38 (.next 41 53 10 (.next 41 53 50 (.next 49 53 6 (.next 49 53 22 (.next 7 11 24 (.next 5 25 62 (.next 7 31 56 (.next 7 51 64 (.next 5 61 66 (.next 11 27 16 (.next 13 53 42 (.next 13 57 54 (.next 15 63 32 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_5_0 : Mono 17 5 0 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 17 (.next 14 5 62 (.branch 20
    (.next 16 20 55 (.next 16 20 67 (.next 66 5 18 (.next 20 19 32 (.next 33 14 25 (.next 24 63 52 (.next 63 20 31 (.next 54 5 38 (.next 39 63 40 (.next 53 30 57 (.next 14 41 6 (.next 7 39 56 (.clash 56)))))))))))))
    (.next 5 21 46 (.next 21 14 9 (.next 8 47 40 (.next 8 63 44 (.next 14 45 18 (.next 14 21 50 (.next 19 8 31 (.next 19 51 24 (.next 47 8 23 (.next 25 22 29 (.next 30 41 26 (.next 27 51 28 (.clash 28))))))))))))))))
    (.branch 18
    (.next 5 18 57 (.next 15 56 23 (.next 18 5 66 (.next 22 5 34 (.next 35 67 60 (.next 56 15 36 (.next 37 61 18 (.clash 18))))))))
    (.next 15 19 28 (.next 15 19 44 (.next 5 29 38 (.next 5 29 54 (.next 5 45 26 (.next 5 45 42 (.next 15 27 48 (.next 15 27 64 (.next 15 39 52 (.next 15 43 24 (.next 15 43 32 (.next 25 29 6 (.next 25 29 22 (.next 27 55 8 (.next 25 53 62 (.next 25 53 66 (.next 25 65 30 (.next 25 65 46 (.next 31 63 12 (.next 31 63 20 (.next 39 63 40 (.next 41 45 50 (.next 43 55 60 (.next 41 65 34 (.next 43 67 36 (.next 47 63 56 (.next 49 57 10 (.next 49 61 58 (.next 55 67 16 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_5_1 : Mono 17 5 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 14 5 42 (.next 43 8 23 (.next 22 5 58 (.next 43 59 44 (.next 14 22 45 (.clash 45))))))
    (.next 15 8 39 (.next 38 5 66 (.next 67 8 47 (.next 5 38 25 (.next 8 24 23 (.next 22 46 65 (.next 22 5 58 (.next 24 64 59 (.clash 59))))))))))
    (.next 5 9 26 (.next 5 9 34 (.branch 12
    (.next 27 12 39 (.next 35 12 43 (.next 38 42 61 (.next 60 35 56 (.next 5 57 42 (.clash 42))))))
    (.next 5 13 10 (.next 9 13 54 (.next 9 13 62 (.next 11 27 32 (.next 11 27 64 (.next 9 33 14 (.next 9 33 38 (.next 11 63 20 (.next 11 63 52 (.next 15 35 40 (.next 15 35 48 (.next 15 55 24 (.next 15 55 28 (.next 21 29 42 (.next 21 29 66 (.next 21 49 58 (.next 25 33 46 (.next 25 33 50 (.next 27 59 36 (.next 27 63 44 (.next 29 49 22 (.next 33 41 6 (.next 39 43 60 (.next 39 51 56 (.next 37 65 30 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_6_0 : Mono 17 6 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 21 (.next 10 5 66 (.branch 28
    (.next 20 28 47 (.next 28 67 36 (.next 46 37 54 (.next 10 37 14 (.next 15 55 20 (.clash 20))))))
    (.next 5 29 58 (.next 20 59 8 (.next 9 29 22 (.next 10 29 54 (.next 20 55 24 (.next 23 67 56 (.next 25 57 10 (.clash 10)))))))))))
    (.branch 18
    (.next 5 18 33 (.next 18 5 26 (.next 32 11 40 (.next 5 41 34 (.next 41 18 9 (.next 8 35 64 (.next 65 18 13 (.next 18 41 62 (.next 27 12 59 (.next 58 5 42 (.next 43 63 12 (.clash 12))))))))))))
    (.next 11 19 12 (.next 11 19 64 (.branch 54
    (.next 5 54 57 (.next 13 54 17 (.next 16 56 43 (.next 56 11 24 (.next 25 65 42 (.clash 42))))))
    (.next 11 55 28 (.next 11 55 60 (.next 13 29 6 (.next 13 29 50 (.next 13 61 26 (.next 13 61 58 (.next 19 27 32 (.next 19 59 44 (.next 19 59 48 (.next 27 51 36 (.next 27 51 56 (.next 29 37 62 (.next 29 37 66 (.next 29 65 38 (.next 33 45 14 (.next 37 45 34 (.next 37 49 22 (.next 37 49 30 (.next 39 55 8 (.next 39 67 24 (.next 37 65 46 (.next 47 51 52 (.next 47 59 16 (.next 47 59 40 (.next 49 61 42 (.next 7 39 20 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_6_1 : Mono 17 6 1 :=
  Cert.mono 1 (.branch 18
    (.next 5 18 61 (.next 18 5 30 (.branch 64
    (.next 31 64 39 (.next 64 31 52 (.next 60 64 15 (.next 5 38 57 (.next 53 14 21 (.next 20 56 31 (.clash 31)))))))
    (.next 5 65 26 (.next 5 65 34 (.next 18 65 62 (.next 27 60 39 (.next 31 35 48 (.next 49 38 29 (.next 35 63 28 (.clash 28)))))))))))
    (.branch 36
    (.next 19 36 11 (.next 5 10 29 (.branch 48
    (.next 48 19 8 (.next 28 48 47 (.next 46 5 54 (.next 46 9 62 (.next 55 63 48 (.clash 48))))))
    (.next 5 49 22 (.next 23 28 15 (.next 14 49 26 (.next 19 27 20 (.next 21 10 25 (.next 21 14 53 (.next 24 52 19 (.clash 19)))))))))))
    (.next 5 37 50 (.next 5 37 62 (.next 19 63 56 (.next 19 63 64 (.next 5 57 38 (.next 5 57 66 (.next 5 65 26 (.next 5 65 34 (.next 19 27 20 (.next 19 67 24 (.next 19 67 52 (.next 21 25 10 (.next 21 25 46 (.next 21 53 14 (.next 21 53 58 (.next 21 57 30 (.next 21 57 54 (.next 27 39 32 (.next 27 39 60 (.next 27 47 16 (.next 27 51 44 (.next 27 67 28 (.next 29 33 22 (.next 31 35 48 (.next 35 55 8 (.next 37 53 6 (.next 55 59 12 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_7_0 : Mono 17 7 0 :=
  Cert.mono 1 (.branch 8
    (.branch 16
    (.next 8 16 35 (.next 34 5 62 (.next 63 16 39 (.next 5 38 25 (.next 5 34 29 (.next 8 24 15 (.next 8 63 36 (.next 14 34 57 (.next 14 37 50 (.next 16 28 11 (.next 16 63 44 (.next 45 10 21 (.next 20 56 51 (.clash 51))))))))))))))
    (.next 5 17 50 (.next 5 17 54 (.next 8 51 40 (.next 51 8 59 (.next 5 58 37 (.next 8 36 27 (.next 36 55 12 (.next 13 41 26 (.clash 26))))))))))
    (.next 5 9 18 (.next 5 9 46 (.branch 16
    (.next 16 47 12 (.next 47 16 31 (.next 5 13 42 (.next 9 30 33 (.next 16 32 43 (.clash 43))))))
    (.next 5 17 50 (.next 5 17 54 (.next 9 17 22 (.next 9 17 34 (.next 19 23 52 (.next 19 23 64 (.next 17 65 6 (.next 17 65 58 (.next 23 59 24 (.next 23 59 32 (.next 25 53 10 (.next 33 65 14 (.next 33 65 62 (.next 51 59 40 (.next 51 63 20 (.next 51 63 56 (.next 53 57 26 (.next 55 59 28 (.next 53 57 42 (.next 55 59 48 (.next 57 65 30 (.next 7 19 12 (.next 7 19 60 (.next 7 23 44 (.next 5 25 38 (.next 7 31 36 (.next 5 53 66 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_7_1 : Mono 17 7 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 25 (.next 8 24 31 (.next 14 30 33 (.next 30 5 18 (.next 24 19 20 (.next 21 30 53 (.next 32 52 19 (.clash 19))))))))
    (.next 8 15 36 (.next 15 8 55 (.next 5 37 18 (.next 5 37 30 (.next 8 19 12 (.next 15 31 48 (.next 13 49 54 (.clash 54)))))))))
    (.next 5 9 50 (.next 5 9 62 (.branch 24
    (.next 51 24 19 (.next 18 9 66 (.next 63 67 24 (.clash 24))))
    (.next 5 25 14 (.next 5 25 42 (.next 9 25 30 (.next 9 25 46 (.next 15 31 32 (.next 15 31 48 (.next 25 33 66 (.next 31 43 20 (.next 31 43 52 (.next 31 51 16 (.next 31 51 44 (.next 33 45 38 (.next 33 45 54 (.next 33 53 18 (.next 39 43 64 (.next 47 55 60 (.next 45 65 22 (.next 45 65 26 (.next 49 53 10 (.next 53 65 6 (.next 7 23 12 (.next 7 51 36 (.next 5 53 34 (.next 7 55 40 (.next 11 51 28 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_8_0 : Mono 17 8 0 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 37 (.next 8 36 19 (.next 14 18 65 (.next 14 5 46 (.next 47 8 39 (.next 38 5 50 (.next 47 51 64 (.clash 64))))))))
    (.next 8 15 60 (.next 15 8 59 (.next 5 58 45 (.next 15 44 27 (.next 26 5 22 (.next 23 44 43 (.next 26 61 34 (.next 44 35 24 (.next 25 61 42 (.clash 42)))))))))))
    (.next 5 9 22 (.next 5 9 26 (.branch 16
    (.next 23 16 7 (.next 9 6 45 (.next 27 44 15 (.next 14 5 46 (.next 14 9 58 (.next 16 59 20 (.next 23 47 48 (.next 21 49 6 (.clash 6)))))))))
    (.next 5 17 34 (.next 5 17 66 (.next 9 17 42 (.next 9 17 50 (.next 23 35 12 (.next 23 35 64 (.next 23 43 28 (.next 23 43 44 (.next 23 51 32 (.next 23 51 36 (.next 27 35 48 (.next 27 35 60 (.next 27 51 20 (.next 29 37 54 (.next 29 49 18 (.next 29 49 38 (.next 35 39 24 (.next 35 55 40 (.next 33 65 58 (.next 39 51 56 (.next 37 57 30 (.next 37 57 62 (.next 37 61 6 (.next 37 61 10 (.next 41 45 14 (.next 43 59 52 (.next 49 57 46 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_8_1 : Mono 17 8 1 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 5 18 13 (.next 18 5 30 (.next 8 31 36 (.next 18 37 62 (.next 31 63 44 (.next 37 18 33 (.next 32 31 56 (.next 63 12 39 (.next 38 5 66 (.next 45 38 41 (.next 40 31 60 (.next 45 57 42 (.next 67 32 55 (.next 5 54 21 (.next 38 61 6 (.next 7 43 20 (.clash 20)))))))))))))))))
    (.next 8 19 44 (.next 19 8 27 (.next 26 5 34 (.next 35 8 39 (.next 45 38 41 (.next 40 19 52 (.next 5 53 38 (.clash 38)))))))))
    (.next 5 9 14 (.next 5 9 42 (.branch 64
    (.next 43 64 7 (.next 9 6 41 (.next 15 40 19 (.next 18 9 26 (.next 18 5 30 (.next 27 31 64 (.clash 64)))))))
    (.next 5 65 22 (.next 5 65 58 (.next 9 65 34 (.next 9 65 38 (.next 15 35 24 (.next 15 35 60 (.next 15 59 36 (.next 23 35 44 (.next 23 43 16 (.next 25 37 54 (.next 25 65 46 (.next 25 65 62 (.next 35 59 12 (.next 39 59 28 (.next 39 59 32 (.next 47 55 20 (.next 55 63 56 (.next 5 13 18 (.next 5 13 30 (.next 5 61 10 (.next 11 39 40 (.next 9 41 6 (.next 9 45 26 (.next 11 47 52 (.next 9 57 66 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_9_0 : Mono 17 9 0 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 21 (.next 14 5 38 (.branch 18
    (.next 5 18 29 (.next 14 18 61 (.next 60 39 12 (.next 18 13 46 (.next 28 60 47 (.clash 47))))))
    (.next 19 39 64 (.next 65 14 17 (.next 20 19 48 (.next 49 65 58 (.next 59 16 67 (.next 5 49 66 (.clash 66))))))))))
    (.branch 18
    (.next 5 18 29 (.next 15 28 63 (.next 18 5 50 (.next 18 62 37 (.next 36 51 20 (.next 21 18 49 (.next 62 5 30 (.next 36 48 11 (.next 36 31 60 (.next 61 10 41 (.next 51 40 47 (.next 46 62 21 (.clash 21)))))))))))))
    (.next 15 19 56 (.next 15 19 60 (.branch 30
    (.next 57 30 9 (.next 15 8 63 (.next 30 62 5 (.clash 5))))
    (.next 15 31 44 (.next 19 31 24 (.next 19 31 32 (.next 25 45 10 (.next 25 45 62 (.next 31 63 40 (.next 33 45 38 (.next 33 45 50 (.next 33 61 26 (.next 41 61 58 (.next 11 27 36 (.next 11 27 48 (.next 11 51 12 (.next 11 51 16 (.next 15 39 20 (.next 13 57 6 (.next 13 57 66 (.next 15 63 8 (.next 15 63 28 (.next 13 61 42 (.next 17 25 46 (.next 19 39 64 (.next 19 47 52 (.next 17 57 54 (.next 25 37 22 (.next 25 37 34 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_9_1 : Mono 17 9 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 61 (.next 14 5 42 (.branch 18
    (.next 14 18 21 (.next 14 18 33 (.next 18 5 30 (.next 20 31 44 (.next 32 43 28 (.next 29 45 18 (.clash 18)))))))
    (.next 19 60 35 (.next 19 43 48 (.next 19 43 52 (.next 49 14 25 (.next 24 60 67 (.next 34 53 46 (.next 34 66 13 (.next 47 12 39 (.next 38 66 5 (.clash 5)))))))))))))
    (.branch 16
    (.next 15 16 51 (.next 50 5 62 (.next 5 50 21 (.next 15 20 19 (.next 16 63 40 (.next 18 50 41 (.clash 41)))))))
    (.next 5 17 38 (.next 5 17 66 (.branch 24
    (.next 15 24 59 (.next 58 5 22 (.next 23 67 52 (.next 24 67 60 (.next 53 61 58 (.clash 58))))))
    (.next 17 25 22 (.next 17 25 54 (.next 23 39 40 (.next 23 39 60 (.next 23 67 28 (.next 23 67 52 (.next 25 29 62 (.next 25 53 34 (.next 25 53 46 (.next 25 61 30 (.next 31 63 12 (.next 31 63 36 (.next 37 41 26 (.next 39 47 32 (.next 37 61 18 (.next 47 55 48 (.next 49 53 42 (.next 53 61 58 (.next 63 67 44 (.next 63 67 56 (.next 15 19 20 (.next 13 21 6 (.next 13 45 50 (.next 15 47 64 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_10_0 : Mono 17 10 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 17 (.next 10 5 30 (.branch 60
    (.next 16 60 27 (.next 60 31 20 (.next 26 5 38 (.next 39 60 47 (.next 39 16 55 (.next 46 54 21 (.clash 21)))))))
    (.next 5 61 34 (.next 5 61 58 (.next 10 61 18 (.next 19 35 20 (.next 21 10 29 (.next 28 35 24 (.next 25 10 41 (.next 31 59 40 (.clash 40))))))))))))
    (.branch 24
    (.next 11 24 15 (.next 14 5 18 (.next 11 19 44 (.next 11 19 60 (.next 14 61 54 (.next 55 24 63 (.next 62 45 58 (.next 59 24 67 (.next 62 66 5 (.clash 5))))))))))
    (.next 5 25 22 (.next 5 25 46 (.branch 54
    (.next 5 54 33 (.next 25 54 9 (.next 8 32 19 (.next 8 23 48 (.next 18 5 14 (.next 15 32 27 (.next 18 26 49 (.clash 49))))))))
    (.next 23 55 12 (.next 23 55 28 (.next 25 29 34 (.next 25 29 50 (.next 35 47 16 (.next 35 47 64 (.next 47 55 20 (.next 47 55 56 (.next 57 65 6 (.next 5 13 62 (.next 5 13 66 (.next 5 17 30 (.next 7 23 52 (.next 7 51 8 (.next 7 51 36 (.next 5 53 26 (.next 5 53 38 (.next 11 51 32 (.next 9 65 14 (.next 13 21 42 (.next 13 37 58 (.next 15 55 60 (.next 23 39 40 (.next 23 39 44 (.next 23 43 48 (.next 21 53 18 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_10_1 : Mono 17 10 1 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 5 18 33 (.next 8 32 23 (.next 18 22 45 (.next 18 22 49 (.next 18 5 30 (.next 22 5 58 (.next 44 59 24 (.next 25 22 53 (.next 31 48 47 (.next 52 59 28 (.next 46 29 34 (.next 35 59 44 (.clash 44)))))))))))))
    (.next 8 19 40 (.next 19 8 39 (.next 38 5 66 (.next 5 38 49 (.next 8 48 59 (.next 58 41 14 (.next 15 67 8 (.clash 8)))))))))
    (.next 5 9 46 (.next 5 9 54 (.branch 42
    (.next 9 42 37 (.next 42 5 14 (.next 15 36 51 (.next 15 55 16 (.next 17 50 57 (.next 42 9 34 (.next 35 47 56 (.clash 56))))))))
    (.next 43 47 12 (.next 43 47 16 (.next 43 55 20 (.next 5 13 22 (.next 5 13 58 (.next 5 17 26 (.next 5 17 34 (.next 27 47 52 (.next 27 59 48 (.next 35 43 36 (.next 35 47 28 (.next 35 47 56 (.next 35 59 24 (.next 35 59 44 (.next 45 49 18 (.next 45 57 30 (.next 45 57 38 (.next 49 57 6 (.next 53 57 10 (.next 7 23 32 (.next 5 45 14 (.next 5 49 66 (.next 7 55 64 (.next 11 23 40 (.next 13 41 50 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_11_0 : Mono 17 11 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 33 (.next 10 5 22 (.branch 18
    (.next 10 18 25 (.next 10 18 37 (.next 36 23 8 (.next 18 5 34 (.next 18 9 42 (.next 24 35 20 (.next 23 43 56 (.next 21 57 18 (.clash 18)))))))))
    (.next 19 23 12 (.next 19 23 44 (.next 19 32 51 (.next 50 5 26 (.next 27 32 67 (.next 50 13 30 (.next 32 31 40 (.next 41 45 58 (.next 59 32 47 (.next 46 66 13 (.clash 13))))))))))))))
    (.branch 16
    (.next 11 16 27 (.next 16 11 64 (.next 26 5 50 (.next 5 26 41 (.next 16 51 20 (.next 16 40 55 (.next 21 65 54 (.clash 54))))))))
    (.next 5 17 38 (.next 5 17 42 (.branch 60
    (.next 39 60 7 (.next 6 17 46 (.next 11 47 40 (.next 17 6 37 (.next 43 60 23 (.next 36 11 24 (.next 25 41 22 (.clash 22))))))))
    (.next 5 61 30 (.next 5 61 54 (.next 17 61 14 (.next 17 61 34 (.next 31 35 52 (.next 31 35 64 (.next 31 39 44 (.next 31 39 48 (.next 35 43 20 (.next 35 43 24 (.next 43 55 12 (.next 49 53 22 (.next 5 45 66 (.next 5 49 18 (.next 5 53 46 (.next 5 53 62 (.next 11 19 36 (.next 11 23 32 (.next 11 47 40 (.next 11 47 56 (.next 15 39 28 (.next 13 53 6 (.next 13 65 58 (.next 17 21 50 (.next 19 43 8 (.next 17 65 26 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_11_1 : Mono 17 11 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 29 (.next 8 28 39 (.next 14 5 42 (.next 38 5 66 (.next 43 67 8 (.clash 8))))))
    (.next 8 15 44 (.next 15 8 51 (.next 50 5 62 (.next 5 50 33 (.next 15 63 24 (.next 15 32 67 (.next 25 45 54 (.next 55 8 27 (.next 26 66 45 (.clash 45)))))))))))
    (.next 5 9 18 (.next 5 9 30 (.branch 54
    (.next 5 54 37 (.next 9 54 17 (.next 31 16 43 (.next 36 19 48 (.next 42 49 58 (.next 42 9 66 (.next 59 67 16 (.clash 16))))))))
    (.next 19 55 12 (.next 19 55 60 (.next 31 55 24 (.next 31 55 44 (.next 5 13 38 (.next 5 13 66 (.next 9 45 14 (.next 9 45 50 (.next 13 45 10 (.next 13 45 42 (.next 15 55 40 (.next 15 55 56 (.next 15 67 32 (.next 25 41 58 (.next 31 43 16 (.next 33 41 26 (.next 33 41 46 (.next 33 57 6 (.next 39 47 52 (.next 43 51 64 (.next 43 59 48 (.next 45 53 34 (.next 47 55 36 (.next 45 65 62 (.next 59 63 28 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_12_0 : Mono 17 12 0 :=
  Cert.mono 1 (.branch 8
    (.branch 12
    (.next 8 12 27 (.next 8 12 43 (.next 5 26 29 (.next 8 28 19 (.next 18 5 62 (.next 28 63 48 (.next 49 26 33 (.next 32 63 56 (.next 63 12 39 (.next 42 57 54 (.next 57 38 45 (.next 44 55 64 (.next 49 65 18 (.clash 18))))))))))))))
    (.next 5 13 46 (.next 5 13 50 (.next 8 47 16 (.next 8 51 56 (.next 13 17 6 (.next 17 57 34 (.next 7 8 19 (.next 5 18 25 (.next 7 35 40 (.next 5 41 22 (.next 8 24 23 (.clash 23)))))))))))))
    (.next 5 9 58 (.next 5 9 66 (.branch 12
    (.next 67 12 11 (.next 12 59 24 (.next 12 67 36 (.next 25 10 33 (.next 25 37 6 (.next 32 67 44 (.next 32 7 56 (.next 37 45 62 (.next 63 12 39 (.next 45 57 38 (.clash 38)))))))))))
    (.next 5 13 46 (.next 5 13 50 (.next 9 13 26 (.next 9 13 42 (.next 27 59 36 (.next 27 59 40 (.next 43 47 20 (.next 43 51 44 (.next 43 51 60 (.next 43 59 16 (.next 43 59 48 (.next 41 61 54 (.next 47 67 24 (.next 51 59 28 (.next 51 59 64 (.next 49 65 18 (.next 61 65 6 (.next 61 65 14 (.next 5 25 62 (.next 5 37 30 (.next 5 37 34 (.next 5 41 22 (.next 5 49 10 (.next 5 49 38 (.next 7 63 32 (.next 7 63 56 (.next 11 27 52 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_12_1 : Mono 17 12 1 :=
  Cert.mono 1 (.branch 18
    (.next 5 18 53 (.next 18 5 30 (.branch 8
    (.next 8 31 16 (.next 8 52 27 (.next 8 52 63 (.next 17 62 33 (.next 32 31 20 (.next 21 62 37 (.next 26 5 34 (.next 36 31 24 (.next 25 62 57 (.next 31 35 56 (.clash 56)))))))))))
    (.next 9 18 37 (.next 18 9 46 (.next 31 47 32 (.next 33 18 41 (.next 36 40 11 (.next 47 40 39 (.next 40 31 48 (.next 49 10 45 (.next 44 31 60 (.next 49 61 38 (.clash 38))))))))))))))
    (.branch 26
    (.next 5 26 61 (.next 26 5 34 (.branch 28
    (.next 28 19 48 (.next 28 60 47 (.next 28 60 51 (.next 35 28 43 (.next 42 50 57 (.next 46 5 54 (.next 56 55 44 (.next 49 42 65 (.next 56 64 39 (.next 5 45 38 (.clash 38)))))))))))
    (.next 5 29 22 (.next 23 60 31 (.next 23 35 8 (.next 26 9 62 (.next 30 9 38 (.next 29 26 49 (.next 39 48 55 (.next 54 5 46 (.next 47 63 48 (.clash 48)))))))))))))
    (.next 19 27 28 (.next 19 27 48 (.next 5 29 22 (.next 5 29 58 (.branch 44
    (.next 59 44 11 (.next 19 44 43 (.next 23 44 31 (.next 44 19 20 (.next 21 10 61 (.next 29 42 25 (.next 27 60 35 (.next 24 23 56 (.next 30 34 57 (.clash 57))))))))))
    (.next 5 45 38 (.next 5 45 66 (.next 23 39 32 (.next 45 49 10 (.next 59 67 52 (.next 5 53 30 (.next 11 19 24 (.next 11 19 64 (.next 11 23 16 (.next 17 25 46 (.next 17 33 42 (.next 17 33 62 (.next 19 43 20 (.next 19 47 8 (.next 19 47 36 (.next 17 65 34 (.next 17 65 50 (.next 23 31 60 (.next 21 37 54 (.next 21 61 6 (.next 23 63 56 (.next 31 67 40 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_13_0 : Mono 17 13 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 65 (.next 10 5 62 (.branch 16
    (.next 16 63 28 (.next 16 64 31 (.next 29 10 25 (.next 24 63 36 (.next 30 5 38 (.next 39 16 35 (.next 34 37 58 (.next 39 59 64 (.clash 64)))))))))
    (.next 5 17 26 (.next 27 64 7 (.next 10 17 46 (.next 17 6 57 (.next 27 47 56 (.clash 56)))))))))
    (.branch 12
    (.next 11 12 55 (.next 12 11 20 (.next 54 5 22 (.next 23 12 63 (.next 62 21 26 (.next 5 54 49 (.next 12 23 8 (.next 11 27 32 (.next 9 33 46 (.next 11 47 48 (.clash 48)))))))))))
    (.next 5 13 30 (.next 5 13 38 (.branch 48
    (.next 11 48 47 (.next 39 48 15 (.next 14 46 53 (.next 14 46 65 (.next 31 64 23 (.next 22 13 62 (.next 46 13 26 (.next 27 63 52 (.clash 52)))))))))
    (.next 5 49 22 (.next 5 49 54 (.next 11 23 40 (.next 11 23 52 (.next 11 55 20 (.next 13 49 6 (.next 13 49 34 (.next 13 53 58 (.next 13 53 66 (.next 23 31 16 (.next 23 31 64 (.next 21 49 42 (.next 21 53 26 (.next 21 53 62 (.next 23 63 8 (.next 21 65 18 (.next 21 65 50 (.next 31 35 60 (.next 31 55 32 (.next 31 55 56 (.next 33 49 14 (.next 35 55 28 (.next 35 55 44 (.next 35 59 36 (.next 43 55 24 (.next 53 65 46 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_13_1 : Mono 17 13 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 65 (.next 8 64 23 (.next 8 64 51 (.next 14 5 42 (.next 22 5 58 (.next 59 64 47 (.next 50 5 62 (.next 59 8 55 (.next 5 46 25 (.next 43 24 11 (.next 8 63 48 (.next 10 54 49 (.clash 49)))))))))))))
    (.next 8 15 48 (.next 15 8 63 (.next 5 62 45 (.next 5 49 26 (.next 15 44 11 (.next 8 27 20 (.next 15 27 32 (.next 21 33 10 (.clash 10))))))))))
    (.next 5 9 38 (.next 5 9 66 (.branch 48
    (.next 67 48 7 (.next 9 6 21 (.next 20 48 39 (.clash 39))))
    (.next 5 49 26 (.next 5 49 34 (.next 9 49 14 (.next 9 49 62 (.next 15 27 32 (.next 15 67 52 (.next 15 67 56 (.next 27 63 12 (.next 27 63 64 (.next 35 63 20 (.next 35 63 24 (.next 39 63 40 (.next 41 49 22 (.next 41 49 46 (.next 47 67 36 (.next 49 57 10 (.next 49 57 54 (.next 5 37 58 (.next 5 65 42 (.next 11 15 16 (.next 11 15 44 (.next 9 21 6 (.next 11 43 60 (.next 9 65 50 (.next 13 53 18 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_14_0 : Mono 17 14 0 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 5 18 45 (.next 8 44 43 (.next 18 5 38 (.next 18 42 53 (.next 52 39 20 (.next 39 8 27 (.next 26 42 21 (.clash 21))))))))
    (.next 19 8 67 (.next 66 5 26 (.next 8 27 16 (.next 19 27 28 (.next 17 29 22 (.next 17 66 41 (.next 23 27 40 (.clash 40)))))))))
    (.next 5 9 14 (.next 5 9 54 (.branch 24
    (.next 15 24 31 (.next 30 5 22 (.next 23 24 39 (.next 24 55 64 (.next 30 38 41 (.next 40 23 32 (.next 33 65 30 (.clash 30))))))))
    (.next 5 25 50 (.next 5 25 58 (.next 9 25 18 (.next 9 25 66 (.next 15 51 40 (.next 15 51 52 (.next 15 67 56 (.next 19 59 60 (.next 19 59 64 (.next 25 61 30 (.next 25 65 34 (.next 31 55 16 (.next 31 67 20 (.next 31 67 44 (.next 45 61 6 (.next 45 65 22 (.next 53 61 46 (.next 55 67 28 (.next 55 67 32 (.next 57 65 38 (.next 57 65 62 (.next 7 19 36 (.next 5 37 42 (.next 7 43 48 (.next 7 59 12 (.next 9 17 26 (.next 17 41 10 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_14_1 : Mono 17 14 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 49 (.next 14 5 42 (.branch 8
    (.next 8 43 32 (.next 8 48 67 (.next 43 8 19 (.next 18 66 61 (.next 43 60 31 (.next 30 66 33 (.clash 33)))))))
    (.next 14 9 6 (.next 7 48 63 (.next 9 14 17 (.next 9 62 45 (.next 16 48 31 (.next 30 9 50 (.next 43 51 44 (.clash 44)))))))))))
    (.branch 16
    (.next 15 16 7 (.next 16 15 8 (.branch 26
    (.next 9 26 57 (.next 16 56 35 (.next 26 34 5 (.clash 5))))
    (.next 16 27 20 (.next 21 6 25 (.next 5 21 10 (.next 11 15 24 (.clash 24))))))))
    (.next 5 17 50 (.next 5 17 62 (.next 15 63 64 (.branch 20
    (.next 20 63 12 (.next 15 20 39 (.next 13 65 38 (.clash 38))))
    (.next 5 21 10 (.next 11 15 24 (.next 11 15 56 (.next 11 63 32 (.next 11 63 40 (.next 17 21 26 (.next 17 21 58 (.next 17 57 34 (.next 17 57 38 (.next 21 25 6 (.next 21 25 30 (.next 21 57 66 (.next 27 35 36 (.next 27 39 48 (.next 27 51 28 (.next 29 41 22 (.next 31 51 8 (.next 29 65 42 (.next 29 65 46 (.next 35 51 12 (.next 39 59 60 (.next 37 65 18 (.next 43 51 44 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_15_0 : Mono 17 15 0 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 61 (.next 8 60 31 (.next 8 60 43 (.next 14 5 26 (.next 14 42 65 (.next 27 64 63 (.next 30 5 58 (.next 59 60 39 (.next 38 62 5 (.clash 5))))))))))
    (.next 8 15 40 (.next 15 8 35 (.branch 64
    (.next 8 64 47 (.next 15 64 43 (.next 46 41 30 (.next 31 64 55 (.next 34 42 45 (.next 41 54 57 (.next 44 56 31 (.clash 31))))))))
    (.next 5 65 22 (.next 5 65 50 (.next 15 51 28 (.next 23 8 19 (.next 18 34 29 (.clash 29))))))))))
    (.next 5 9 38 (.next 5 9 62 (.branch 54
    (.next 5 54 37 (.next 9 54 17 (.next 39 16 11 (.next 10 5 46 (.next 16 36 51 (.next 47 16 23 (.next 22 50 5 (.clash 5))))))))
    (.next 39 55 40 (.next 39 55 56 (.next 55 63 20 (.next 55 63 28 (.next 5 21 18 (.next 5 21 42 (.next 5 29 10 (.next 5 29 46 (.next 11 19 48 (.next 11 39 16 (.next 11 39 32 (.next 9 41 14 (.next 9 41 34 (.next 9 57 22 (.next 11 63 12 (.next 13 17 26 (.next 13 17 66 (.next 15 23 24 (.next 15 27 60 (.next 15 43 36 (.next 13 41 58 (.next 15 43 64 (.next 15 59 52 (.next 13 61 50 (.next 17 37 30 (.next 19 55 44 (.next 21 25 6 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_15_1 : Mono 17 15 1 :=
  Cert.mono 1 (.branch 12
    (.branch 18
    (.next 5 18 49 (.next 12 48 11 (.next 12 48 35 (.next 18 5 30 (.next 5 10 37 (.next 10 18 33 (.next 10 18 61 (.next 31 60 51 (.next 32 36 59 (.next 34 58 41 (.next 40 31 56 (.next 50 5 62 (.next 48 63 64 (.next 57 65 34 (.clash 34)))))))))))))))
    (.next 19 12 63 (.next 62 5 50 (.next 19 51 28 (.next 19 51 52 (.next 29 62 37 (.next 36 51 32 (.next 33 53 62 (.clash 62)))))))))
    (.next 5 13 46 (.next 5 13 54 (.branch 8
    (.next 8 47 16 (.next 13 17 22 (.next 55 8 19 (.next 18 13 62 (.next 23 63 8 (.clash 8))))))
    (.next 9 13 6 (.next 9 13 58 (.next 55 59 16 (.next 55 59 44 (.next 7 55 48 (.next 9 17 50 (.next 9 49 38 (.next 9 49 42 (.next 13 17 22 (.next 13 45 18 (.next 13 45 62 (.next 13 49 10 (.next 13 49 34 (.next 19 51 28 (.next 19 51 52 (.next 19 55 64 (.next 23 63 40 (.next 35 47 20 (.next 35 47 36 (.next 35 59 60 (.next 39 47 56 (.next 37 53 66 (.next 39 63 32 (.next 41 57 30 (.next 57 65 14 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_16_0 : Mono 17 16 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 45 (.next 10 5 14 (.branch 24
    (.next 15 24 67 (.next 24 15 36 (.next 24 44 31 (.next 30 37 54 (.next 30 66 33 (.next 32 44 59 (.next 55 24 39 (.next 38 58 5 (.clash 5)))))))))
    (.next 10 25 22 (.next 44 23 8 (.next 25 10 17 (.next 23 44 67 (.next 5 9 30 (.next 15 16 27 (.next 16 31 56 (.next 26 66 57 (.clash 57))))))))))))
    (.branch 46
    (.next 5 46 57 (.next 11 56 19 (.next 18 5 54 (.next 46 5 34 (.next 56 55 44 (.next 5 45 14 (.next 5 18 65 (.next 15 35 64 (.clash 64)))))))))
    (.next 11 47 20 (.next 11 47 64 (.next 5 65 18 (.next 5 65 54 (.next 11 19 56 (.next 47 55 48 (.next 47 55 60 (.next 57 61 26 (.next 57 61 66 (.next 61 65 42 (.next 5 49 62 (.next 5 57 34 (.next 11 63 32 (.next 11 63 36 (.next 19 27 8 (.next 19 35 44 (.next 21 37 30 (.next 21 45 38 (.next 21 49 14 (.next 21 49 58 (.next 27 39 12 (.next 27 47 28 (.next 27 47 40 (.next 31 39 16 (.next 31 43 24 (.next 35 43 52 (.next 33 45 6 (.next 33 65 22 (.next 45 53 50 .full)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem case17_16_1 : Mono 17 16 1 :=
  Cert.mono 1 (.branch 12
    (.branch 16
    (.next 12 16 51 (.next 12 16 67 (.next 50 5 62 (.next 5 50 29 (.next 16 28 27 (.next 26 5 34 (.next 26 66 33 (.next 35 16 47 (.next 32 63 64 (.next 46 50 65 (.clash 65)))))))))))
    (.next 5 17 14 (.next 5 17 42 (.next 12 43 48 (.next 17 49 34 (.next 17 49 46 (.next 47 12 31 (.next 15 35 20 (.next 17 21 30 (.clash 30))))))))))
    (.next 5 13 26 (.next 5 13 34 (.branch 16
    (.next 27 16 7 (.next 13 6 41 (.next 27 40 23 (.next 22 5 58 (.next 27 59 64 (.next 35 16 47 (.next 40 59 52 (.next 53 65 46 (.clash 46)))))))))
    (.next 5 17 14 (.next 5 17 42 (.next 13 17 50 (.next 13 17 66 (.next 15 27 52 (.next 15 35 8 (.next 15 35 20 (.next 15 51 40 (.next 17 21 10 (.next 17 21 30 (.next 27 51 60 (.next 27 67 32 (.next 31 43 64 (.next 33 65 54 (.next 33 65 62 (.next 41 53 58 (.next 43 55 56 (.next 41 57 22 (.next 43 59 24 (.next 51 63 28 (.next 53 65 46 (.next 55 67 44 (.next 55 67 48 (.next 5 25 18 (.next 13 41 6 .full)))))))))))))))))))))))))))))
    (by decide +kernel)

theorem verified17 (a b:ℕ) (ha:0<a) (la:a<17) (lb:b≤1) (non:a≠1 ∨ b≠0) :
    Mono 17 a b := by
  interval_cases a <;> interval_cases b
  · omega
  · exact case17_1_1
  · exact case17_2_0
  · exact case17_2_1
  · exact case17_3_0
  · exact case17_3_1
  · exact case17_4_0
  · exact case17_4_1
  · exact case17_5_0
  · exact case17_5_1
  · exact case17_6_0
  · exact case17_6_1
  · exact case17_7_0
  · exact case17_7_1
  · exact case17_8_0
  · exact case17_8_1
  · exact case17_9_0
  · exact case17_9_1
  · exact case17_10_0
  · exact case17_10_1
  · exact case17_11_0
  · exact case17_11_1
  · exact case17_12_0
  · exact case17_12_1
  · exact case17_13_0
  · exact case17_13_1
  · exact case17_14_0
  · exact case17_14_1
  · exact case17_15_0
  · exact case17_15_1
  · exact case17_16_0
  · exact case17_16_1

#print axioms verified17

end Torus.Mirror.Spin.Ink
