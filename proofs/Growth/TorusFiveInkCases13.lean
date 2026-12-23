import TorusFiveInkCheck
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem case13_1_1 : Mono 13 1 1 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 45 (.next 8 44 23 (.next 14 5 34 (.next 22 5 46 (.next 35 47 8 (.clash 8))))))
    (.next 8 15 24 (.next 15 8 19 (.next 18 5 42 (.next 43 8 51 (.next 5 25 50 (.clash 50)))))))
    (.next 5 9 26 (.next 5 9 38 (.branch 42
    (.next 9 42 33 (.next 27 32 19 (.next 18 42 5 (.clash 5))))
    (.next 27 43 20 (.next 27 43 48 (.next 39 43 12 (.next 39 43 16 (.next 5 13 22 (.next 5 13 46 (.next 5 17 10 (.next 9 21 34 (.next 11 47 24 (.next 11 47 32 (.next 13 33 18 (.next 13 49 30 (.next 17 21 6 (.next 19 39 28 (.next 23 31 44 (.next 21 33 14 (.next 23 35 40 (.next 23 43 36 (.next 21 41 50 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_2_0 : Mono 13 2 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 25 (.next 10 5 34 (.branch 26
    (.next 5 26 33 (.next 10 26 37 (.next 26 5 22 (.next 24 36 43 (.next 32 36 51 (.next 42 50 9 (.next 8 36 23 (.clash 23))))))))
    (.next 27 35 16 (.next 27 35 44 (.next 5 45 38 (.next 45 10 13 (.next 27 12 47 (.next 39 12 31 (.next 30 46 17 (.clash 17)))))))))))
    (.branch 22
    (.next 5 22 33 (.next 11 32 31 (.next 22 5 26 (.next 22 30 9 (.next 22 30 37 (.next 27 8 39 (.next 32 36 51 (.next 32 11 40 (.next 38 50 41 (.clash 41))))))))))
    (.next 11 23 12 (.next 11 23 44 (.next 5 45 38 (.next 5 45 42 (.next 11 43 48 (.branch 6
    (.next 6 45 14 (.next 13 6 29 (.next 15 39 28 (.clash 28))))
    (.next 7 23 24 (.next 5 25 34 (.next 7 35 36 (.next 7 39 32 (.next 7 43 16 (.next 7 43 20 (.next 13 21 26 (.next 13 21 46 (.next 17 25 30 (.next 23 31 8 (.next 23 47 28 (.next 25 37 18 (.next 33 37 14 (.next 33 37 50 (.next 35 47 40 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_2_1 : Mono 13 2 1 :=
  Cert.mono 1 (.branch 8
    (.branch 34
    (.next 5 34 37 (.next 34 5 14 (.next 15 8 23 (.next 22 5 46 (.next 8 47 16 (.next 5 17 38 (.next 22 17 6 (.next 7 47 28 (.next 29 22 13 (.next 12 36 43 (.next 39 12 19 (.next 18 42 5 (.clash 5)))))))))))))
    (.next 8 35 28 (.next 35 8 39 (.next 5 38 17 (.next 8 16 47 (.next 46 5 22 (.next 23 16 7 (.next 6 46 29 (.clash 29)))))))))
    (.next 5 9 18 (.next 5 9 42 (.branch 24
    (.next 24 19 28 (.next 43 24 35 (.next 9 29 34 (.clash 34))))
    (.next 5 25 22 (.next 5 25 46 (.branch 12
    (.next 43 12 11 (.next 12 23 28 (.next 25 29 10 (.clash 10))))
    (.branch 28
    (.next 47 28 7 (.next 23 28 27 (.next 28 47 20 (.next 26 21 30 (.next 26 5 38 (.next 31 39 40 (.next 31 47 32 (.next 33 41 6 (.clash 6)))))))))
    (.next 9 29 34 (.next 9 29 38 (.next 13 29 26 (.next 19 39 44 (.next 23 39 32 (.next 25 29 10 (.next 27 39 16 (.next 25 45 6 (.next 25 45 30 (.next 31 39 40 (.next 35 43 20 (.next 33 45 14 (.next 7 23 36 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_3_0 : Mono 13 3 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 41 (.next 10 5 26 (.branch 22
    (.next 5 22 45 (.next 10 22 37 (.next 27 36 19 (.next 18 5 30 (.next 27 31 44 (.clash 44))))))
    (.next 23 27 16 (.next 5 17 46 (.next 10 17 14 (.next 15 47 40 (.clash 40))))))))
    (.branch 14
    (.next 5 14 49 (.next 11 48 23 (.next 14 5 42 (.next 22 5 50 (.next 43 51 24 (.next 43 51 32 (.next 5 25 30 (.next 5 22 45 (.next 33 14 9 (.next 8 44 31 (.clash 31)))))))))))
    (.next 11 15 16 (.next 11 15 44 (.next 5 17 34 (.next 5 17 46 (.next 5 45 22 (.next 5 45 50 (.next 11 23 36 (.next 11 23 48 (.next 11 47 20 (.next 11 47 32 (.next 15 47 24 (.next 15 47 40 (.next 17 21 30 (.next 17 21 38 (.next 17 37 6 (.next 23 35 28 (.next 21 45 18 (.next 21 45 42 (.next 31 47 12 (.next 29 49 26 (.next 43 47 8 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_3_1 : Mono 13 3 1 :=
  Cert.mono 1 (.branch 12
    (.branch 20
    (.next 12 20 11 (.next 5 10 49 (.next 20 48 15 (.next 20 48 47 (.next 10 46 17 (.next 12 16 35 (.next 14 34 5 (.clash 5))))))))
    (.next 5 21 30 (.next 5 21 50 (.next 31 12 35 (.next 5 34 29 (.next 34 21 6 (.next 7 51 28 (.clash 28))))))))
    (.next 5 13 18 (.next 5 13 42 (.branch 30
    (.next 5 30 21 (.next 13 30 17 (.next 20 19 28 (.next 5 29 14 (.next 15 16 23 (.next 15 20 47 (.next 22 46 5 (.clash 5))))))))
    (.next 19 31 40 (.next 19 31 44 (.branch 34
    (.next 5 34 29 (.next 34 41 6 (.next 7 28 51 (.next 13 50 9 (.next 8 28 43 (.clash 43))))))
    (.next 19 35 8 (.next 19 35 36 (.next 31 35 16 (.next 5 37 22 (.next 5 37 46 (.next 9 13 50 (.next 9 45 6 (.next 9 45 14 (.next 15 23 32 (.next 15 35 28 (.next 15 47 20 (.next 15 47 48 (.next 17 41 10 (.next 17 49 38 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_4_0 : Mono 13 4 0 :=
  Cert.mono 1 (.branch 8
    (.branch 14
    (.next 5 14 41 (.branch 28
    (.next 28 40 11 (.next 28 40 51 (.next 5 50 17 (.next 8 16 23 (.next 10 22 5 (.clash 5))))))
    (.next 5 29 18 (.next 14 29 42 (.next 19 43 8 (.clash 8))))))
    (.next 8 15 16 (.next 15 8 23 (.next 5 17 50 (.next 22 5 10 (.next 8 51 44 (.next 11 51 28 (.next 22 45 18 (.next 19 8 43 (.next 19 51 24 (.next 25 29 42 (.clash 42))))))))))))
    (.next 5 9 34 (.next 5 9 38 (.branch 16
    (.next 16 39 12 (.next 35 16 31 (.next 13 30 33 (.next 16 32 43 (.next 39 32 19 (.next 18 42 9 (.clash 9)))))))
    (.next 5 17 50 (.next 9 17 14 (.next 9 17 22 (.next 15 39 44 (.next 23 35 12 (.next 23 35 40 (.next 9 45 6 (.next 7 15 32 (.next 7 39 28 (.next 9 29 26 (.next 9 33 46 (.next 13 33 30 (.next 17 33 42 (.next 23 27 36 (.next 27 31 48 (.next 29 41 10 (.next 37 41 18 (.next 43 51 20 (.next 7 47 24 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_4_1 : Mono 13 4 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 21 (.next 14 5 34 (.branch 30
    (.next 5 30 45 (.next 44 35 8 (.next 14 9 50 (.next 51 20 27 (.next 9 14 29 (.next 20 28 39 (.next 26 38 5 (.clash 5))))))))
    (.next 31 20 11 (.next 31 35 40 (.next 5 10 13 (.next 10 41 26 (.next 12 20 27 (.clash 27)))))))))
    (.branch 22
    (.next 5 22 49 (.next 22 5 46 (.next 15 47 32 (.next 15 47 40 (.next 22 41 6 (.next 5 33 38 (.next 7 39 48 (.clash 48))))))))
    (.next 15 23 36 (.next 15 23 44 (.next 5 45 30 (.next 5 45 50 (.next 15 51 8 (.next 15 51 28 (.next 29 37 6 (.next 29 37 26 (.next 7 23 40 (.next 7 51 24 (.next 7 51 32 (.next 9 25 38 (.next 9 45 34 (.next 15 35 20 (.next 21 25 10 (.next 21 29 42 (.next 23 43 12 (.next 31 35 48 (.next 33 41 46 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_5_0 : Mono 13 5 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 21 (.next 10 5 30 (.branch 16
    (.next 16 31 12 (.next 13 10 49 (.next 20 48 39 (.next 20 48 43 (.next 42 5 26 (.next 27 20 51 (.next 38 50 13 (.clash 13))))))))
    (.next 10 17 34 (.next 35 20 15 (.next 14 17 50 (.next 17 10 29 (.next 20 28 51 (.clash 51)))))))))
    (.branch 16
    (.next 11 16 35 (.next 16 11 28 (.branch 14
    (.next 5 14 33 (.next 14 5 18 (.next 14 29 22 (.next 14 34 45 (.next 19 23 12 (.next 23 44 31 (.next 23 32 43 (.next 30 42 13 (.clash 13)))))))))
    (.next 15 16 51 (.next 16 15 24 (.next 29 50 21 (.next 20 15 44 (.next 34 25 42 (.next 43 20 39 (.next 38 50 45 (.clash 45)))))))))))
    (.next 5 17 22 (.next 5 17 38 (.next 11 39 32 (.next 5 33 14 (.next 5 33 18 (.next 11 19 24 (.next 11 19 44 (.next 15 23 28 (.next 19 23 12 (.next 17 25 50 (.next 17 29 34 (.next 19 35 36 (.next 19 35 48 (.next 25 33 6 (.next 25 33 30 (.next 25 37 46 (.next 29 37 42 (.next 31 51 8 (.next 35 39 40 (.next 33 49 26 (.next 39 43 20 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_5_1 : Mono 13 5 1 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 5 18 21 (.next 18 5 42 (.next 43 8 31 (.next 30 5 50 (.next 51 20 35 (.next 8 51 44 (.next 18 34 45 (.clash 45))))))))
    (.next 19 8 39 (.next 38 5 26 (.next 5 38 41 (.next 8 27 44 (.next 19 40 23 (.next 22 5 46 (.next 22 45 6 (.next 7 47 40 (.clash 40))))))))))
    (.next 5 9 22 (.next 5 9 46 (.branch 26
    (.next 5 26 41 (.next 26 9 50 (.next 40 51 28 (.next 29 26 49 (.next 40 48 47 (.clash 47))))))
    (.next 23 27 32 (.next 23 27 36 (.next 9 37 6 (.next 7 23 28 (.next 7 23 44 (.next 5 29 10 (.next 7 47 40 (.next 7 47 48 (.next 11 23 16 (.next 11 23 24 (.next 9 25 30 (.next 9 25 42 (.next 11 47 20 (.next 9 45 50 (.next 9 49 18 (.next 9 49 38 (.next 17 37 34 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_6_0 : Mono 13 6 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 37 (.next 10 5 18 (.branch 12
    (.next 12 19 24 (.next 12 36 23 (.next 12 36 43 (.next 25 42 21 (.next 20 36 51 (.next 50 5 26 (.next 42 25 30 (.next 36 31 32 (.next 33 22 45 (.next 36 44 27 (.clash 27)))))))))))
    (.next 5 13 50 (.next 13 10 33 (.next 19 51 32 (.clash 32)))))))
    (.branch 24
    (.next 11 24 23 (.next 24 11 40 (.next 5 22 29 (.next 28 11 44 (.next 11 28 7 (.next 6 41 30 (.next 5 45 34 (.next 28 35 12 (.next 22 13 42 (.next 31 43 24 (.clash 24)))))))))))
    (.next 5 25 14 (.next 5 25 38 (.branch 44
    (.next 39 44 23 (.next 25 22 41 (.next 40 39 28 (.next 5 29 22 (.clash 22)))))
    (.next 5 45 30 (.next 5 45 34 (.next 15 35 16 (.next 15 35 40 (.next 17 45 42 (.next 17 45 50 (.next 25 41 22 (.next 31 43 20 (.next 17 21 26 (.next 23 27 8 (.next 23 27 48 (.next 23 39 32 (.next 23 43 12 (.next 23 43 36 (.next 21 41 46 (.next 33 41 18 (.next 35 47 28 (.next 41 49 6 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_6_1 : Mono 13 6 1 :=
  Cert.mono 1 (.branch 18
    (.next 5 18 25 (.next 18 5 42 (.branch 48
    (.next 48 43 8 (.next 43 48 15 (.next 24 48 31 (.next 30 9 6 (.next 7 48 35 (.next 14 34 5 (.clash 5)))))))
    (.next 5 49 38 (.next 24 39 16 (.next 17 49 34 (.next 35 43 44 (.next 5 45 10 (.next 11 35 24 (.clash 24))))))))))
    (.branch 26
    (.next 5 26 49 (.next 26 5 38 (.branch 14
    (.next 14 5 34 (.next 48 35 16 (.next 26 17 46 (.next 47 48 31 (.next 30 5 50 (.next 35 51 8 (.next 30 9 6 (.next 7 35 48 (.clash 48)))))))))
    (.next 15 19 32 (.next 15 39 44 (.next 15 48 43 (.next 33 26 17 (.next 16 48 35 (.next 34 42 45 (.clash 45))))))))))
    (.next 19 27 8 (.next 19 27 28 (.branch 32
    (.next 19 32 15 (.next 29 14 17 (.next 16 32 27 (.clash 27))))
    (.next 9 33 6 (.next 9 33 30 (.next 29 33 10 (.next 29 33 38 (.next 7 11 36 (.next 7 11 40 (.next 5 41 50 (.next 7 51 12 (.next 7 51 44 (.next 13 41 46 (.next 27 39 48 (.next 27 47 16 (.next 31 47 24 (.next 29 45 34 (.next 29 45 42 (.next 33 37 14 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_7_0 : Mono 13 7 0 :=
  Cert.mono 1 (.branch 12
    (.branch 16
    (.next 12 16 11 (.next 12 16 51 (.next 50 5 34 (.next 5 50 37 (.next 12 36 31 (.next 12 35 48 (.next 30 50 45 (.next 44 35 40 (.next 41 49 10 (.clash 10))))))))))
    (.next 5 17 14 (.next 5 17 30 (.next 12 31 36 (.next 31 12 19 (.next 5 37 50 (.next 18 5 22 (.next 23 51 28 (.next 23 51 32 (.next 33 18 25 (.next 24 15 44 (.next 29 45 18 (.clash 18)))))))))))))
    (.next 5 13 42 (.next 5 13 46 (.branch 36
    (.next 47 36 7 (.next 13 6 45 (.next 43 36 27 (.next 44 43 32 (.next 6 26 33 (.clash 33))))))
    (.next 5 37 34 (.next 5 37 50 (.next 13 37 18 (.next 13 37 30 (.next 19 47 24 (.next 19 47 32 (.next 25 37 10 (.next 31 51 20 (.next 31 51 44 (.next 35 43 8 (.next 35 43 28 (.next 5 21 26 (.next 5 33 38 (.next 9 13 22 (.next 9 21 14 (.next 9 33 6 (.next 11 51 16 (.next 19 23 40 (.next 27 43 48 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_7_1 : Mono 13 7 1 :=
  Cert.mono 1 (.branch 12
    (.branch 22
    (.next 5 22 33 (.next 12 32 43 (.next 22 5 46 (.next 5 42 29 (.next 12 47 16 (.next 12 28 39 (.next 22 38 17 (.clash 17))))))))
    (.next 23 12 35 (.next 5 34 49 (.next 48 23 28 (.next 5 29 18 (.next 5 29 42 (.next 19 23 24 (.next 34 25 30 (.next 31 43 48 (.clash 48))))))))))
    (.next 5 13 30 (.next 5 13 50 (.branch 32
    (.next 31 32 19 (.next 18 5 42 (.next 31 43 48 (.next 32 51 40 (.next 41 18 37 (.next 18 49 6 (.next 7 51 36 (.clash 36))))))))
    (.next 5 33 22 (.next 5 33 46 (.next 13 33 42 (.next 31 43 16 (.next 31 43 48 (.next 33 49 26 (.next 43 47 36 (.next 5 49 14 (.next 5 49 34 (.next 13 17 6 (.next 15 27 20 (.next 15 27 28 (.next 13 29 38 (.next 15 51 44 (.next 21 33 18 (.next 31 35 24 (.next 35 47 40 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_8_0 : Mono 13 8 0 :=
  Cert.mono 1 (.branch 8
    (.branch 16
    (.next 8 16 27 (.next 8 16 47 (.next 26 5 34 (.next 35 16 7 (.next 8 35 36 (.next 46 37 14 (.next 16 15 20 (.next 21 37 6 (.clash 6)))))))))
    (.next 5 17 10 (.branch 28
    (.next 8 28 7 (.next 8 28 23 (.next 17 6 13 (.next 12 28 51 (.next 50 5 14 (.next 22 50 41 (.next 28 40 15 (.clash 15))))))))
    (.next 5 29 26 (.next 5 29 34 (.next 11 35 20 (.next 21 29 46 (.next 27 47 8 (.clash 8)))))))))
    (.next 5 9 14 (.next 5 9 50 (.branch 16
    (.next 16 51 32 (.next 51 16 39 (.next 5 38 41 (.next 9 33 18 (.next 15 19 40 (.clash 40))))))
    (.next 5 17 10 (.next 5 17 42 (.next 11 15 24 (.next 11 15 32 (.next 9 17 26 (.next 9 17 46 (.next 9 33 18 (.next 9 33 30 (.next 15 19 28 (.next 15 19 40 (.next 15 47 36 (.next 15 47 48 (.next 19 27 12 (.next 17 33 38 (.next 27 39 20 (.next 27 39 44 (.next 25 41 6 (.next 25 45 34 (.next 25 49 22 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_8_1 : Mono 13 8 1 :=
  Cert.mono 1 (.branch 12
    (.branch 30
    (.next 5 30 37 (.next 30 5 50 (.next 12 51 16 (.branch 14
    (.next 5 14 41 (.next 17 14 9 (.next 8 40 51 (.clash 51))))
    (.next 15 36 43 (.next 42 5 18 (.next 19 51 8 (.next 19 51 40 (.next 36 15 20 (.next 21 41 38 (.next 30 9 26 (.next 27 39 12 (.clash 12)))))))))))))
    (.next 12 31 40 (.next 5 41 14 (.next 5 41 34 (.next 15 31 32 (.next 35 12 19 (.next 18 41 50 (.next 51 12 23 (.next 33 41 22 (.clash 22))))))))))
    (.next 5 13 26 (.next 5 13 38 (.branch 30
    (.next 13 30 41 (.next 30 5 50 (.next 51 40 19 (.next 27 51 32 (.next 5 33 18 (.clash 18))))))
    (.next 27 31 8 (.next 27 31 48 (.next 31 39 24 (.next 5 25 10 (.next 9 25 6 (.next 9 25 34 (.next 11 35 28 (.next 11 35 36 (.next 25 29 14 (.next 25 29 22 (.next 27 35 16 (.next 27 35 20 (.next 25 49 42 (.next 37 49 18 (.next 7 31 40 (.next 5 37 50 (.next 11 23 32 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_9_0 : Mono 13 9 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 33 (.next 10 5 50 (.branch 30
    (.next 10 30 49 (.next 30 5 22 (.next 32 48 23 (.clash 23))))
    (.next 31 32 27 (.next 31 51 36 (.next 5 37 26 (.clash 26)))))))
    (.branch 12
    (.next 11 12 35 (.next 12 11 36 (.next 5 34 21 (.next 5 37 46 (.next 47 20 7 (.next 12 47 8 (.next 9 6 25 (.next 11 47 24 (.clash 24)))))))))
    (.next 5 13 22 (.next 5 13 30 (.next 11 31 16 (.next 11 31 48 (.next 5 49 18 (.next 5 49 38 (.next 11 39 40 (.next 11 39 44 (.next 13 41 6 (.next 13 41 50 (.next 13 45 26 (.next 13 45 42 (.next 19 23 28 (.next 19 23 36 (.next 17 37 14 (.next 17 41 46 (.next 19 47 8 (.next 27 31 20 (.next 27 31 32 (.next 31 51 24 (.next 41 49 34 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_9_1 : Mono 13 9 1 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 18 5 42 (.next 43 8 23 (.next 22 5 46 (.next 47 8 39 (.next 43 47 20 (.next 5 21 38 (.clash 38)))))))
    (.next 8 19 20 (.next 5 21 38 (.next 39 8 47 (.next 46 21 42 (.next 8 43 16 (.next 21 46 13 (.next 12 19 24 (.next 17 25 46 (.clash 46))))))))))
    (.next 5 9 30 (.next 5 9 50 (.branch 40
    (.next 51 40 15 (.next 40 31 16 (.next 31 40 27 (.next 26 5 38 (.next 39 40 47 (.next 14 46 17 (.clash 17)))))))
    (.next 5 41 10 (.next 9 41 38 (.next 9 41 46 (.next 11 51 12 (.next 11 51 28 (.next 13 41 22 (.next 23 31 36 (.next 23 39 44 (.next 23 39 48 (.next 29 45 26 (.next 29 49 18 (.next 37 41 14 (.next 5 37 42 (.next 15 47 16 (.next 15 47 24 (.next 17 45 6 (.next 27 39 20 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_10_0 : Mono 13 10 0 :=
  Cert.mono 1 (.branch 10
    (.next 5 10 49 (.next 10 5 46 (.branch 12
    (.next 12 47 36 (.next 37 10 33 (.next 47 32 39 (.next 38 5 50 (.next 47 51 20 (.next 10 37 6 (.next 7 48 19 (.next 10 18 21 (.clash 21)))))))))
    (.next 5 13 34 (.next 10 13 18 (.next 13 10 21 (.next 20 47 16 (.next 19 35 40 (.next 17 41 10 (.clash 10))))))))))
    (.branch 12
    (.next 12 11 20 (.branch 24
    (.next 11 24 31 (.next 5 30 37 (.next 12 36 47 (.next 21 46 17 (.next 16 36 23 (.next 22 30 33 (.next 32 36 11 (.clash 11))))))))
    (.next 5 25 22 (.next 21 25 38 (.next 23 39 12 (.clash 12))))))
    (.next 5 13 34 (.next 11 35 44 (.next 5 45 14 (.next 5 45 26 (.next 15 35 28 (.next 15 35 48 (.next 27 35 20 (.next 29 45 42 (.next 5 49 46 (.next 13 21 18 (.next 13 29 22 (.next 13 29 38 (.next 15 43 32 (.next 19 35 24 (.next 19 35 40 (.next 19 39 8 (.next 23 35 16 (.next 23 35 36 (.next 25 29 6 (.next 25 29 50 (.next 5 37 30 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_10_1 : Mono 13 10 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 25 (.next 14 5 34 (.branch 32
    (.next 24 32 19 (.next 24 32 39 (.next 38 5 26 (.next 5 38 29 (.next 35 28 23 (.next 22 5 46 (.next 27 47 12 (.next 28 32 7 (.next 6 18 13 (.clash 13))))))))))
    (.next 14 33 6 (.next 5 33 50 (.next 24 7 48 (.next 33 14 29 (.next 28 51 44 (.next 45 49 14 (.clash 14))))))))))
    (.branch 28
    (.next 15 28 7 (.next 28 15 32 (.next 5 33 50 (.next 51 28 19 (.next 33 18 25 (.next 24 51 36 (.next 6 18 37 (.clash 37))))))))
    (.next 5 29 26 (.next 5 29 38 (.branch 44
    (.next 27 44 11 (.next 15 44 31 (.next 44 15 48 (.next 10 49 6 (.next 7 15 32 (.next 5 33 30 (.clash 30)))))))
    (.next 29 45 18 (.next 29 45 50 (.next 19 39 24 (.next 19 39 32 (.next 29 33 6 (.next 7 19 12 (.next 7 19 36 (.next 7 27 8 (.next 7 27 16 (.next 5 25 34 (.next 5 33 30 (.next 7 39 20 (.next 9 33 22 (.next 9 37 46 (.next 15 31 48 (.next 17 37 10 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_11_0 : Mono 13 11 0 :=
  Cert.mono 1 (.branch 8
    (.branch 22
    (.next 5 22 37 (.next 22 5 14 (.next 15 8 35 (.next 34 5 18 (.next 19 36 51 (.next 50 5 42 (.next 5 50 29 (.next 19 28 11 (.next 8 43 20 (.next 10 50 21 (.clash 21)))))))))))
    (.next 8 23 24 (.next 23 8 19 (.next 18 5 34 (.next 35 8 15 (.next 25 14 49 (.next 35 48 43 (.next 42 5 50 (.next 14 25 6 (.next 7 8 39 (.next 38 5 10 (.next 11 51 20 (.next 14 38 21 (.clash 21))))))))))))))
    (.next 5 9 30 (.next 5 9 46 (.branch 34
    (.next 34 9 14 (.next 34 5 18 (.next 19 47 48 (.next 49 34 17 (.next 31 16 51 (.next 5 50 29 (.next 19 28 11 (.next 10 49 26 (.next 15 27 16 (.clash 16))))))))))
    (.next 31 35 12 (.next 31 35 24 (.next 35 47 20 (.next 35 47 36 (.next 5 13 10 (.next 5 13 38 (.next 5 37 14 (.next 5 37 22 (.next 11 23 16 (.next 9 21 26 (.next 11 23 32 (.next 9 21 42 (.next 9 25 18 (.next 11 27 44 (.next 11 27 48 (.next 13 37 6 (.next 15 39 40 (.next 17 41 50 (.next 23 27 28 .full)))))))))))))))))))))))
    (by decide +kernel)

private theorem case13_11_1 : Mono 13 11 1 :=
  Cert.mono 1 (.branch 14
    (.next 5 14 17 (.next 14 5 34 (.branch 20
    (.next 20 35 12 (.next 16 20 43 (.next 16 20 51 (.next 50 5 30 (.next 13 42 9 (.next 8 20 31 (.clash 31)))))))
    (.next 5 21 10 (.next 21 14 9 (.next 11 16 27 (.next 8 35 48 (.next 14 26 49 (.clash 49)))))))))
    (.branch 44
    (.next 15 44 11 (.next 44 15 24 (.next 5 10 21 (.next 15 20 31 (.next 30 25 22 (.next 23 44 51 (.next 30 50 5 (.clash 5))))))))
    (.next 5 45 18 (.next 5 45 42 (.branch 8
    (.next 8 43 12 (.next 15 8 31 (.next 13 45 30 (.clash 30))))
    (.branch 48
    (.next 15 48 27 (.next 45 26 13 (.next 12 48 19 (.clash 19))))
    (.next 9 49 22 (.next 9 49 34 (.next 15 35 16 (.branch 10
    (.next 5 10 21 (.next 20 35 12 (.next 15 20 31 (.next 13 45 30 (.clash 30)))))
    (.next 11 15 24 (.next 11 19 12 (.next 11 43 32 (.next 13 25 46 (.next 13 45 26 (.next 13 45 30 (.next 17 25 6 (.next 23 31 40 (.next 23 47 28 (.next 25 29 50 (.next 43 51 20 .full)))))))))))))))))))))
    (by decide +kernel)

private theorem case13_12_1 : Mono 13 12 1 :=
  Cert.mono 1 (.branch 8
    (.branch 18
    (.next 5 18 49 (.next 18 5 42 (.next 43 8 27 (.next 5 26 45 (.next 44 43 20 (.next 26 5 38 (.next 26 21 46 (.next 39 47 48 (.clash 48)))))))))
    (.next 8 19 12 (.next 19 8 23 (.next 22 5 46 (.next 5 22 41 (.branch 26
    (.next 22 26 17 (.next 26 13 34 (.next 35 47 16 (.clash 16))))
    (.next 8 27 36 (.next 27 40 35 (.next 27 8 43 (.next 27 47 20 (.next 34 37 50 (.next 42 21 6 (.next 7 51 40 (.clash 40))))))))))))))
    (.next 5 9 14 (.next 5 9 34 (.branch 26
    (.next 5 26 45 (.next 9 26 37 (.next 36 44 35 (.clash 35))))
    (.next 27 35 12 (.next 27 35 40 (.next 5 41 22 (.next 5 41 46 (.next 9 13 18 (.next 23 27 16 (.next 23 27 48 (.next 27 47 20 (.next 5 49 42 (.next 15 43 24 (.next 15 43 32 (.next 17 21 10 (.next 17 41 6 (.next 17 41 50 (.next 25 41 38 (.next 27 43 36 (.next 35 51 44 .full)))))))))))))))))))))
    (by decide +kernel)

theorem verified13 (a b:ℕ) (ha:0<a) (la:a<13) (lb:b≤1) (non:a≠1 ∨ b≠0) (exc:a≠12 ∨ b≠0) :
    Mono 13 a b := by
  interval_cases a <;> interval_cases b
  · omega
  · exact case13_1_1
  · exact case13_2_0
  · exact case13_2_1
  · exact case13_3_0
  · exact case13_3_1
  · exact case13_4_0
  · exact case13_4_1
  · exact case13_5_0
  · exact case13_5_1
  · exact case13_6_0
  · exact case13_6_1
  · exact case13_7_0
  · exact case13_7_1
  · exact case13_8_0
  · exact case13_8_1
  · exact case13_9_0
  · exact case13_9_1
  · exact case13_10_0
  · exact case13_10_1
  · exact case13_11_0
  · exact case13_11_1
  · omega
  · exact case13_12_1

#print axioms verified13

end Torus.Mirror.Spin.Ink
