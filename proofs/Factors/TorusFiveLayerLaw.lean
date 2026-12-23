import TorusFiveLayerBranch

/-! Extracting compatible partial graphs. -/
namespace Torus.PrimeBudget
open Finset
open scoped Classical
variable {p a k j h m n c D z : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

theorem bands (hp : p.Prime) (ha : 0<a) (hc : 0<c)
    (cap : HasCap (p^a) (p^(a+h)) k) (density : (c+1)*p^a < c*k)
    (big : c*z<k) :
    cost p a z ≤ h*(p^a-p^(a-1))+p^(a-1) := by
  have pp := hp.pos
  have lt : p^a<k := Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_right (p^a) (Nat.le_succ c)).trans_lt density)
  have two : 1<p^a := Nat.one_lt_pow ha.ne' hp.one_lt
  obtain ⟨f,free,v,w,neq⟩ := spread (by positivity) (show 2<k by omega) cap
  have b : funded p a 0 (k-p^a) f univ := by
    intro u _
    have le := capacity free _ (notMem_erase u univ)
    simp only [pow_zero,one_mul,card_univ,Fintype.card_fin]
    omega
  have l : p^0*(univ : Finset (Fin k)).card < (c+1)*(k-p^a) := by
    rw [pow_zero,one_mul,card_univ,Fintype.card_fin,Nat.mul_sub,add_mul c 1 k,one_mul]
    omega
  obtain ⟨u,hu,pay⟩ := cascade hp ha free ⟨v,w,neq⟩ a (zero_add a)
    (show 0<k-p^a by omega) hc b l (z:=z) (by simpa using big)
    (by intro i _ j _;simp) (by intro i _ j _;simp)
  simpa using pay.trans (limit hp ha free _ (notMem_erase u univ))

theorem band_test (hp : p.Prime) (ha : 0<a) (hc : 0<c) (h z : ℕ)
    (density : (c+1)*p^a < c*(m+1)) (enough : c*z≤m)
    (test : h*(p^a-p^(a-1))+p^(a-1)<cost p a z) :
    tau (p^a) (p^(a+h)) ≤ m := by
  have pp := hp.pos
  by_contra! gt
  have cap := tau_spec (m:=p^a) (n:=p^(a+h)) (by positivity) (by positivity)
  have lt := Nat.mul_le_mul_left c (show m+1≤_ from gt)
  exact test.not_ge (bands hp ha hc cap (density.trans_le lt) (enough.trans_lt gt))

theorem example729 : tau 729 6561 ≤ 972 :=
  band_test (a:=6) (c:=3) Nat.prime_three (by decide) (by decide) 2 298
    (by decide) (by decide) (by decide)

theorem example1024 : tau 1024 8192 ≤ 1365 :=
  band_test (a:=10) (c:=3) Nat.prime_two (by decide) (by decide) 3 448
    (by decide) (by decide) (by decide)

#print axioms bands
#print axioms band_test
#print axioms example729
#print axioms example1024
end Torus.PrimeBudget
