import TorusFiveBinaryTiles
import TorusLinearPrime

/-! Four independent groups at width 2p with enough room for every subsequent binary lift. -/
namespace Torus.BinaryLift
variable {p b : ℕ}

def corner (i : Fin 4) : Point := (i.val/2,i.val%2)

theorem four : Cap 2 2 corner := by
  have test : ∀ i j k, i≠j → i≠k → j≠k →
      GridCert.clears 2 2 (corner i) (corner j) (corner k) = true := by decide +kernel
  intro i j k ij ik jk L
  obtain ⟨l,m,x,y,lx,ly,mx,my⟩ := L
  exact GridCert.excludes (test i j k ij ik jk)
    ⟨l*x,l*y,m*x,m*y,lx.symm,ly.symm,mx.symm,my.symm,by ring⟩

theorem maximal (hp : p.Prime) (odd : 2<p) : tau p (p^2) = 2*p := by
  have f : tau (p^1) (p^2) = 2*p^1 := by
    apply (power_full_iff hp (by decide : 0<1)).mpr
    rw [pow_one,formula_odd_prime p hp odd,Nat.factorization_pow_self hp]
  simpa using f

theorem seed (hp : p.Prime) (large : 4≤p) (enough : p≤2^b) :
    ∃ (F : Fin (4*p) → Point) (d : Fin (4*p) → ℕ), Cap (p*2) (p^2*2^b) F ∧ Keys F b d := by
  have odd : 2<p := by omega
  have bp : 0<b := by
    by_contra! h
    rw [show b=0 by omega,pow_zero] at enough
    omega
  have co := (Nat.coprime_primes hp Nat.prime_two).mpr odd.ne'
  have all := (co.mul_left (co.pow_left 2)).mul_right ((co.mul_left (co.pow_left 2)).pow_right b)
  let _ : Fact p.Prime := ⟨hp⟩
  have f : tau (p^1) (p^2) = 2*p^1 := by simpa using maximal hp odd
  obtain ⟨g,hg⟩ := Transfer.localCap (k:=0) (t:=4) (by decide : 0<1) f (by simpa using large)
  let e := (Fintype.equivFinOfCardEq (α:=Fin 4 × Fin (p^1)) (n:=4*p) (by simp)).symm
  let d (i : Fin (4*p)) := 4*(e i).2.val+(e i).1.val
  let w (i : Fin (4*p)) : Point := ((corner (e i).1).1,d i)
  have pick (i : Fin (4*p)) := glue all (g (e i)) (w i)
  choose F h using pick
  have x (i) : (F i).1 ≡ (corner (e i).1).1 [ZMOD (2:ℕ)] := (h i).2.2.1
  have y (i) : (F i).2 ≡ (corner (e i).1).2 [ZMOD (2:ℕ)] := by
    have div : (↑(2:ℕ):ℤ) ∣ (↑(2^b:ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self _ bp.ne')
    apply ((h i).2.2.2.of_dvd div).trans
    simp only [Int.ModEq,w,corner,d,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul]
    omega
  refine ⟨F,d,?_,?_⟩
  · intro i j k ij ik jk L
    obtain ⟨a₁,a₂,_,_⟩ := h i
    obtain ⟨b₁,b₂,_,_⟩ := h j
    obtain ⟨c₁,c₂,_,_⟩ := h k
    obtain ⟨left,right⟩ := (split all _ _ _).mp L
    have left' := line_congr a₁ a₂ b₁ b₂ c₁ c₂ left
    obtain ⟨r,s,t⟩ := hg _ _ _ (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
      (by simpa using left')
    apply four _ _ _ r s t
    apply line_congr (x i) (y i) (x j) (y j) (x k) (y k)
    obtain ⟨l,m,u,v,lx,ly,mx,my⟩ := right
    have div : (↑(2:ℕ):ℤ) ∣ (↑(2^b:ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self _ bp.ne')
    exact ⟨l,m,u,v,lx,ly.of_dvd div,mx,my.of_dvd div⟩
  constructor
  · intro i
    have hi := (e i).2.isLt.trans_eq (pow_one p)
    rw [pow_add]
    unfold d
    omega
  · intro i
    have low := (h i).2.2.2.symm
    rw [Nat.cast_pow,Nat.cast_ofNat] at low
    exact low
  · intro i j eq
    unfold d at eq
    apply e.injective
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  intro i j eq
  have div : 2^2 ∣ 2^(b+1) := pow_dvd_pow _ (by omega)
  have same := Nat.ModEq.of_dvd div (show Nat.ModEq (2^(b+1)) (d i) (d j) from eq)
  have si := x i
  have sj := x j
  simp only [Int.ModEq,Nat.ModEq,corner,d,Nat.cast_ofNat] at si sj same
  omega

#print axioms seed
end Torus.BinaryLift
