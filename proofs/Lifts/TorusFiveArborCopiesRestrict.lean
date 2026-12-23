import TorusFiveArborCopiesCount
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

variable [Fintype ι]

theorem Scene.right_col (H:Scene p n f V W) (co:(2*n).Coprime p)
    (J:Fintype.card ι=4*p) (i:ι) (I:i∈W):(f i).1 ≡ 1 [ZMOD 2]:=by
  have P:Cap (2*p) (n*p^2) f:=by rw [mul_comm 2,mul_comm n];exact H.full
  have F:=fromCap (by decide:0<2) co P (J.trans (by ring))
  let C:=pick 2 (fun _=>0) f univ
  have R:C.card=p*2:=by simpa only [C,zero_mul,zero_add] using (F 0 0).1
  have E:V=C:=eq_of_subset_of_card_le
    (fun j T=>mem_filter.mpr ⟨mem_univ _,H.col j T⟩) (by rw [R,H.vc])
  have K:(f i).1%2≠0:=by
    intro L
    apply disjoint_left.mp H.apart _ I
    rw [E]
    exact mem_filter.mpr ⟨mem_univ _,L⟩
  change (f i).1%2=1%2
  omega

omit [Fintype ι] in
theorem restriction (P:23≤p) (X:t∈possible p (2^b)):
    t=4*p ∨ t=3*p ∧ p<2^b ∨ t=2*p ∧ 2*p≤2^b:=by
  obtain ⟨α,I,g,J,H,rfl⟩:=X
  have C:=(Nat.coprime_primes Nat.prime_two (prime p)).mpr (show 2≠p by omega)
  have D:=C.pow_left b
  have U:=C.mul_left D
  obtain ⟨V,W,G,K⟩:=sides U H J
  have T:=G.total (by omega) K
  have N:0<(2:ℕ)^b:=by positivity
  have L:(common p g V W).card≤2^b:=by
    simpa using G.charge_set (U:=∅) N (empty_subset _) (disjoint_empty_right _) (by simp)
  have F:2^b≠p:=by
    intro E
    rw [E,Nat.coprime_self] at D
    omega
  have:=G.count P (G.right_col U J)
  omega

#print axioms restriction

end Torus.Projection.Box.Copies.Secant
