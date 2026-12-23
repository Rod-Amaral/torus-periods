import TorusFiveArborRepairDigit
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

theorem Far.linear (E:Far p a e A B C W)
    (L:Line (p^a) (p^b) A B C) (x y z₀:ZMod p):
    Line (p^a) (p^(b+1)) (add p b A x) (add p b B y) (add p b C z₀) ↔
      (Fixed p a (b+1) e A B → z₀-x-W*(y-x)=carry p b A B C W):=by
  have H:Far p a e (add p b A x) (add p b B y) (add p b C z₀) W:=E
  rw [H.step ((below x y z₀).mpr L),change x y E.1]
  exact forall_congr' fun D=>equation E L D x y z₀

omit [Fact p.Prime] in
theorem swap (L:Line m n A B C):Line m n A C B:=(twoPlaces L).2.2

omit [Fact p.Prime] in
theorem drop {x y z₀:ZMod p} (L:Line (p^a) (p^(b+1)) (add p b A x) (add p b B y) (add p b C z₀)):
    Line (p^a) (p^b) A B C:=by
  apply (below x y z₀).mp
  obtain ⟨r,t,u,v,P,Q,R,S⟩:=L
  have N:=Int.ofNat_dvd.mpr (pow_dvd_pow p (Nat.le_succ b))
  exact ⟨r,t,u,v,P,Q.of_dvd N,R,S.of_dvd N⟩

theorem farOr (p a:ℕ) [Fact p.Prime] (A B C:Point):
    (∃e W,Far p a e A B C W) ∨ (∃e W,Far p a e A C B W) ∨
      (p:ℤ)^a∣B.1-A.1 ∧ (p:ℤ)^a∣C.1-A.1:=by
  have K {e:ℕ} {B C:Point} (E:Exact p e (B.1-A.1)) (T:e<a) (H:(p:ℤ)^e∣C.1-A.1):
      ∃e W,Far p a e A B C W:=by
    obtain ⟨W,R⟩:=ratio E H a
    exact ⟨e,W,T,E,R⟩
  by_cases I:(p:ℤ)^a∣B.1-A.1
  · by_cases J:(p:ℤ)^a∣C.1-A.1
    · exact .inr (.inr ⟨I,J⟩)
    obtain ⟨t,T,E⟩:=order_below J
    exact .inr (.inl (K E T ((pow_dvd_pow _ T.le).trans I)))
  obtain ⟨t,T,E⟩:=order_below I
  by_cases N:(p:ℤ)^t∣C.1-A.1
  · exact .inl (K E T N)
  obtain ⟨u,U,F⟩:=order_below N
  exact .inr (.inl (K F (U.trans T) ((pow_dvd_pow _ U.le).trans E.1)))

omit [Fact p.Prime] in
theorem flat (H:(p:ℤ)^a∣B.1-A.1) (I:(p:ℤ)^a∣C.1-A.1) (n:ℕ):
    Line (p^a) n A B C:=
  ⟨B.2-A.2,C.2-A.2,0,1,by simpa [Int.modEq_zero_iff_dvd] using H,by simp,
    by simpa [Int.modEq_zero_iff_dvd] using I,by simp⟩

#print axioms Far.linear
#print axioms farOr

end Repair

end Torus.Compression
