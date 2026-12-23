import TorusFiveArborMajorityPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

def Ray (p a k n:ℕ) (A B C:Point) (θ:ZMod (p^k)):Prop:=
  ∃u:ℤ,C.1-A.1≡u*(B.1-A.1+(p:ℤ)^a*θ.val) [ZMOD (p:ℤ)^(a+k)] ∧
    C.2-A.2≡u*(B.2-A.2) [ZMOD (p:ℤ)^n]

omit [Fact p.Prime] in
theorem Ray.line (H:Ray p a k n A B C θ) (J:Ray p a k n A B C₁ θ):
    Line (p^(a+k)) (p^n) A C C₁:=by
  obtain ⟨u,P,Q⟩:=H
  obtain ⟨v,R,S⟩:=J
  exact ⟨u,v,B.1-A.1+(p:ℤ)^a*θ.val,B.2-A.2,by rwa [Int.natCast_pow],
    by rwa [Int.natCast_pow],by rwa [Int.natCast_pow],by rwa [Int.natCast_pow]⟩

theorem solve (N:¬(p:ℤ)∣W) (Q:U≡W*X [ZMOD (p:ℤ)^a]) (k:ℕ):
    ∃θ:ZMod (p^k),U≡W*(X+(p:ℤ)^a*θ.val) [ZMOD (p:ℤ)^(a+k)]:=by
  obtain ⟨b,K⟩:=Int.modEq_iff_dvd.mp Q.symm
  obtain ⟨u,J⟩:=Pencil.inverse N k
  let θ:ZMod (p^k):=↑(u*b)
  have L:(θ.val:ℤ)≡u*b [ZMOD (p:ℤ)^k]:=by
    rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
    simp [θ]
  have V:W*θ.val≡b [ZMOD (p:ℤ)^k]:=by
    apply (L.mul_left _).trans
    simpa only [mul_assoc,one_mul] using J.mul_right b
  refine ⟨θ,?_⟩
  have P:(p:ℤ)^a*(W*θ.val)≡(p:ℤ)^a*b [ZMOD (p:ℤ)^a*p^k]:=V.mul_left'
  rw [pow_add]
  convert (P.symm.add_left (W*X)) using 1
  · linear_combination K
  ring

theorem through (G:Gap p a D A B) (F:Tie p A B C)
    (L:Line (p^a) (p^(a+D)) A B C) (k n:ℕ):
    ∃θ:ZMod (p^k),Ray p a k n A B C θ:=by
  obtain ⟨W,N,P,Q⟩:=matchAt G F.1 F.2 L (Nat.le_add_right a n)
  obtain ⟨θ,H⟩:=solve N P k
  exact ⟨θ,W,H,Q.of_dvd (pow_dvd_pow _ (by omega:n≤a+n+D))⟩

#print axioms through

end Rays

end Majority

end Pivot

end Torus.Compression
