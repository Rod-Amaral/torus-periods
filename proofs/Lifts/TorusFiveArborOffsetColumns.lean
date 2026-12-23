import TorusFiveArborOffsetPeriod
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

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

theorem times (P:Exact p a X) (Q:Exact p b Y):Exact p (a+b) (X*Y):=by
  constructor
  · rw [pow_add]
    exact mul_dvd_mul P.1 Q.1
  intro T
  apply P.2
  exact remove Q (by rwa [show a+1+b=a+b+1 by omega])

omit [Fact p.Prime] in
theorem transfer (L:U≡X [ZMOD (p:ℤ)^a]) (T:h<a)
    (Q:Exact p h X):Exact p h U:=
  ⟨(L.of_dvd (pow_dvd_pow _ T.le)).dvd_iff.mpr Q.1,
    mt (L.of_dvd (pow_dvd_pow _ T)).dvd_iff.mp Q.2⟩

omit [Fact p.Prime] in
theorem exact_at (P:Exact p a X) (Q:Exact p b X):a=b:=by
  rcases lt_trichotomy a b with U|U|U
  · exact False.elim (P.2 ((pow_dvd_pow _ U).trans Q.1))
  · exact U
  exact False.elim (Q.2 ((pow_dvd_pow _ U).trans P.1))

theorem columns (P:Line (p^a) (p^(a+D)) A B C) (G:Gap p a D A B)
    (Q:Tie p A B C) (M:Exact p e (B.2-A.2)) (N:Exact p (e+h) (C.2-B.2))
    (J:e+h<a+D) (L:Exact p b (B.1-A.1)) (R:¬(p:ℤ)^a∣C.1-B.1):
    b+h<a ∧ Exact p (b+h) (C.1-B.1) ∧ Exact p b (C.1-A.1) ∧ Exact p e (C.2-A.2):=by
  obtain ⟨w,W,U,V⟩:=matchAt G Q.1 Q.2 P le_rfl
  have I:C.1-B.1≡(w-1)*(B.1-A.1) [ZMOD (p:ℤ)^a]:=by
    simpa only [sub_mul,one_mul,sub_sub_sub_cancel_right] using U.sub_right (B.1-A.1)
  have Z:Exact p 0 w:=⟨by simp,by simpa using W⟩
  have T:=times (offset M J N V) L
  rw [add_comm h] at T
  have F:b+h<a:=lt_of_not_ge (fun K=>R (I.dvd_iff.mpr ((pow_dvd_pow _ K).trans T.1)))
  have Y:=times Z L
  rw [zero_add] at Y
  exact ⟨F,transfer I F T,transfer U (by omega) Y,⟨Q.1 _ M.1,mt (Q.2 _) M.2⟩⟩

#print axioms columns

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
