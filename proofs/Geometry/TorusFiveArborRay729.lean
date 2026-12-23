import TorusFiveArborRayApply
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

namespace Local
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {σ₀:Fin (p^a)→Fin (p^k)}

omit [Fact p.Prime] in
theorem enough (S:Short p a (d+1) w)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u)
    (P:∀x<p^a,∀y<p^a,x≠y →
      p^k<count p a k d z x (w x)+count p a k d z y (w y)):
    Check p a k d z w:=by
  have K {x y:ℕ} (X:x<p^a) (Y:y<p^a) (N:x≠y):Safe p a k d z w x y:=
    ⟨d,le_rfl,S _ X _ Y,P _ X _ Y N⟩
  exact ⟨S,Q,fun _ X _ Y N _=>K X Y N,fun _ X _ Y _ _ N _ _=>.inl (K X Y N)⟩

theorem votes (K:∀i<3^a,Pair a d z i) (S:Short 3 a (d+1) (vote a d z)):
    Check 3 a 1 d z (vote a d z):=by
  apply enough S (vote_chosen _ _)
  intro x X y Y _
  exact lt_of_lt_of_le (by decide:3^1<2+2)
    (Nat.add_le_add (vote_support (K _ X)) (vote_support (K _ Y)))

theorem chosenShort (K:Deep 3 a (a+1) (d+1) z) (S:Short 3 a (d+1) z):
    Short 3 a (d+1) (vote a d z):=by
  have E:Deep 3 a (a+1) d z:=fun _ I _ J _ T A=>
    (pow_dvd_pow _ (Nat.add_le_add_left (Nat.le_succ d) _)).trans (K _ I _ J _ T A)
  intro i I j J t T P L
  exact S i I j J t T P
    ((((full_agree E j J).2.sub (full_agree E i I).2).of_dvd
      (pow_dvd_pow _ (by omega:t+(d+1)≤a+d))).dvd_iff.mpr L)

theorem oneEarlier (ha:0<a):
    (∃z,Feasible 3 (a+1) (a+(d+1)+2) z ∧
      (∀i<3^a,Pair a d z i) ∧ Short 3 a (d+1) (vote a d z)) ↔ Block 3 a (a+(d+1)):=by
  constructor
  · rintro ⟨_,H,K,S⟩
    exact (votes K S).block ha H
  intro B
  obtain ⟨z,H,K,S⟩:=(splitting (d:=d) (by decide:0<1) (by decide:1≤2)).mpr
    ⟨B,(onePrice (by decide:2<3)).le⟩
  have E:Deep 3 a (a+1) d z:=fun _ I _ J _ T A=>
    (pow_dvd_pow _ (Nat.add_le_add_left (Nat.le_succ d) _)).trans (K _ I _ J _ T A)
  exact ⟨z,H,fun i I=>(full_agree E i I).1,chosenShort K S⟩

theorem eleven729 :
    (∃z,Feasible 3 6 14 z ∧ (∀i<243,Pair 5 6 z i) ∧ Short 3 5 7 (vote 5 6 z)) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=
  (oneEarlier (a:=5) (d:=6) (by decide)).trans (block_iff (d:=6))

theorem conclude729 (H:Feasible 3 6 14 z) (K:Check 3 5 1 6 z w):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨v,V,_,M⟩:=(block_iff (d:=6)).mp (K.block (by decide) H)
  exact shorter729 V M

#print axioms oneEarlier
#print axioms eleven729
#print axioms conclude729

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
