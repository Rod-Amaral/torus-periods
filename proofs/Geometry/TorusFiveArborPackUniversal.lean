import TorusFiveArborPackForce
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

def Universal (r s p a b D:ℕ):Prop:=
  ∀n,∀g:Fin n→Point,Cap (r*p^a) (s*p^b) g → Recode r s p a b D g

theorem floor (co:(r*s).Coprime p) (U:Universal r s p a b D):b≤D:=by
  let c:Fin 2→ℤ:=fun i=>i.val
  have E:Cap r s (fun _:Fin 2=>(0,0)):=by
    intro i j k ij ik jk
    omega
  obtain ⟨q,G,Q,T⟩:=realizeColumns co E c a b
  obtain ⟨W,R,_,F⟩:=U _ q G
  obtain ⟨j,J,V,N⟩:=F 0 1 (by decide)
  change (p:ℤ)^j∣(q 1).1-(q 0).1 at V
  have X:=((Q 0).symm.of_dvd (pow_dvd_pow _ J.le)).trans ((Int.modEq_iff_dvd.mpr V).trans ((Q 1).of_dvd
    (pow_dvd_pow _ J.le)))
  have j0:j=0:=by
    by_contra A
    have H:=Int.modEq_iff_dvd.mp (X.of_dvd (dvd_pow_self _ A))
    have L:(p:ℤ)∣1:=by simpa [c] using H
    exact (prime p).not_dvd_one (by exact_mod_cast L)
  have B (i:Fin 2):W i≡0 [ZMOD (p:ℤ)^b]:=by
    refine Int.ModEq.trans ?_ (T i)
    rw [←Int.natCast_pow]
    exact (R i).of_dvd (Int.ofNat_dvd.mpr (dvd_mul_left _ _))
  by_contra! L
  exact N (Int.modEq_iff_dvd.mp (((B 0).trans (B 1).symm).of_dvd
    (pow_dvd_pow _ (by omega:j+D+1≤b))))

theorem universal_iff (hr:0<r) (hs:0<s) (co:(r*s).Coprime p) (ha:0<a):
    Universal r s p a b D ↔ b≤D ∧ tau r s<threshold p a (p^(D-b)+1):=by
  constructor
  · intro U
    have V:=floor co U
    refine ⟨V,?_⟩
    have K:Universal r s p a b (b+(D-b)):=by rwa [Nat.add_sub_of_le V]
    obtain ⟨g,G⟩:=tau_spec hr hs
    have J:=(sharp (p:=p) (a:=a) (n:=p^(D-b)) (univ:Finset (Fin (tau r s)))).mp
    simp only [card_univ,Fintype.card_fin] at J
    apply J
    intro cols
    obtain ⟨q,C,Q,T⟩:=realizeColumns co G cols a b
    exact force ha (K _ q C) Q T
  rintro ⟨L,T⟩ n g G
  rw [←Nat.add_sub_of_le L]
  exact (materialize ha co G).mp (automatic hr co G T)

#print axioms floor
#print axioms universal_iff

end Packing

end Torus.Compression
