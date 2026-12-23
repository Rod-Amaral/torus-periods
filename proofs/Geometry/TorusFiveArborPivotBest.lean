import TorusFiveArborPivotApply
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Rows
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {c₀:Fin (p^a)→ℕ}

variable {e:ℕ→ℕ} {σ:Fin (p^a)→Fin (p^k)}

noncomputable def best (p a m D:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  Nat.findGreatest (fun d=>DeepAt p a m d z x) D

omit [Fact p.Prime] in
theorem strongest (L:Lip p z) (x:ℕ):
    best p a m D z x≤D ∧ DeepAt p a m (best p a m D z x) z x ∧
      ∀d≤D,DeepAt p a m d z x → d≤best p a m D z x:=by
  let P:=fun d=>DeepAt p a m d z x
  have E:P 0:=fun _ _ _ _ _ _ _ Q=>L Q
  exact ⟨Nat.findGreatest_le (P:=P) _,Nat.findGreatest_spec (P:=P) (Nat.zero_le D) E,
    fun _ W K=>Nat.le_findGreatest (P:=P) W K⟩

omit [Fact p.Prime] in
theorem better (L:Lip p z) (S:Selection p a m D z w e):
    Selection p a m D z w (best p a m D z):=by
  have B {i j:ℕ} (I:i<p^a) (J:j<p^a) (Q:Clash p a w (best p a m D z) i j):
      Clash p a w e i j:=
    ⟨fun F=>Q.1 (F.higher ((strongest L _).2.2 _ (S.bound _ I) (S.deep _ I))),
      fun F=>Q.2 (F.higher ((strongest L _).2.2 _ (S.bound _ J) (S.deep _ J)))⟩
  exact ⟨S.lip,S.get,fun _ _=>(strongest L _).1,fun _ _=>(strongest L _).2.1,S.short,
    fun _ I _ J ij Q=>S.across _ I _ J ij (B I J Q),
    fun _ I _ J _ T ij il jl A C F=>S.triangles _ I _ J _ T ij il jl
      (B I J A) (B J T C) (B T I F)⟩

theorem ofChoices (L:Lip p z) (am:a≤m) (Q:Choices p a m D z):
    Works p a m D z:=by
  obtain ⟨w,W⟩:=Q.pick L
  have K {i j:ℕ} (I:i<p^a) (J:j<p^a) (ij:i≠j):
      ¬Clash p a w (best p a m D z) i j:=by
    intro N
    rcases Shallower.total p a m z i j with B|B
    · obtain ⟨d,A,T,F,_⟩:=W.transfer am I J ij B
      exact N.2 (F.higher ((strongest L _).2.2 d A T))
    obtain ⟨d,A,T,F,_⟩:=W.transfer am J I ij.symm B
    exact N.1 (F.symm.higher ((strongest L _).2.2 d A T))
  refine ⟨w,best p a m D z,W.lip,?_,fun _ _=>(strongest L _).1,
    fun _ _=>(strongest L _).2.1,W.short am,fun _ I _ J ij N=>False.elim (K I J ij N),
    fun _ I _ J _ _ ij _ _ N=>False.elim (K I J ij N)⟩
  intro i I
  obtain ⟨u,T,U,_,M⟩:=W.get i I
  exact ⟨u,T,U,M⟩

#print axioms better
#print axioms ofChoices

end Rows

end Pivot

end Torus.Compression
