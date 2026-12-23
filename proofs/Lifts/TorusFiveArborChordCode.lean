import TorusFiveArborChordTag
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}

def Ordered (G:Finset (Fin n × Fin n)):Prop:=∀e∈G,e.1<e.2

abbrev Idx (G:Finset (Fin n × Fin n)):=Fin n ⊕ ↥G

def code (G:Finset (Fin n × Fin n)):Idx G→ℤ
  | .inl i=>tag i
  | .inr e=> -(tag e.val.1+tag e.val.2)

theorem bounds (x:Idx G): -4*width n<code G x ∧ code G x<2*width n:=by
  have P:=large n
  cases x with
  | inl i =>simp only [code];have:=low i;have:=high i;omega
  | inr e =>
    simp only [code]
    have:=low e.val.1;have:=high e.val.1
    have:=low e.val.2;have:=high e.val.2
    omega

theorem signs (i:Fin n) (e:↥G):
    0<code G (.inl i) ∧ code G (.inr e)<0:=by
  simp only [code]
  have:=large n;have:=low i;have:=low e.val.1;have:=low e.val.2
  omega

theorem unique (H:Ordered G):Function.Injective (code G):=by
  rintro (i|e) (j|f) E
  · exact congrArg Sum.inl (injective n E)
  · exact False.elim (((signs i f).2.trans (signs i f).1).ne E.symm)
  · exact False.elim (((signs j e).2.trans (signs j e).1).ne E)
  simp only [code,neg_inj] at E
  rcases sidon E with ⟨A,B⟩|⟨A,B⟩
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext A B))
  have M:=H _ e.property
  have L:=H _ f.property
  rw [A,B] at M
  exact False.elim (M.not_ge L.le)

theorem cast_eq {a b:ℤ} (L:-(q:ℤ)<a-b) (U:a-b<q):
    ((a:ZMod q)=(b:ZMod q)) ↔ a=b:=by
  refine ⟨fun E=>?_,fun E=>congrArg _ E⟩
  have D:=(ZMod.intCast_eq_intCast_iff ..).mp E.symm
  have V:=Int.modEq_iff_dvd.mp D
  by_cases K:a-b=0
  · omega
  by_cases W:0<a-b
  · have:=Int.le_of_dvd W V;omega
  have:=Int.le_of_dvd (show 0< -(a-b) by omega) (dvd_neg.mpr V)
  omega

def Big (n q:ℕ):Prop:=12*width n<q

theorem distinct (H:Ordered G) (K:Big n q):
    Function.Injective (fun i:Idx G=>(code G i:ZMod q)):=by
  intro i j E
  apply unique H
  have :=bounds i;have:=bounds j;have:=large n
  unfold Big at K
  exact (cast_eq (q:=q) (a:=code G i) (b:=code G j) (by omega) (by omega)).mp E

theorem zero (K:Big n q) (i j k:Idx G):
    (code G i:ZMod q)+code G j+code G k=0 ↔ code G i+code G j+code G k=0:=by
  have :=bounds i;have:=bounds j;have:=bounds k;have:=large n
  unfold Big at K
  rw [←Int.cast_add,←Int.cast_add,←Int.cast_zero (R:=ZMod q)]
  exact cast_eq (by omega) (by omega)

end Chord

end Torus.Compression.Repair
