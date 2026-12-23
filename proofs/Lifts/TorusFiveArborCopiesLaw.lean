import TorusFiveArborCopiesBound
namespace Torus.Projection.Box.Copies
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {g:κ→Finset ι} {S T:Finset κ} {V W:Finset ι} {i j l:κ}

def Valid (m n t:ℕ) (f:Fin t×Fin m→Point):Prop:=
  ∀i j l,i≠j → i≠l → j≠l → Line m n (f i) (f j) (f l) →
    i.1≠j.1 ∧ i.1≠l.1 ∧ j.1≠l.1

def part (m:ℕ) (i:Fin t):Finset (Fin t×Fin m):=univ.image (fun x=>(i,x))

theorem mem_part {i:Fin t} {x:Fin t×Fin m}:x∈part m i ↔ x.1=i:=by
  rcases x with ⟨j,y⟩
  simp [part,eq_comm]

theorem Valid.family {F:Fin t×Fin m→Point} (H:Valid m n t F):
    Family m n F (part m) univ:=by
  constructor
  · intro i _
    rw [part,card_image_of_injective _ (fun x y e=>congrArg Prod.snd e),card_univ,
      Fintype.card_fin]
  · intro i _ j _ N
    exact disjoint_left.mpr fun _ X Y=>N ((mem_part.mp X).symm.trans (mem_part.mp Y))
  intro i _ j _ _ x X y Y z Z A B C L
  obtain ⟨U,V,W⟩:=H _ _ _ A B C L
  simp only [mem_union,mem_part] at X Y Z
  grind

/-- Exact optimum for the local condition of Transfer.localCap. -/
theorem valid_iff (ha:0<a) (K:2≤t):
    (∃f,Valid (p^a) (p^b) t f) ↔ t≤p^(b+1-heightIndex p a):=by
  constructor
  · rintro ⟨f,H⟩
    simpa using H.family.bound ha
  intro R
  have B:heightIndex p a≤b:=by
    by_contra! L
    rw [Nat.sub_eq_zero_of_le L,pow_zero] at R
    omega
  have T:=Transfer.localCap (p:=p) (a:=a) (b:=heightIndex p a)
    (k:=b-heightIndex p a) ha ((power_full_iff (prime p) ha).mpr le_rfl)
    (show t≤p^(b-heightIndex p a+1) by rwa [show b-heightIndex p a+1=b+1-heightIndex p a by omega])
  rw [Nat.add_sub_of_le B] at T
  exact T

theorem optimum (ha:0<a) (K:2≤t):
    (∃f,Valid (p^a) (p^b) t f) ↔ heightIndex p a+Nat.clog p t≤b+1:=by
  rw [valid_iff ha K,←Nat.clog_le_iff_le_pow (prime p).one_lt]
  have C:0<Nat.clog p t:=by
    by_contra! X
    have Q:=(Nat.clog_le_iff_le_pow (prime p).one_lt).mp X
    rw [pow_zero] at Q
    omega
  omega

#print axioms valid_iff
#print axioms optimum

end Torus.Projection.Box.Copies
