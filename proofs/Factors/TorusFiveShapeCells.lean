import TorusFiveShapeCount
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

open Finset Transfer

abbrev Cell (a:ℕ) := Fin (2^a) × Fin (2^(2*a-1))
abbrev Slot (a:ℕ) := Fin 2 × Fin (2^a)
abbrev Layers (a:ℕ) := Fin 2 → Layer a

def IsFull (a:ℕ) (S:Finset (Cell a)) : Prop :=
  S.card=2*2^a ∧ ∀ A∈S,∀ B∈S,∀ C∈S,A≠B → A≠C → B≠C →
    ¬Line (2^a) (2^(2*a-1)) (reprPoint A) (reprPoint B) (reprPoint C)

abbrev Full (a:ℕ) := {S:Finset (Cell a) // IsFull a S}

def slot (P:Cell a) : Slot a := (⟨P.2.val%2,by omega⟩,P.1)

variable (ha:0<a) (P:Layers a)

def raw (i:Slot a) : Point := tag 2 0 (Torus.Tree.pt 2 (P i.1).z i.2.val) i.1.val

theorem raw_y (i:Slot a) : (raw P i).2=i.1.val+2*(P i.1).z i.2.val := by
  simp [raw,tag,Torus.Tree.pt]

include ha

theorem raw_bounds (i:Slot a) : 0≤(raw P i).2 ∧ (raw P i).2<((2^(2*a-1):ℕ):ℤ) := by
  have g:=(P i.1).lim i.2.val
  have e:=i.1.isLt
  rw [raw_y,Nat.cast_pow,Nat.cast_ofNat,show 2*a-1=2*a-2+1 by omega,pow_succ']
  omega

def cell (ha:0<a) (P:Layers a) (i:Slot a) : Cell a :=
  (i.2,⟨(raw P i).2.toNat,by have := raw_bounds ha P i;omega⟩)

theorem read_cell (i:Slot a) : slot (cell ha P i)=i := by
  refine Prod.ext ?_ rfl
  apply Fin.ext
  change (raw P i).2.toNat%2=i.1.val
  have g:=(raw_bounds ha P i).1
  rw [raw_y] at g ⊢
  omega

theorem cell_repr (i:Slot a) : reprPoint (cell ha P i)=raw P i :=
  Prod.ext rfl (Int.toNat_of_nonneg (raw_bounds ha P i).1)

theorem raw_cap : Cap (2^a) (2^(2*a-1)) (raw P) := by
  let Q (i:Slot a) := Torus.Tree.pt 2 (P i.1).z i.2.val
  have pair (i j l:Slot a) (ij:i≠j) (il:i≠l) (jl:j≠l)
      (h:Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (raw P i) (raw P j) (raw P l)) : i.1≠j.1 := by
    obtain ⟨i,x⟩:=i
    obtain ⟨j,y⟩:=j
    obtain ⟨l,u⟩:=l
    change i≠j
    intro e
    subst j
    have xy : x≠y:=fun e => ij (Prod.ext rfl e)
    by_cases q:i=l
    · subst l
      exact (P i).ok.free _ x.isLt _ y.isLt _ u.isLt (fun e => xy (Fin.ext e))
        (fun e => il (Prod.ext rfl (Fin.ext e))) (fun e => jl (Prod.ext rfl (Fin.ext e)))
        (one_label (b:=2*a-1) (k:=0) (i:=i.val) (A:=Q (i,x)) (B:=Q (i,y)) (C:=Q (i,u)) h)
    apply two_labels (b:=2*a-1) (k:=0) (A:=Q (i,x)) (B:=Q (i,y)) (C:=Q (l,u))
      (by omega) ha i.isLt l.isLt (fun e => q (Fin.ext e)) _ _ _ h
    · exact fun d => xy (Fin.ext ((mod_nat.mp d).eq_of_lt_of_lt x.isLt y.isLt))
    · simp only [Q,Torus.Tree.pt,←mul_sub];exact dvd_mul_right _ _
    intro d _ hd
    simp only [Q,Torus.Tree.pt,←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ ((P i).ok.lip hd)
  intro i j l ij il jl line
  obtain ⟨u,v,r,s,hx,hy,hz,hw⟩:=line
  simp only [Int.natCast_pow,Nat.cast_ofNat] at hx hy hz hw
  have h : Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (raw P i) (raw P j) (raw P l) :=
    ⟨u*r,u*s,v*r,v*s,hx.symm,hy.symm,hz.symm,hw.symm,by ring⟩
  have d:=pair i j l ij il jl h
  have e:=pair i l j il ij jl.symm h.swap
  have g:=pair j l i jl ij.symm il.symm h.rotate
  omega

def assemble (ha:0<a) (P:Layers a) : Full a := by
  have inj : Function.Injective (cell ha P) := Function.LeftInverse.injective (g:=slot) (read_cell ha P)
  refine ⟨univ.image (cell ha P),by simp [card_image_of_injective _ inj,Slot],?_⟩
  intro A hA B hB C hC
  obtain ⟨i,_,rfl⟩:=mem_image.mp hA
  obtain ⟨j,_,rfl⟩:=mem_image.mp hB
  obtain ⟨l,_,rfl⟩:=mem_image.mp hC
  intro ij il jl
  rw [cell_repr,cell_repr,cell_repr]
  exact raw_cap ha P i j l (mt (congrArg _) ij) (mt (congrArg _) il) (mt (congrArg _) jl)

#print axioms raw_cap
#print axioms assemble
end Torus.Dyadic
