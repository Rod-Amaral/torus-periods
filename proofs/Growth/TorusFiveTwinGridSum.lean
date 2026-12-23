import TorusFiveTwinGridRoom
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

theorem minimum : ∀x:V, 1 + (if times 8 x=0 then 1 else 0)+
    2*(if times 4 x=0 then 1 else 0)+4*(if times 2 x=0 then 1 else 0)≤
    score x X+score x Y+score x Z:=by decide +kernel

variable (B:Plate m)
theorem Plate.level0 (i j:Fin m) : times 8 (B.vec i j)=0 ↔ B.top j=B.top i:=by
  rw [first]
  exact ((ink_eq _ 0).trans sub_eq_zero)

theorem Plate.level1 (i j:Fin m) :
    times 4 (B.vec i j)=0 ↔ B.top j=B.top i ∧ B.mark j=B.mark i:=by
  constructor
  · intro E
    have X:Lead 4 (B.vec i j) 0:=E
    have Y:=(B.level0 i j).mp X.even
    exact ⟨Y,sub_eq_zero.mp ((second X.even).unique X)⟩
  rintro ⟨h,g⟩
  exact B.snd h (show B.mark j=B.mark i+0 by simpa using g)

theorem divide (S:Finset (Fin m)) (i:Fin m) (h:i ∈ S) :
    ((univ.erase i).filter (· ∈ S)).card+1=S.card:=by
  rw [show (univ.erase i).filter (· ∈ S)=S.erase i by ext;simp,card_erase_add_one h]


theorem Plate.aggregate (L:Short B) (i:Fin m) :
    m+B.n (B.top i)+2*B.cnt (B.top i) (B.mark i)+
    4*((univ.erase i).filter (fun j=>times 2 (B.vec i j)=0)).card ≤ 20+lim m:=by
  have E:=Nat.add_le_add (Nat.add_le_add (B.allocation i X (by decide) (L.all _))
    (B.allocation i Y (by decide) (L.all _))) (B.allocation i Z (by decide) (L.all _))
  rw [←sum_add_distrib,←sum_add_distrib,L.vertical,
    L.horizontal Y (by decide) (by decide),L.horizontal Z (by decide) (by decide)] at E
  have S:=(sum_le_sum (s:=univ.erase i) (fun j _=>minimum (B.vec i j))).trans E
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    ←card_filter,←card_filter,←card_filter,sum_const,smul_eq_mul,mul_one,
    show (univ.erase i).card=m-1 by simp] at S
  have A:=divide (B.suit (B.top i)) i (by simp [suit])
  have X:=divide (B.cell (B.top i) (B.mark i)) i (by simp [cell,suit])
  simp only [B.level0,B.level1] at S
  unfold n cnt
  simp only [cell,suit,mem_filter,mem_univ,true_and] at A X ⊢
  omega

def Plate.gap (f g:U) := m+B.n f+2*B.cnt f g≤16+lim m ∧
  ∃d:U,d≠0 ∧ d≠X ∧ B.n (f+d)=0 ∧ B.cnt f (g+d)=0

theorem Plate.need_gap (L:Short B) (h:B.top j=B.top i) (g:B.mark j=B.mark i)
    (t:B.bit j=B.bit i) (ij:i≠j) : B.gap (B.top i) (B.mark i):=by
  have z:=B.trd h g (show B.bit j=B.bit i+0 by simpa using t)
  have R:=B.aggregate L i
  have P:0<((univ.erase i).filter (fun j=>times 2 (B.vec i j)=0)).card:=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ij.symm,mem_univ _⟩,z⟩⟩
  have w:=fourth z
  generalize digit 8 (B.z j)-digit 8 (B.z i)=d at w
  have nd:d≠0:=by
    rintro rfl;exact ij (B.inj (sub_eq_zero.mp (score_zero w)).symm)
  have E:=B.room i nd (L.all _) j h g 8 (.inl ij) (score8 w nd)
  have G:=L.ax nd
  have nx:d≠X:=by
    rintro rfl
    rw [L.vertical,lim] at E
    have Q:=L.le;omega
  exact ⟨by omega,d,nd,nx,by omega,by omega⟩

theorem Plate.unique (L:Short B) (h:¬B.gap f g) : Set.InjOn B.bit (↑(B.cell f g)):=by
  intro i hi j hj eq
  obtain ⟨u,v⟩:=(B.mem _ _ _).mp hi
  obtain ⟨a,b⟩:=(B.mem _ _ _).mp hj
  by_contra ne
  have e:=B.need_gap L (a.trans u.symm) (b.trans v.symm) eq.symm ne
  rw [u,v] at e;exact h e

theorem Plate.hatch (L:Short B) (h:¬B.gap f g) (m:2≤B.cnt f g) : ∃e:U,e≠0 ∧ B.dbl f g e:=by
  obtain ⟨i,hi,j,hj,n⟩:=one_lt_card.mp (show 1<(B.cell f g).card from m)
  have ne:B.bit j≠B.bit i:=fun eq=>n (B.unique L h hi hj eq.symm)
  obtain ⟨u,v⟩:=(B.mem _ _ _).mp hi
  obtain ⟨a,b⟩:=(B.mem _ _ _).mp hj
  exact ⟨B.bit j-B.bit i,sub_ne_zero.mpr ne,i,j,u,a,v,b,(add_sub_cancel _ _).symm⟩

theorem Plate.triangle (L:Short B) (h:¬B.gap f g) (m:3≤B.cnt f g) (_hd:d≠0) : B.dbl f g d:=by
  have n:3≤((B.cell f g).image B.bit).card:=by rw [card_image_of_injOn (B.unique L h)];exact m
  obtain ⟨x,hx,hy⟩:=resolve _ n d
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨j,hj,s⟩:=mem_image.mp hy
  obtain ⟨u,v⟩:=(B.mem _ _ _).mp hi
  obtain ⟨a,b⟩:=(B.mem _ _ _).mp hj
  exact ⟨i,j,u,a,v,b,s⟩


#print axioms Plate.triangle

end Torus.Weave
