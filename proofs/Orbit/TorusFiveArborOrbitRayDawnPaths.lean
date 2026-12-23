import TorusFiveArborOrbitRayDawnCore
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


abbrev Path (G:Type):=Σ_:G,G×G

def paths (T B:Finset G) (K:ℕ) (Y:Finset G) (x z:G):Finset (Path G):=
  (middle T B K Y x z).sigma (fun y=>
    (right T B x ∩ right T B y)×ˢ(right T B z ∩ right T B y))

def code (x z:G) (p:Path G):G×G×G×G:=(x/p.2.1,p.1/p.2.1,p.1/p.2.2,z/p.2.2)

def unpack (c:G×G×G×G):G:=c.1/c.2.1*(c.2.2.1/c.2.2.2)

def records (B:Finset G):=B×ˢB×ˢB×ˢB

omit [Fintype G] in
theorem code_inj (x z:G):Function.Injective (code x z):=by
  rintro ⟨y,u,v⟩ ⟨y',u',v'⟩ H
  simp only [code,Prod.mk.injEq] at H
  have E:u=u':=by simpa using H.1
  have A:v=v':=by simpa using H.2.2.2
  subst u'
  subst v'
  have C:y=y':=by simpa using H.2.1
  rw [C]

omit [Fintype G] in
theorem paths_le (T B:Finset G) (K:ℕ) (Y:Finset G) (x z:G):
    (paths T B K Y x z).card≤((records B).filter (fun c=>unpack c=x/z)).card:=by
  apply card_le_card_of_injOn (code x z) _ (code_inj x z).injOn
  rintro ⟨y,u,v⟩ I
  obtain ⟨_,H⟩:=mem_sigma.mp I
  obtain ⟨L,R⟩:=mem_product.mp H
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact mem_product.mpr ⟨(mem_filter.mp (mem_inter.mp L).1).2,
      mem_product.mpr ⟨(mem_filter.mp (mem_inter.mp L).2).2,
      mem_product.mpr ⟨(mem_filter.mp (mem_inter.mp R).2).2,
        (mem_filter.mp (mem_inter.mp R).1).2⟩⟩⟩
  simp only [code,unpack]
  simp only [div_eq_mul_inv]
  group

omit [Fintype G] in
theorem paths_many (I:x∈core T B K Y) (J:z∈core T B K Y)
    (L:Y⊆T) (H:T.card≤K^3*Y.card) (V:16≤K):
    T.card^3≤K^16*(paths T B K Y x z).card:=by
  have P:=(enough_middle I J)
  have D:T.card≤K^4*(middle T B K Y x z).card:=by
    calc
      _≤K^3*(K*(middle T B K Y x z).card):=H.trans
        (Nat.mul_le_mul_left _ (P.trans (Nat.mul_le_mul_right _ (by omega))))
      _=_:=by ring
  have A:(middle T B K Y x z).card*T.card^2≤K^12*(paths T B K Y x z).card:=by
    rw [paths,card_sigma]
    apply lower
    intro y R
    rw [card_product]
    exact enough_path I J L R
  nlinarith only [Nat.mul_le_mul_right (T.card^2) D,Nat.mul_le_mul_left (K^4) A]

end
end Torus.Duplex.Ridge.Dawn
