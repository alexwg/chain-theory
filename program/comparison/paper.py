"""paper: the numbers of the paper against the run (python3 chain_theory.py --check).

The paper's source keeps many of its numbers as macros, in numbers.tex, and its tables in figures/. For
each macro that figures() returns, and for each row of the tables, the value of the run must round to the printed
number. The check lists every other macro that the text uses.
"""
import re
import textwrap
from math import exp, isnan, log, pi, sqrt
from pathlib import Path

from scipy import stats

from theory import borrowed, cosmology, counts, decays, gravity, hadrons, masses, mixing, neutrinos
from theory.counts import ALPHA, LEPTON, NUCLEON, PROTON, V_COUNT
from theory.inputs import bits
from theory.running import pole_over_msbar
from theory.solution import UNIT, Solution
from . import at_measured, compare, horizon, measured, typed
from .measured import BIT_SCALE_BY_G, EV, LATEST, GEV, HBARC, MEV, MPC, NEWTON, PLANCK_MASS, T_NOW
from .standard import SKY
from .texlabels import MEASURED_IN_TEX, ROWS_IN_TEX
from .values import CONSTANTS, FOLLOW, FURTHER, LISTS, Ours


FILES = ('numbers.tex',)
WHERE_USED = ('entangled-pairs.tex', 'supplement.tex', 'anatomies.tex', 'model.tex')

# tables that are compared with the run row by row, and so are left out of the other comparisons
ROW_BY_ROW = ('tab_further', 'tab_columns', 'tab_weak')
EVERYTHING_ELSE = LISTS[FURTHER]
PHYSICS_IN_TEX = {'The constants': LISTS[CONSTANTS], "The proton's mass": ('the proton',),
                  'The electroweak fit': ('the electroweak fit',),
                  'The fit of the mixing': ('the fit of the mixing',),
                  r'\emph{Both lists}': LISTS[CONSTANTS] + LISTS[FOLLOW], 'Hadrons': ('hadrons',),
                  'Decays': ('decays',), 'Particles, neutrinos': ('particles, neutrinos',), 'Atoms': ('atoms',),
                  'Gravity': ('gravity',), 'The early universe': ('the early universe',),
                  'The later universe': ('the later universe',), r'\emph{All of it}': EVERYTHING_ELSE,
                  r'\emph{Every value}': LISTS[CONSTANTS] + LISTS[FOLLOW] + EVERYTHING_ELSE}


# --- the numbers of the run -----------------------------------------------------------------------------------
def selected_scale(kappa):
    """(the scale of the neutrinos' mass matrix that the measured splittings and angles select at our kappa, in eV,
    chi-squared there)."""
    from scipy.optimize import minimize_scalar

    def chi2(scale):
        n = neutrinos.neutrino_mixing(scale, kappa)
        return compare.neutrino_table(dict(dm21=n['D21']*1e5, dm31=n['D31']*1e3,
                                           **{k: n[k] for k in ('s12', 's13', 's23', 'delta')}))
    best = minimize_scalar(chi2, bounds=(0.0263, 0.0267), method='bounded', options=dict(xatol=1e-9))
    return best.x, best.fun


def optical_depth(z, sky, h):
    """the optical depth to a sharp reionization at z, with the first electron of helium at z and the second at
    3.5."""
    helium = 0.2454
    hydrogen = sky.ob*1.87834e-29/1.6735e-24*(1 - helium)  # per cm^3
    each = helium/(4*(1 - helium))
    column = lambda top: cosmology.quad(lambda x: (1 + x)**2/(sky.E(log(1 + x))/h), 0, top)[0]
    return hydrogen*6.6524587e-25*2.99792458e10/(h*1e7/MPC)*((1 + each)*column(z) + each*column(3.5))


def figures():
    """{name of a macro, without its val: value, or (value, our own uncertainty)}, with the lines of the
    comparison."""
    o = Ours()
    s, V, x, nu, sky, rip = o.s, abs(o.s.V), o.values, o.s.nu, o.sky, o.perturbations
    own = o.uncertainty()
    color = Ours(scale='lattice')
    color_own = color.uncertainty()
    published, latest = compare.lines(x, own, 'published'), compare.lines(x, own)
    now = {line.key: line for line in latest}
    miss = {key: line.sigma for key, line in now.items()}

    def square(group=None, keep=(), leave=()):
        """chi-squared of some of the values."""
        some = [line for line in latest if (line.group == group or line.key in keep) and line.key not in leave]
        return compare.total(some, x)[0]
    end, meV, seen = cosmology.inflation_end(), 1e3*EV, sky.look(T_NOW)
    selected, chi2_selected = selected_scale(nu['kappa'])
    phi = mixing.triangle(s.V)
    held = Solution(Ma=BIT_SCALE_BY_G, mb=4.186/GEV)  # with the measured m_b in the place of ours
    higgs = lambda top: Solution(Ma=BIT_SCALE_BY_G, top=top/GEV).Mh*GEV - LATEST['m_H'].value
    a, b = higgs(171.4), higgs(171.7)
    need = 171.4 - a*0.3/(b - a)  # the top's mass at which the Higgs boson has its measured mass
    lP = HBARC*1e-2/(PLANCK_MASS*GEV)  # Planck's length in m
    Lambda = measured.LAMBDA
    rho = Lambda*lP**2/(8*pi)*(PLANCK_MASS*GEV)**4
    count = V_COUNT/(246.21965/GEV)  # the counted vev over the measured one
    bit_GeV, area = s.Ma*GEV, 4*log(2)*lP**2
    amplitude = 1e9*rip['A']
    tau = 0.5*log(amplitude/measured.AS_BY_TAU[0])
    from scipy.optimize import brentq
    z_ionized = brentq(lambda z: optical_depth(z, sky, seen['h']) - tau, 4, 20)
    lattice_ratio = borrowed.given.lam3_t0/borrowed.given.t0_star/borrowed.given.mN_t0/(1 + s.bend)

    def total(name, data):
        lines = latest if data == 'latest' else published
        some = {'constants': LISTS[CONSTANTS], 'follow': LISTS[FOLLOW],
                'both': LISTS[CONSTANTS] + LISTS[FOLLOW], 'weak': ('the electroweak fit',),
                'mixing': ('the fit of the mixing',)}[name]
        return compare.total([line for line in lines if line.group in some], x, data)
    out = dict(
        AlphaInv=1/ALPHA, AlphaInvPlain=1/ALPHA, AeffMu=1/masses.ALPHA_AT_MUON, MuE=s.muon, TauE=s.m_tau,
        MpMe=PROTON, TauRatio=x['tau_mu/e'], MuCountOff=100*(1 - (LEPTON[1]/LEPTON[0])**2/s.muon),
        PCountOff=1e6*((NUCLEON/LEPTON[0])**2/PROTON - 1), PriceBits=log(LEPTON[0]**2*s.v, 2),
        PriceRatio=s.v/V_COUNT, HierExp=log(BIT_SCALE_BY_G/s.v, 2), SinW=s.s2, SinWTick=s.at_Ma[2],
        AlphaInvTick=s.at_Ma[0], Dressing=1/sqrt(2*s.at_Ma[2]), DressingFull=1/sqrt(2*s.at_Ma[2]),
        KappaEff=nu['kappa'], KappaEffFull=nu['kappa'], SinSqTwelve=nu['s12'],
        SinSqThirteen=nu['s13'], SinSqThirteenR=nu['s13'], SinSqTwentyThree=nu['s23'],
        SinSqTwentyThreeR=nu['s23'], NuDelta=nu['delta'], NuMajA=nu['a21'], NuMajB=nu['a31'],
        NuRatio=nu['ratio'], VtdVts=V[2, 0]/V[2, 1], SinTwoBeta=phi[4], AlphaAngle=phi[1],
        AlphaAngleFull=phi[1], GammaAngle=phi[2], GammaAngleFull=phi[2], J=phi[3]*1e5, MsMd=s.d[1]/s.d[0],
        EigDone=s.d[0], EigDtwo=s.u[0], AlD=x['A_l_LEP'], DahEst=x['dalpha_had'],
        AlphaSLattice=(color.values['alpha_s'], color_own['alpha_s']), AlphaSD=x['alpha_s'],
        Rtau=decays.tau_hadrons(s), CosLogTwoNt=gravity.LOG2_HORIZON, CosDeltaSX=end['entropy'],
        CosNBL=(counts.PLACES*sky.left, counts.PLACES*own['f_BL']),
        CosSphFactor=(borrowed.given.c_sph, borrowed.TABLE['c_sph'].error),
        CosKappa=(sky.left, own['f_BL']),
        CosEta=(1e10*sky.eta, 1e10*sky.eta*own['omega_b']/sky.ob), GalTrehOverMX=end['T']/end['mass'],
        Neff=x['N_eff'], CountIn=bits(), Vus=V[0, 1], Vcb=V[1, 2], Vub=V[0, 2], Vud=V[0, 0], Vcd=V[1, 0],
        Vcs=V[1, 1], Vtd=V[2, 0], Vts=V[2, 1], Vtb=V[2, 2], MTau=x['m_tau'], MTauBare=masses.tau(0.0)*MEV,
        DeltaHad=(masses.tau(0.0) - s.m_tau)*MEV, OPs=x['orthoPs'], PPs=x['paraPs'], VCount=V_COUNT*GEV,
        VOut=x['v'], VAboveGF=100*(V_COUNT*GEV/246.21965 - 1), VCutPaperFull=100*(x['v']/246.21965 - 1),
        PriceUV=1e10/LEPTON[0]**2/(246.21965/GEV), MZD=(x['M_Z'], own['M_Z']), MWAlt=x['M_W'],
        GammaW=x['W_width'], MhCountsD=(x['m_H'], own['m_H']), MhD=(x['m_H'], own['m_H']),
        MtD=(x['m_t'], own['m_t']), TopPredicted=x['m_t'], TopCount=x['m_t'], Mb=x['m_b'],
        MtMtCount=x['m_t']/pole_over_msbar(s.q.a6t),  # the running mass in QCD alone
        TopWidth=x['t_width'],
        TopWidthThree=(x['t_width'], own['t_width']), GammaHD=(x['H_width'], own['H_width']),
        GammaHShort=x['H_width'], TauTau=(x['tau_lifetime'], own['tau_lifetime']),
        TauTauCensus=(x['tau_lifetime'], own['tau_lifetime']), Mt=color.s.Ma*GEV/1e18, Ma=bit_GeV/1e18,
        TickLength=HBARC/bit_GeV*1e-2*1e35, GRatio=color.values['G']/LATEST['G'].value,
        GPred=(color.values['G'], color_own['G']), GTestErr=100*color_own['G']/color.values['G'],
        GMiss=100*(BIT_SCALE_BY_G/color.s.Ma - 1), PullGLight=miss['G'], MsD=(x['m_s'], own['m_s']),
        MuMd=x['m_u/m_d'], McMs=x['m_c/m_s'], MtMb=x['m_t/m_b'], MbMs=x['m_b/m_s'], MsMudOneAs=x['m_s/m_ud'],
        MnMp=(x['m_n-m_p'], own['m_n-m_p']), NuScale=nu['scale']*meV, NuMone=nu['m'][0]*meV,
        NuMtwo=nu['m'][1]*meV, NuMthree=nu['m'][2]*meV, NuSum=nu['total']*meV, NuSumFull=nu['total']*meV,
        NuMbeta=nu['beta']*meV, NuMbetaFull=nu['beta']*meV, NuMbb=nu['bb']*meV, NuDmA=x['dm21'],
        NuDmB=x['dm31'], NuSelected=1e3*selected, NuSelChi=chi2_selected,
        NuHigh=100*(nu['scale']*EV/selected - 1), NuChi=compare.neutrino_table(x), MhHeld=held.Mh*GEV,
        MhHeldFull=held.Mh*GEV, TopMbRoute=held.Mt*GEV, TopNeed=need,
        NuMbRoutePct=100*(held.nu['scale']*EV/selected - 1), LambdaThreeMN=lattice_ratio,
        LambdaThreeLight=s.lam3_mN, GLambdaOurs=1e122*gravity.G_LAMBDA, GLambda=Lambda*lP**2*1e122,
        SdS=3*pi/(Lambda*lP**2)/1e122, Nt=12*pi/(Lambda*area)/1e122, RhoLambda=rho*1e47,
        RhoLambdaMeV=rho**0.25*1e12, CosLambda=gravity.G_LAMBDA/lP**2*1e52,
        CountFallE=100*(1 - 246.21965/GEV/V_COUNT),
        CountFallP=100*(1 - 246.21965/GEV/V_COUNT*(2871/67)**2/1836.152673426), CosOmegaLhTwo=sky.oL,
        CosRelicMass=end['mass']*bit_GeV/1e12, RelicMass=end['mass']*bit_GeV/1e12, CosHe=end['H']*bit_GeV/1e12,
        CosOcOb=(sky.ratio, sky.ratio*own['omega_b']/sky.ob*0.93), CosOmegaB=(sky.ob, own['omega_b']),
        CosOmegaC=sky.oc, CosNstar=rip['N'], CosAs=amplitude, CosNs=rip['n'], CosR=1e5*rip['r'],
        CosRunning=1e4*rip['running'], CosHZero=x['H_0'], CosOmegaM=x['Omega_m'],
        CosThetaStar=(x['theta_MC'], own['theta_MC']), CosRd=seen['ruler']*2997.92458,
        CosTau=(tau, 0.5*measured.AS_BY_TAU[1]/measured.AS_BY_TAU[0]), CosZre=z_ionized,
        CosAge=seen['age']*9.7779, CosQZero=seen['q0'], CosTreh=end['T']*bit_GeV/1e15, CosHstarHe=rip['H'],
        CosZacc=(2*sky.oL/(sky.ob + sky.oc + 0.00064))**(1/3) - 1, CosHInf=100*sqrt(sky.oL),
        CosMend=4*pi*12**8/1e9, CosNsLeading=1 - 1.5/rip['N'], CosRelicPerHorizon=24*exp(-end['entropy'])*1e12,
        CosEtaCoef=sky.eta/(counts.PLACES*sky.left*(end['H']/gravity.PLANCK_OVER_BIT)**1.5),
        CosSEight=x['S_8'], CosYp=(x['helium'], own['helium']), GalForestAmp=x['forest_power'],
        GalForestSlope=x['forest_slope'], GalForestSlopeFull=x['forest_slope'], SZeroD=x['angle_cesium'],
        SLowD=x['angle_E158'], KappaZeroD=x['angle_cesium']/s.s2, NConst=30, NFollow=30, NOwn=60, NEWFit=19,
        NMixFit=10, CountFallMu=100*(1 - (963/67)**2/count/206.7682827),
        CountFallTau=100*((3969/67)**2/count/3477.365 - 1), MuCount=s.u[0]*UNIT*MEV, MdCount=s.d[0]*UNIT*MEV,
        MdMu=(s.d[0] - s.u[0])*UNIT*MEV, MtMbFull=mixing.quark_ratios()[0][2]/s.d[2],
        McD=(x['m_c'], own['m_c']), MbD=(x['m_b'], own['m_b']),
        QCDPart=borrowed.given.split_qcd*hadrons.light_difference(s)*MEV, NuMatch=nu['matching'],
        NuFreeA=nu['D21']/(s.newton*s.v**4)*1e-6, NuFreeB=nu['D31']/(s.newton*s.v**4)*1e-8,
        DarkFree=sky.ratio*sqrt(s.newton)*PROTON*1e19,
        FutNtLnTwo=2**(gravity.LOG2_HORIZON - 400)*2.0**400*log(2)/1e122,
        FutTdS=sqrt(sky.oL)*1e7/MPC*1.054571817e-34/(2*pi*1.380649e-23)*1e30, CountFactorWord=269.93/bits(),
        FurtherIn=10*round(compare.within([z for z in latest if z.group not in LISTS[CONSTANTS]])/10),
        CenEW=square('the electroweak fit', leave=('dalpha_had',)), CenLCDM=square(keep=SKY),
        CosChiTwo=square(keep=SKY), CosChiTwoP=stats.chi2.sf(square(keep=SKY), len(SKY)),
        AlphaSChain=Solution(near=s, shift=dict(hadrons=LATEST['dalpha_had'].value - s.dhad)).alpha_s,
        CenVud=miss['V_ud']**2, PullMuMd=abs(miss['m_u/m_d']),
        CenStatus=square('the 30 constants', leave=SKY + measured.NEUTRINOS), MissMZ=abs(now['M_Z'].sigma),
        MissMZPct=abs(now['M_Z'].percent), MissV=abs(now['v'].sigma), MissVPct=abs(now['v'].percent),
        MissTheta=abs(now['theta_MC'].sigma), MissThetaPct=abs(now['theta_MC'].percent),
        MissThetaChi=now['theta_MC'].sigma**2, MissTop=abs(now['m_t'].sigma),
        MissTopPct=abs(now['m_t'].percent),
        FurtherN=5*round(len([1 for line in latest if line.group not in LISTS[CONSTANTS]])/5 - .4),
        ExNear=compare.within([line for line in latest if line.group in LISTS[CONSTANTS]]),
        PullAlpha=miss['alpha'], PullMuE=miss['m_mu'], PullMpMe=miss['m_p'])
    for tag, name in (('Const', 'constants'), ('Follow', 'follow'), ('EWFit', 'weak'), ('MixFit', 'mixing')):
        for new, data in (('', 'published'), ('New', 'latest')):
            chi2, _, p = total(name, data)
            out['Chi' + tag + new], out['P' + tag + new] = chi2, p
    out['ChiFiftyNineD'], _, out['PFiftyNineD'] = total('both', 'published')
    out['ChiNewest'], _, out['PNewest'] = total('both', 'latest')
    out.update(horizon.figures(sky))
    out.update(at_measured.figures(s, selected))
    return ({k: z for k, z in out.items() if isinstance(z, tuple) or not isnan(z)}, latest, published,
            compare.lines(color.values, color_own), x)


# --- the numbers of the paper ---------------------------------------------------------------------------------
def macros(folder):
    """{name: text} of the paper's macros; a file that TeX reads later replaces those of the same name."""
    found = {}
    for name in FILES:
        text = (folder/name).read_text(encoding='utf8')
        for key, value in re.findall(r'\\(?:re)?newcommand\{\\val(\w+)\}\{((?:[^{}]|\{[^{}]*\})*)\}', text):
            found[key] = value
    return found


def parse(text):
    """(value, decimals, error or None) of a printed number, or None."""
    plain = re.sub(r'~?\\cite\{[^}]*\}|\^\{\\dagger\}|\\smash|\\,|\\%|[$\s]', '', text).replace('{}',
        '').replace('{,}', '')
    power = re.fullmatch(r'([-+]?)10\^\{(-?\d+)\}', plain)
    if power:  # a power of ten alone gives the size
        return float(power.group(1) + '1e' + power.group(2)), -int(power.group(2)), None
    m = re.match(r'([-+]?)(\d*)(?:\.(\d+))?(?:\(([\d.]+)\))?(?:\\times10\^\{([-+]?\d+)\})?', plain)
    if not m or not (m.group(2) or m.group(3)):
        return None
    power = int(m.group(5) or 0)
    decimals = len(m.group(3) or '')
    value = float(m.group(1) + (m.group(2) or '0') + '.' + (m.group(3) or '0'))
    error = m.group(4)
    if error is not None:
        error = float(error)*(1 if '.' in error else 10.0**-decimals)*10.0**power
    return value*10.0**power, decimals - power, error


def agrees(printed, x):
    """whether x rounds to the printed number. Large numbers are printed to two or three figures."""
    value, decimals, _ = printed
    half = 0.5*10.0**-decimals
    if decimals == 0 and abs(value) >= 100 and value % 10 == 0:
        half = 5.0
    return abs(x - value) <= half*1.02


def rows(path):
    """the cells of each row of a table."""
    for line in path.read_text(encoding='utf8').split('\n'):
        cells = [c.strip() for c in line.rstrip().removesuffix('\\\\').split('&')]
        if len(cells) in (6, 7, 8) and line.rstrip().endswith('\\\\') and cells[0] in ROWS_IN_TEX:
            yield ROWS_IN_TEX[cells[0]], cells


def check(folder=''):
    """(the report as lines, the number of disagreements)."""
    folder = Path(folder) if folder else Path(__file__).resolve().parent.parent.parent/'paper'
    if not (folder/'numbers.tex').exists():
        return ['%s holds no source of the paper: name the folder with numbers.tex and figures/'
                % folder], 1
    run, latest, published, by_color, values = figures()
    printed = macros(folder)
    texts = {name: (folder/name).read_text(encoding='utf8') for name in WHERE_USED if (folder/name).exists()}
    texts.update(('figures/' + p.name, p.read_text(encoding='utf8'))
                 for p in sorted((folder/'figures').glob('tab_*.tex')) if p.stem not in ROW_BY_ROW)
    sources = '\n'.join(texts.values())
    used = set(re.findall(r'\\val([A-Za-z]+)', sources)) if any(name in texts for name in WHERE_USED) else set()
    in_text = bool(used)
    used = used or set(printed)
    out, bad, count = ['OUR VALUES (macros)'], [], 0
    for key, x in run.items():
        here = parse(printed[key]) if key in printed else None
        if here is None:
            continue
        count += 1
        x, error = x if isinstance(x, tuple) else (x, None)
        if key == 'CountFactorWord' and here[0] % 10 == 0:  # "about 20 times"
            x = round(x, -1)
        if not agrees(here, x):
            bad.append('  %-20s printed %-22s the run gives %.10g' % (key, printed[key], x))
        elif error and here[2] and abs(error/here[2] - 1) > 0.5/max(1, here[2]*10.0**here[1]) + 0.05:
            bad.append('  %-20s printed %-22s the run\'s uncertainty is %.2g' % (key, printed[key], error))
    out += ['  %d compared, %d disagree' % (count, len(bad))] + bad
    faults = len(bad)
    bad, count = [], 0
    for name, key in MEASURED_IN_TEX.items():
        if name in printed:
            text = typed.plain(printed[name], printed)
            # the uncertainty follows the macro in the text, wherever it is used
            behind = set(re.findall(r'\\val%s\{\}((?:\([\d.]+\)|\^\{\+[\d.]+\}_\{-[\d.]+\}))' % name, sources))
            entry = LATEST[key]
            for error in sorted(behind) or ['']:
                number = typed.numbers(text + error)[0]
                count += 1
                same = typed.is_measured if number.up else lambda e, n: typed.same_digits(e.value, n)
                if not same(entry, number):
                    bad.append('  %-20s printed %-22s the latest value is %.10g' % (name, text + error, entry.value))
    out += ['', 'MEASURED VALUES (macros)', '  %d compared, %d disagree' % (count, len(bad))] + bad
    faults += len(bad)
    by_key = {line.key: line for line in latest}
    by_average, color = {line.key: line for line in published}, {line.key: line for line in by_color}
    ratio = lambda line: line._replace(ours=line.ours/line.measured) if line.key == 'G' else line
    # tab_weak compares with the published averages, to which the Standard Model's own fit is made
    for name, columns in (('tab_further', ((by_key, 2, 4, 5),)),
                          ('tab_columns', ((by_key, 2, 3, 4), (color, 5, 6, 7))),
                          ('tab_weak', ((by_average, 1, 3, 4),))):
        path = folder/'figures'/(name + '.tex')
        if not path.exists():
            continue
        bad, count, seen = [], 0, 0
        for key, cells in rows(path):
            seen += 1
            for source, *where in columns:
                line = ratio(source[key])
                for at, x in zip(where, (line.ours, line.sigma, line.percent)):
                    here = parse(cells[at]) if at < len(cells) else None
                    if here is None or isnan(x):
                        continue
                    count += 1
                    if not agrees(here, x):
                        bad.append('  %-20s printed %-22s the run gives %.6g' % (key, cells[at], x))
        out += (['', 'TABLE figures/%s.tex' % name,
                 '  %d rows, %d numbers compared, %d disagree' % (seen, count, len(bad))] + bad)
        faults += len(bad)
    path = folder/'figures'/'tab_by_physics.tex'
    if path.exists():
        bad, count = [], 0
        for name, groups in PHYSICS_IN_TEX.items():
            line = next(z for z in path.read_text(encoding='utf8').split('\n') if name + ' &' in z and '&' in z)
            cells = [c.strip() for c in line.split('&')]
            mine = [z for z in latest if z.group in groups]
            chi2, n, p = compare.total(mine, values)
            for cell, x in zip(cells[1:6], (len(mine), compare.within(mine), n, chi2, p)):
                here = parse(cell)
                if here is not None and 'val' not in cell:
                    count += 1
                    if not agrees(here, x):
                        bad.append('  %-24s printed %-18s the run gives %.4g' % (name, cell, x))
        out += (['', 'TABLE figures/tab_by_physics.tex',
                 '  %d numbers compared, %d disagree' % (count, len(bad))] + bad)
        faults += len(bad)
    count, alone = typed.averages(texts, printed)
    out += (['', 'PUBLISHED AVERAGES IN THE TEXT', '  %d found, %d without the latest value beside them'
             % (count, len(alone))] + ['  %-34s printed %-28s an average of %s' % finding for finding in alone])
    faults += len(alone)
    totals = [compare.total([z for z in which if z.group in groups], values, data)[0]
              for data, which in (('latest', latest), ('published', published))
              for groups in [*LISTS.values(), sum(LISTS.values(), ()), LISTS[CONSTANTS] + LISTS[FOLLOW],
                             *((g,) for g in {z.group for z in which})]]
    one, averaged = ({key: [z for z in which if z.key == key] for key in by_key} for which in (latest, published))
    others = [x[0] if isinstance(x, tuple) else x for x in run.values()]
    own = {line.key: line.own for line in latest}
    own.update({key: 0.0 for key in values if key not in own})
    agree, by_print, bad, unjudged = typed.check(texts, printed, values, own, others, one, averaged, totals)
    out += (['', 'NUMBERS TYPED IN THE TEXT, in %d files: differences, percentages, chi-squared, our values in tables'
             % len(texts), '  %d compared with the run, %d disagree' % (agree, len(bad))]
            + ['  %-34s printed %-24s the run gives %s' % finding for finding in bad]
            + ['  %d more are the difference of the two numbers beside them, for values by another way or under '
               'another assumption' % by_print,
               '  %d are not compared, since no measured number stands beside them' % len(unjudged)])
    faults += len(bad)
    missing = sorted(k for k in used & set(printed) if k not in run and not k.endswith('Meas')
                     and k not in MEASURED_IN_TEX)
    out += ['', 'NOT GIVEN BY THIS PROGRAM: %d macros %s' % (
        len(missing), 'of the text' if in_text else 'of these files'),
            *textwrap.wrap(', '.join(missing), 118, initial_indent='  ', subsequent_indent='  ')]
    return out, faults
