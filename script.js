console.log("🚗 Vehicle Intelligence System Loading...");
// Expanded map dimensions
const mapWidth = 1200;
const mapHeight = 900;
// Cities with coordinates based on real latitude and longitude, projected to a spread-out scale
const cities = {
  'Bengaluru': { x: 600, y: 113 }, // Southeast
  'Mysuru': { x: 415, y: 0 }, // South (slightly SW of Bengaluru)
  'Hubballi': { x: 121, y: 517 }, // North-central
  'Mangaluru': { x: 69, y: 103 }, // West / coast-ish
  'Belagavi': { x: 0, y: 600 } // Northwest
};
// Additional towns and villages
const towns = {
  'Ballari': { x: 470, y: 482 },
  'Shimoga': { x: 208, y: 275 },
  'Tumakuru': { x: 505, y: 176 },
  'Davanagere': { x: 276, y: 367 },
  'Hassan': { x: 311, y: 120 },
  'Mandya': { x: 466, y: 37 },
  'Udupi': { x: 47, y: 176 },
  'Chikkamagaluru': { x: 246, y: 172 },
  'Ramanagara': { x: 540, y: 69 },
  'Chikkaballapura': { x: 627, y: 191 },
  'Channapatna': { x: 526, y: 59 }
};
// All places for avoidance and checks
const allPlaces = { ...cities, ...towns };
// Scale and center cities to expanded map
const scale = 1.2;
const oldCenterX = 241, oldCenterY = 267;
Object.entries(cities).forEach(([k, c]) => {
  c.x = (c.x - oldCenterX) * scale + mapWidth / 2;
  c.y = (c.y - oldCenterY) * scale + mapHeight / 2;
});
// Scale and center towns similarly
Object.entries(towns).forEach(([k, t]) => {
  t.x = (t.x - oldCenterX) * scale + mapWidth / 2;
  t.y = (t.y - oldCenterY) * scale + mapHeight / 2;
});
// Road connections for sampling bias
const connections = [
  ['Bengaluru','Mysuru'],
  ['Mysuru','Hubballi'],
  ['Hubballi','Mangaluru'],
  ['Mangaluru','Belagavi'],
  ['Bengaluru','Hubballi'],
  ['Bengaluru','Mangaluru'],
  ['Mysuru','Mangaluru'],
  ['Hubballi','Belagavi'],
  ['Bengaluru', 'Tumakuru'],
  ['Tumakuru', 'Chikkaballapura'],
  ['Bengaluru', 'Ramanagara'],
  ['Ramanagara', 'Channapatna'],
  ['Channapatna', 'Mandya'],
  ['Mandya', 'Mysuru'],
  ['Mysuru', 'Hassan'],
  ['Hassan', 'Chikkamagaluru'],
  ['Chikkamagaluru', 'Shimoga'],
  ['Shimoga', 'Davanagere'],
  ['Davanagere', 'Hubballi'],
  ['Hubballi', 'Ballari'],
  ['Mangaluru', 'Udupi'],
  ['Udupi', 'Shimoga']
];
// Global variables
let scene, camera, renderer, controls;
let car, pathLine, pathNodes = [];
let obstacles = [], obstacleMeshes = [];
let obstacleMeshGroups = []; // maps obstacle index -> array of meshes belonging to that obstacle
let trafficSignals = [], trafficMeshes = [];
let currentPath = [], pathIndex = 0;
let isSimulating = false, isPaused = false;
let simulationSpeed = 2;
let cityMarkers = {};
let townMarkers = {};
let currentGoal = null;
let pathCurve = null;
// Global variable to store actual road segments for pathfinding
let actualRoadSegments = [];
// Dragging / raycast state
let raycaster = null;
let mouse = null;
let dragPlane = null;
let isDragging = false;
let selectedObsIndex = null;
let dragOffset = new THREE.Vector3();
// UI Elements (may be null if not in page)
const loadingOverlay = document.getElementById('loadingOverlay');
const distanceDisplay = document.querySelector('.distance-display');
const obstacleCountDisplay = document.querySelector('.obstacle-count');
const vehicleStatus = document.getElementById('vehicleStatus');
const obstacleStatus = document.getElementById('obstacleStatus');
const trafficStatus = document.getElementById('trafficStatus');
const pathStatus = document.getElementById('pathStatus');
// NPC vehicles
let npcVehicles = [];
let roadSegments = []; // Moved to global for NPC use
// Helper functions for intersection detection
function orientation(p, q, r) {
  let val = (q.y - p.y) * (r.x - q.x) - (q.x - p.x) * (r.y - q.y);
  if (val === 0) return 0;
  return (val > 0) ? 1 : 2;
}
function onSegment(p, q, r) {
  if (q.x <= Math.max(p.x, r.x) && q.x >= Math.min(p.x, r.x) &&
      q.y <= Math.max(p.y, r.y) && q.y >= Math.min(p.y, r.y)) return true;
  return false;
}
function doIntersect(p1, q1, p2, q2) {
  let o1 = orientation(p1, q1, p2);
  let o2 = orientation(p1, q1, q2);
  let o3 = orientation(p2, q2, p1);
  let o4 = orientation(p2, q2, q1);
  if (o1 !== o2 && o3 !== o4) return true;
  if (o1 === 0 && onSegment(p1, p2, q1)) return true;
  if (o2 === 0 && onSegment(p1, q2, q1)) return true;
  if (o3 === 0 && onSegment(p2, p1, q2)) return true;
  if (o4 === 0 && onSegment(p2, q1, q2)) return true;
  return false;
}
function getIntersectionPoint(p1, q1, p2, q2) {
  let dx1 = q1.x - p1.x;
  let dy1 = q1.y - p1.y;
  let dx2 = q2.x - p2.x;
  let dy2 = q2.y - p2.y;
  let den = dx1 * dy2 - dy1 * dx2;
  if (Math.abs(den) < 1e-6) return null;
  let t = ((p2.x - p1.x) * dy2 - (p2.y - p1.y) * dx2) / den;
  let s = ((p2.x - p1.x) * dy1 - (p2.y - p1.y) * dx1) / den;
  if (t >= 0 && t <= 1 && s >= 0 && s <= 1) {
    return {x: p1.x + t * dx1, y: p1.y + t * dy1};
  }
  return null;
}
function getLineCircleIntersections(p1, q1, center, radius) {
  const dx = q1.x - p1.x;
  const dy = q1.y - p1.y;
  const L = Math.hypot(dx, dy);
  if (L === 0) return [];
  const d = {x: dx / L, y: dy / L};
  const fx = p1.x - center.x;
  const fy = p1.y - center.y;
  const a = d.x * d.x + d.y * d.y;
  const b = 2 * (fx * d.x + fy * d.y);
  const c = fx * fx + fy * fy - radius * radius;
  const discriminant = b * b - 4 * a * c;
  if (discriminant < 0) return [];
  const sqrtDisc = Math.sqrt(discriminant);
  const t1 = (-b + sqrtDisc) / (2 * a);
  const t2 = (-b - sqrtDisc) / (2 * a);
  const points = [];
  if (t1 >= 0 && t1 <= L) {
    points.push({
      x: p1.x + t1 * d.x,
      y: p1.y + t1 * d.y
    });
  }
  if (t2 >= 0 && t2 <= L) {
    points.push({
      x: p1.x + t2 * d.x,
      y: p1.y + t2 * d.y
    });
  }
  return points;
}
// Initialize 3D Scene
function initScene() {
  console.log("🎯 Initializing 3D Scene...");
  const container = document.getElementById('scene-container');
  if (!container) throw new Error("Scene container #scene-container not found.");
  // Set container size if zero
  if (container.clientWidth === 0 || container.clientHeight === 0) {
    container.style.width = '100vw';
    container.style.height = '100vh';
  }
  // Scene setup
  scene = new THREE.Scene();
  scene.background = new THREE.Color(0x87ceeb); // Sky blue background
  // Camera setup
  camera = new THREE.PerspectiveCamera(60, container.clientWidth / container.clientHeight, 1, 2000);
  camera.position.set(mapWidth / 2, 500, mapHeight / 2 + 500);
  camera.lookAt(mapWidth / 2, 0, mapHeight / 2);
  // Renderer setup
  renderer = new THREE.WebGLRenderer({ antialias: true, alpha: false });
  renderer.setSize(container.clientWidth, container.clientHeight);
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  container.appendChild(renderer.domElement);
  // Raycaster & pointer helpers for dragging
  raycaster = new THREE.Raycaster();
  mouse = new THREE.Vector2();
  dragPlane = new THREE.Plane(new THREE.Vector3(0, 1, 0), 0); // y=0 plane (ground)
  // Controls (simple custom orbit/pan)
  addControls();
  // Lighting
  addLighting();
  // Map, cities, roads - PROPER ORDER IS CRITICAL
  createMap(); // Create map FIRST
  createCityMarkers(); // Then cities
  createTownMarkers(); // Then towns
  createRoads(); // Then roads
  createTreesAndAntennas();
  // Vehicle & particles
  createVehicle();
  createParticleSystem();
  // Move car to road entry point near Bengaluru
  const cityA = cities['Bengaluru'];
  const cityB = cities['Mysuru'];
  const startDir = { x: cityB.x - cityA.x, y: cityB.y - cityA.y };
  const startDist = Math.hypot(startDir.x, startDir.y);
  const startDirNorm = { x: startDir.x / startDist, y: startDir.y / startDist };
  const startPoint = {
    x: cityA.x + startDirNorm.x * 35,
    y: cityA.y + startDirNorm.y * 35
  };
  car.position.set(startPoint.x, 8, startPoint.y);
  // Create NPC vehicles
  createNPCVehicles(3);
  // Obstacle pointer events
  setupPointerDragEvents();
  // Start animation loop
  animate();
  console.log("✅ 3D Scene initialized successfully!");
}
// Add simple camera controls
function addControls() {
  let isCameraDragging = false;
  let previousMouse = { x: 0, y: 0 };
  let cameraDistance = 800;
  let rotationX = 0, rotationY = 0;
  renderer.domElement.addEventListener('mousedown', (e) => {
    // if dragging obstacle, don't rotate camera
    if (isDragging) return;
    isCameraDragging = true;
    previousMouse = { x: e.clientX, y: e.clientY };
  });
  renderer.domElement.addEventListener('mousemove', (e) => {
    if (!isCameraDragging) return;
    const deltaX = e.clientX - previousMouse.x;
    const deltaY = e.clientY - previousMouse.y;
    rotationY += deltaX * 0.01;
    rotationX += deltaY * 0.01;
    rotationX = Math.max(-Math.PI/2, Math.min(Math.PI/2, rotationX));
    updateCameraPosition();
    previousMouse = { x: e.clientX, y: e.clientY };
  });
  renderer.domElement.addEventListener('mouseup', () => { isCameraDragging = false; });
  renderer.domElement.addEventListener('mouseleave', () => { isCameraDragging = false; });
  renderer.domElement.addEventListener('wheel', (e) => {
    cameraDistance += e.deltaY * 2;
    cameraDistance = Math.max(200, Math.min(1800, cameraDistance));
    updateCameraPosition();
  });
  function updateCameraPosition() {
    const x = Math.cos(rotationY) * Math.cos(rotationX) * cameraDistance;
    const y = Math.sin(rotationX) * cameraDistance;
    const z = Math.sin(rotationY) * Math.cos(rotationX) * cameraDistance;
    camera.position.set(mapWidth / 2 + x, 200 + y, mapHeight / 2 + z);
    camera.lookAt(mapWidth / 2, 0, mapHeight / 2);
  }
}
// Lighting
function addLighting() {
  const ambient = new THREE.AmbientLight(0xffffff, 0.4);
  scene.add(ambient);
  const dir = new THREE.DirectionalLight(0xffffff, 0.8);
  dir.position.set(mapWidth / 2, 800, mapHeight / 2);
  dir.castShadow = true;
  dir.shadow.mapSize.width = 2048;
  dir.shadow.mapSize.height = 2048;
  scene.add(dir);
  const p1 = new THREE.PointLight(0x66d9ff, 0.4, 800);
  p1.position.set(mapWidth / 4, 200, mapHeight / 4);
  scene.add(p1);
  const p2 = new THREE.PointLight(0x66d9ff, 0.4, 800);
  p2.position.set(3 * mapWidth / 4, 200, 3 * mapHeight / 4);
  scene.add(p2);
}
// Map (ground) - FIXED TO ENSURE VISIBILITY
function createMap() {
  console.log("Creating map ground plane...");
  // Main map plane - ENSURE THIS IS VISIBLE
  const mapGeometry = new THREE.PlaneGeometry(mapWidth, mapHeight);
  const mapMaterial = new THREE.MeshLambertMaterial({
    color: 0x228b22, // Darker green for better visibility
    transparent: false, // Make it solid, not transparent
    side: THREE.DoubleSide // Ensure it's visible from both sides
  });
  const mapPlane = new THREE.Mesh(mapGeometry, mapMaterial);
  mapPlane.rotation.x = -Math.PI/2; // Rotate to be horizontal
  mapPlane.position.set(mapWidth / 2, 0, mapHeight / 2); // Set to y=0
  mapPlane.receiveShadow = true;
  scene.add(mapPlane);
  // Subtle grid for orientation
  const grid = new THREE.GridHelper(mapWidth, Math.floor(mapWidth / 20), 0x006400, 0x228b22);
  grid.position.set(mapWidth / 2, 0.01, mapHeight / 2); // Slightly above the plane
  scene.add(grid);
  console.log("Map created successfully");
}
// Create city markers: disk base + cluster of simple buildings + label
function createCityMarkers() {
  Object.keys(cities).forEach(cityName => {
    const c = cities[cityName];
    // base disk
    const baseGeom = new THREE.CylinderGeometry(30, 30, 2, 32);
    const baseMat = new THREE.MeshStandardMaterial({ color: 0x2a6f88, roughness: 0.9 });
    const base = new THREE.Mesh(baseGeom, baseMat);
    base.position.set(c.x, 1, c.y);
    base.receiveShadow = true;
    scene.add(base);
    // cluster of 'buildings' - random boxes
    const buildings = [];
    const buildingCount = 10;
    for (let i = 0; i < buildingCount; i++) {
      const bx = c.x + (Math.random() - 0.5) * 40;
      const bz = c.y + (Math.random() - 0.5) * 40;
      const h = Math.random() * 60 + 10;
      const bMat = new THREE.MeshStandardMaterial({ color: 0xffffff * Math.random(), roughness: 0.8 });
      const b = new THREE.Mesh(new THREE.BoxGeometry(8, h, 8), bMat);
      b.position.set(bx, h/2 + 1, bz);
      b.castShadow = true;
      scene.add(b);
      buildings.push(b);
    }
    // city glow marker (a faint sphere)
    const glowGeom = new THREE.SphereGeometry(22, 12, 8);
    const glowMat = new THREE.MeshBasicMaterial({ color: 0xffff66, transparent: true, opacity: 0.12 });
    const glow = new THREE.Mesh(glowGeom, glowMat);
    glow.position.set(c.x, 12, c.y);
    scene.add(glow);
    // city light
    const cityLight = new THREE.PointLight(0xffff66, 0.6, 120);
    cityLight.position.set(c.x, 30, c.y);
    scene.add(cityLight);
    // city label using canvas texture
    const canvas = document.createElement('canvas');
    canvas.width = 256;
    canvas.height = 64;
    const ctx = canvas.getContext('2d');
    ctx.fillStyle = 'rgba(0,0,0,0.6)';
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.fillStyle = '#ffffff';
    ctx.font = '28px sans-serif';
    ctx.fillText(cityName, 12, 40);
    const tex = new THREE.CanvasTexture(canvas);
    const labelMat = new THREE.MeshBasicMaterial({ map: tex, transparent: true });
    const label = new THREE.Mesh(new THREE.PlaneGeometry(60, 15), labelMat);
    label.position.set(c.x, 70, c.y);
    label.userData.cityLabel = true;
    scene.add(label);
    cityMarkers[cityName] = { base, buildings, glow, light: cityLight, label };
  });
}
// Create town markers: smaller versions for towns and villages
function createTownMarkers() {
  Object.keys(towns).forEach(townName => {
    const t = towns[townName];
    // base disk - smaller
    const baseGeom = new THREE.CylinderGeometry(15, 15, 1, 32);
    const baseMat = new THREE.MeshStandardMaterial({ color: 0x2a6f88, roughness: 0.9 });
    const base = new THREE.Mesh(baseGeom, baseMat);
    base.position.set(t.x, 1, t.y);
    base.receiveShadow = true;
    scene.add(base);
    // cluster of 'buildings' - fewer and smaller
    const buildings = [];
    const buildingCount = 5;
    for (let i = 0; i < buildingCount; i++) {
      const bx = t.x + (Math.random() - 0.5) * 20;
      const bz = t.y + (Math.random() - 0.5) * 20;
      const h = Math.random() * 30 + 5;
      const bMat = new THREE.MeshStandardMaterial({ color: 0xffffff * Math.random(), roughness: 0.8 });
      const b = new THREE.Mesh(new THREE.BoxGeometry(5, h, 5), bMat);
      b.position.set(bx, h/2 + 1, bz);
      b.castShadow = true;
      scene.add(b);
      buildings.push(b);
    }
    // town glow marker (smaller faint sphere)
    const glowGeom = new THREE.SphereGeometry(12, 12, 8);
    const glowMat = new THREE.MeshBasicMaterial({ color: 0xffff66, transparent: true, opacity: 0.12 });
    const glow = new THREE.Mesh(glowGeom, glowMat);
    glow.position.set(t.x, 6, t.y);
    scene.add(glow);
    // town light - dimmer
    const townLight = new THREE.PointLight(0xffff66, 0.3, 60);
    townLight.position.set(t.x, 15, t.y);
    scene.add(townLight);
    // town label using canvas texture - smaller
    const canvas = document.createElement('canvas');
    canvas.width = 128;
    canvas.height = 32;
    const ctx = canvas.getContext('2d');
    ctx.fillStyle = 'rgba(0,0,0,0.6)';
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.fillStyle = '#ffffff';
    ctx.font = '14px sans-serif';
    ctx.fillText(townName, 6, 20);
    const tex = new THREE.CanvasTexture(canvas);
    const labelMat = new THREE.MeshBasicMaterial({ map: tex, transparent: true });
    const label = new THREE.Mesh(new THREE.PlaneGeometry(30, 7.5), labelMat);
    label.position.set(t.x, 35, t.y);
    label.userData.cityLabel = true;
    scene.add(label);
    townMarkers[townName] = { base, buildings, glow, light: townLight, label };
  });
}
// Create trees and antennas
function createTreesAndAntennas() {
  // Trees
  createTree({x: 150, y: 100});
  createTree({x: 850, y: 100});
  createTree({x: 150, y: 650});
}
function createTree(pos) {
  const trunkGeom = new THREE.BoxGeometry(10, 40, 10);
  const trunkMat = new THREE.MeshStandardMaterial({ color: 0x8b4513 });
  const trunk = new THREE.Mesh(trunkGeom, trunkMat);
  trunk.position.set(pos.x, 20, pos.y);
  trunk.castShadow = true;
  scene.add(trunk);
  const foliageGeom = new THREE.ConeGeometry(20, 40, 8);
  const foliageMat = new THREE.MeshStandardMaterial({ color: 0x228b22 });
  const foliage = new THREE.Mesh(foliageGeom, foliageMat);
  foliage.position.set(pos.x, 50, pos.y);
  foliage.castShadow = true;
  scene.add(foliage);
}
// Create roads between cities with curved paths around city boundaries
function createRoads() {
  console.log("Creating curved roads...");
  const roadWidth = 28;
  const roadHeight = 0.2;
  const roadMat = new THREE.MeshStandardMaterial({ color: 0x222222, roughness: 0.95, metalness: 0.05 });
  const borderMat = new THREE.MeshStandardMaterial({ color: 0xffff00, emissive: 0xffff00, emissiveIntensity: 0.9 });
  const dashMat = new THREE.MeshStandardMaterial({ color: 0xffffff, emissive: 0xffffff, emissiveIntensity: 0.7 });
  const intersectionRadius = 25;
  const cityAvoidanceRadius = 40;
  const curveRadius = 50;
  const numSegments = 30;
  // Roundabout configuration
  const roundaboutCenter = {x: 635, y: 185};
  const roundaboutRadius = 30;
  // Clear previous road segments
  actualRoadSegments = [];
  // Helper function to generate curved path around a city
  function generateCurvedPath(startPoint, endPoint, avoidCity, numSegments) {
    const cityPos = avoidCity;
    const cityRadius = cityAvoidanceRadius;
    const lineStart = startPoint;
    const lineEnd = endPoint;
    const lineDir = { x: lineEnd.x - lineStart.x, y: lineEnd.y - lineStart.y };
    const lineLength = Math.hypot(lineDir.x, lineDir.y);
    if (lineLength < 1) return [{x: startPoint.x, y: startPoint.y}];
    const lineDirNorm = { x: lineDir.x / lineLength, y: lineDir.y / lineLength };
    const cityToStart = { x: lineStart.x - cityPos.x, y: lineStart.y - cityPos.y };
    const projectionLength = cityToStart.x * lineDirNorm.x + cityToStart.y * lineDirNorm.y;
    const projectionPoint = {
      x: lineStart.x + projectionLength * lineDirNorm.x,
      y: lineStart.y + projectionLength * lineDirNorm.y
    };
    const distToCity = Math.hypot(projectionPoint.x - cityPos.x, projectionPoint.y - cityPos.y);
    if (distToCity > cityRadius) {
      return [{x: startPoint.x, y: startPoint.y}, {x: endPoint.x, y: endPoint.y}];
    }
    const pathPoints = [];
    pathPoints.push({x: startPoint.x, y: startPoint.y});
    const midPoint = { x: (startPoint.x + endPoint.x) / 2, y: (startPoint.y + endPoint.y) / 2 };
    const cityToMid = { x: midPoint.x - cityPos.x, y: midPoint.y - cityPos.y };
    const cityToMidDist = Math.hypot(cityToMid.x, cityToMid.y);
    if (cityToMidDist > 1) {
      const cityToMidNorm = { x: cityToMid.x / cityToMidDist, y: cityToMid.y / cityToMidDist };
      const controlPoint = {
        x: cityPos.x + cityToMidNorm.x * curveRadius,
        y: cityPos.y + cityToMidNorm.y * curveRadius
      };
      for (let i = 1; i < numSegments; i++) {
        const t = i / numSegments;
        const invT = 1 - t;
        const bezierPoint = {
          x: invT * invT * startPoint.x + 2 * invT * t * controlPoint.x + t * t * endPoint.x,
          y: invT * invT * startPoint.y + 2 * invT * t * controlPoint.y + t * t * endPoint.y
        };
        pathPoints.push(bezierPoint);
      }
    }
    pathPoints.push({x: endPoint.x, y: endPoint.y});
    return pathPoints;
  }
  // Generate curved road segments
  roadSegments = [];
  const seen = new Set();
  connections.forEach(pair => {
    const key = [pair[0], pair[1]].sort().join('--');
    if (seen.has(key)) return;
    seen.add(key);
    const cityA = allPlaces[pair[0]];
    const cityB = allPlaces[pair[1]];
    if (!cityA || !cityB) return;
    const intermediateCities = [];
    Object.entries(allPlaces).forEach(([name, pos]) => {
      if (name !== pair[0] && name !== pair[1]) {
        const distAtoCity = Math.hypot(pos.x - cityA.x, pos.y - cityA.y);
        const distCitytoB = Math.hypot(cityB.x - pos.x, cityB.y - pos.y);
        const distAtoB = Math.hypot(cityB.x - cityA.x, cityB.y - cityA.y);
        if (distAtoCity + distCitytoB < distAtoB + 50) {
          intermediateCities.push({ name, pos });
        }
      }
    });
    const startDir = { x: cityB.x - cityA.x, y: cityB.y - cityA.y };
    const startDist = Math.hypot(startDir.x, startDir.y);
    const startDirNorm = { x: startDir.x / startDist, y: startDir.y / startDist };
    const startPoint = {
      x: cityA.x + startDirNorm.x * 35,
      y: cityA.y + startDirNorm.y * 35
    };
    const endDir = { x: cityA.x - cityB.x, y: cityA.y - cityB.y };
    const endDist = Math.hypot(endDir.x, endDir.y);
    const endDirNorm = { x: endDir.x / endDist, y: endDir.y / endDist };
    const endPoint = {
      x: cityB.x + endDirNorm.x * 35,
      y: cityB.y + endDirNorm.y * 35
    };
    let pathPoints = [{x: startPoint.x, y: startPoint.y}];
    let currentStart = startPoint;
    for (let intermediate of intermediateCities) {
      const curvedSegment = generateCurvedPath(currentStart, endPoint, intermediate.pos, numSegments);
      if (curvedSegment.length > 2) {
        pathPoints = pathPoints.concat(curvedSegment.slice(1, -1));
        currentStart = curvedSegment[curvedSegment.length - 2];
      }
    }
    if (pathPoints.length === 1) {
      // Add random curve for straight roads
      const mid = { x: (startPoint.x + endPoint.x)/2, y: (startPoint.y + endPoint.y)/2 };
      const dir = { x: endPoint.x - startPoint.x, y: endPoint.y - startPoint.y };
      const len = Math.hypot(dir.x, dir.y);
      const norm = { x: dir.x / len, y: dir.y / len };
      const perp = { x: -norm.y, y: norm.x };
      const side = Math.random() > 0.5 ? 1 : -1;
      const offset = curveRadius * (Math.random() * 0.5 + 0.3);
      const control = { x: mid.x + perp.x * offset * side, y: mid.y + perp.y * offset * side };
      for (let i = 1; i < numSegments; i++) {
        const t = i / numSegments;
        const invT = 1 - t;
        const bezierPoint = {
          x: invT * invT * startPoint.x + 2 * invT * t * control.x + t * t * endPoint.x,
          y: invT * invT * startPoint.y + 2 * invT * t * control.y + t * t * endPoint.y
        };
        pathPoints.push(bezierPoint);
      }
    }
    pathPoints.push({x: endPoint.x, y: endPoint.y});
    // Calculate param (normalized arclength approximation)
    let cum = 0;
    pathPoints[0].param = 0;
    for (let i = 1; i < pathPoints.length; i++) {
      const dx = pathPoints[i].x - pathPoints[i-1].x;
      const dy = pathPoints[i].y - pathPoints[i-1].y;
      cum += Math.hypot(dx, dy);
      pathPoints[i].param = cum;
    }
    if (cum > 0) {
      pathPoints.forEach(p => p.param /= cum);
    }
    roadSegments.push({
      pathPoints: pathPoints,
      cities: [pair[0], pair[1]],
      inters: [],
      originalCities: { a: cityA, b: cityB }
    });
  });
  // Find and add intersection points
  const allLineSegs = [];
  roadSegments.forEach((seg, roadIdx) => {
    const points = seg.pathPoints;
    for (let j = 0; j < points.length - 1; j++) {
      allLineSegs.push({roadIdx, segIdx: j, start: points[j], end: points[j + 1]});
    }
  });
  const newPoints = Array(roadSegments.length).fill().map(() => []);
  allLineSegs.forEach((seg1, k) => {
    for (let m = k + 1; m < allLineSegs.length; m++) {
      const seg2 = allLineSegs[m];
      if (seg1.roadIdx === seg2.roadIdx) continue;
      const p1 = seg1.start;
      const q1 = seg1.end;
      const p2 = seg2.start;
      const q2 = seg2.end;
      if (doIntersect(p1, q1, p2, q2)) {
        const inter = getIntersectionPoint(p1, q1, p2, q2);
        if (inter) {
          // For seg1
          const len1 = Math.hypot(q1.x - p1.x, q1.y - p1.y);
          const dist1 = Math.hypot(inter.x - p1.x, inter.y - p1.y);
          const t_seg1 = dist1 / len1;
          const param1 = p1.param + t_seg1 * (q1.param - p1.param);
          newPoints[seg1.roadIdx].push({x: inter.x, y: inter.y, param: param1});
          // For seg2
          const len2 = Math.hypot(q2.x - p2.x, q2.y - p2.y);
          const dist2 = Math.hypot(inter.x - p2.x, inter.y - p2.y);
          const t_seg2 = dist2 / len2;
          const param2 = p2.param + t_seg2 * (q2.param - p2.param);
          newPoints[seg2.roadIdx].push({x: inter.x, y: inter.y, param: param2});
        }
      }
    }
  });
  // Add new points to pathPoints and sort
  roadSegments.forEach((seg, r) => {
    const added = newPoints[r];
    added.forEach(np => {
      let exists = false;
      for (let pp of seg.pathPoints) {
        if (Math.hypot(np.x - pp.x, np.y - pp.y) < 0.1) {
          exists = true;
          break;
        }
      }
      if (!exists) {
        seg.pathPoints.push(np);
      }
    });
    seg.pathPoints.sort((a, b) => a.param - b.param);
  });
  // Create road meshes from curved paths and store actual segments for pathfinding
  function createRoadSegment(segStart, segEnd, roadMat, borderMat, dashMat, roadWidth, roadHeight) {
    const segStart3 = new THREE.Vector3(segStart.x, 0, segStart.y);
    const segEnd3 = new THREE.Vector3(segEnd.x, 0, segEnd.y);
    const segDir = new THREE.Vector3().subVectors(segEnd3, segStart3);
    const segLength = segDir.length();
    if (segLength < 1) return;
    const segDirNorm = segDir.clone().normalize();
    const segMid = new THREE.Vector3().addVectors(segStart3, segEnd3).multiplyScalar(0.5);
    const quat = new THREE.Quaternion().setFromUnitVectors(new THREE.Vector3(1, 0, 0), segDirNorm);
    // Road base
    const roadGeom = new THREE.BoxGeometry(segLength, roadHeight, roadWidth);
    const road = new THREE.Mesh(roadGeom, roadMat);
    road.position.copy(segMid);
    road.position.y = roadHeight / 2;
    road.quaternion.copy(quat);
    road.receiveShadow = true;
    scene.add(road);
    // Road borders
    const borderGeom = new THREE.BoxGeometry(segLength, 0.35, 0.6);
    const perp = new THREE.Vector3(-segDirNorm.z, 0, segDirNorm.x).normalize();
    const leftPos = segMid.clone().add(perp.clone().multiplyScalar(roadWidth / 2 - 0.35));
    leftPos.y = 0.4;
    const left = new THREE.Mesh(borderGeom, borderMat);
    left.position.copy(leftPos);
    left.quaternion.copy(quat);
    scene.add(left);
    const rightPos = segMid.clone().add(perp.clone().multiplyScalar(-(roadWidth / 2 - 0.35)));
    rightPos.y = 0.4;
    const right = new THREE.Mesh(borderGeom, borderMat);
    right.position.copy(rightPos);
    right.quaternion.copy(quat);
    scene.add(right);
    // Dashed center lines
    const dashLen = 12, gap = 10;
    const dashGeom = new THREE.BoxGeometry(dashLen, 0.12, 1.0);
    let traveled = 0;
    while (traveled < segLength) {
      const t = (traveled + dashLen / 2) / segLength;
      if (t > 1) break;
      const pos = new THREE.Vector3().lerpVectors(segStart3, segEnd3, t);
      const dash = new THREE.Mesh(dashGeom, dashMat);
      dash.position.copy(pos);
      dash.position.y = 0.16;
      dash.quaternion.copy(quat);
      scene.add(dash);
      traveled += dashLen + gap;
    }
  }
  roadSegments.forEach(seg => {
    const pathPoints = seg.pathPoints;
    if (pathPoints.length < 2) return;
    for (let i = 0; i < pathPoints.length - 1; i++) {
      const segStart = pathPoints[i];
      const segEnd = pathPoints[i + 1];
      let segmentsToCreate = [{start: segStart, end: segEnd}];
      const interPoints = getLineCircleIntersections(segStart, segEnd, roundaboutCenter, roundaboutRadius);
      if (interPoints.length === 2) {
        const dist1 = Math.hypot(interPoints[0].x - segStart.x, interPoints[0].y - segStart.y);
        const dist2 = Math.hypot(interPoints[1].x - segStart.x, interPoints[1].y - segStart.y);
        const entry = dist1 < dist2 ? interPoints[0] : interPoints[1];
        const exit = dist1 < dist2 ? interPoints[1] : interPoints[0];
        segmentsToCreate = [
          {start: segStart, end: entry},
          {start: exit, end: segEnd}
        ];
      }
      segmentsToCreate.forEach(subseg => {
        // Store this segment for pathfinding
        actualRoadSegments.push({
          start: subseg.start,
          end: subseg.end,
          width: roadWidth * 1.2,
          cities: seg.cities
        });
        createRoadSegment(subseg.start, subseg.end, roadMat, borderMat, dashMat, roadWidth, roadHeight);
      });
    }
  });
  // Add roundabout meshes
  const ringGeom = new THREE.RingGeometry(roundaboutRadius - roadWidth / 2, roundaboutRadius + roadWidth / 2, 64);
  const ringMesh = new THREE.Mesh(ringGeom, roadMat);
  ringMesh.rotation.x = -Math.PI / 2;
  ringMesh.position.set(roundaboutCenter.x, 0.1, roundaboutCenter.y);
  ringMesh.receiveShadow = true;
  scene.add(ringMesh);
  const innerTorusGeom = new THREE.TorusGeometry(roundaboutRadius - roadWidth / 2, 0.6, 8, 64);
  const innerBorder = new THREE.Mesh(innerTorusGeom, borderMat);
  innerBorder.rotation.x = -Math.PI / 2;
  innerBorder.position.set(roundaboutCenter.x, 0.4, roundaboutCenter.y);
  scene.add(innerBorder);
  const outerTorusGeom = new THREE.TorusGeometry(roundaboutRadius + roadWidth / 2, 0.6, 8, 64);
  const outerBorder = new THREE.Mesh(outerTorusGeom, borderMat);
  outerBorder.rotation.x = -Math.PI / 2;
  outerBorder.position.set(roundaboutCenter.x, 0.4, roundaboutCenter.y);
  scene.add(outerBorder);
  // Add center grass
  const centerGeom = new THREE.CircleGeometry(roundaboutRadius - roadWidth / 2 + 2, 32);
  const centerMat = new THREE.MeshLambertMaterial({ color: 0x228b22 });
  const centerMesh = new THREE.Mesh(centerGeom, centerMat);
  centerMesh.rotation.x = -Math.PI / 2;
  centerMesh.position.set(roundaboutCenter.x, 0.2, roundaboutCenter.y);
  centerMesh.receiveShadow = true;
  scene.add(centerMesh);
  // Add roundabout segments for pathfinding
  const numCircleSegs = 64; // Increased for finer sampling
  for (let i = 0; i < numCircleSegs; i++) {
    const theta1 = (i / numCircleSegs) * Math.PI * 2;
    const theta2 = ((i + 1) % numCircleSegs) / numCircleSegs * Math.PI * 2;
    const start = {
      x: roundaboutCenter.x + roundaboutRadius * Math.cos(theta1),
      y: roundaboutCenter.y + roundaboutRadius * Math.sin(theta1)
    };
    const end = {
      x: roundaboutCenter.x + roundaboutRadius * Math.cos(theta2),
      y: roundaboutCenter.y + roundaboutRadius * Math.sin(theta2)
    };
    actualRoadSegments.push({
      start, end, width: roadWidth * 1.2, cities: ['intersection']
    });
  }
  // Add center obstacle to prevent crossing
  obstacles.push({ x: roundaboutCenter.x - 25, y: roundaboutCenter.y - 25, width: 50, height: 50, type: 'roundabout_center' });
  // Add ring roads around each place
  Object.entries(allPlaces).forEach(([name, pos]) => {
    const isCity = cities.hasOwnProperty(name);
    const placeRadius = isCity ? 40 : 20;
    const ringGeom = new THREE.RingGeometry(placeRadius - roadWidth / 2, placeRadius + roadWidth / 2, 64);
    const ringMesh = new THREE.Mesh(ringGeom, roadMat);
    ringMesh.rotation.x = -Math.PI / 2;
    ringMesh.position.set(pos.x, 0.1, pos.y);
    ringMesh.receiveShadow = true;
    scene.add(ringMesh);
    const innerTorusGeom = new THREE.TorusGeometry(placeRadius - roadWidth / 2, 0.6, 8, 64);
    const innerBorder = new THREE.Mesh(innerTorusGeom, borderMat);
    innerBorder.rotation.x = -Math.PI / 2;
    innerBorder.position.set(pos.x, 0.4, pos.y);
    scene.add(innerBorder);
    const outerTorusGeom = new THREE.TorusGeometry(placeRadius + roadWidth / 2, 0.6, 8, 64);
    const outerBorder = new THREE.Mesh(outerTorusGeom, borderMat);
    outerBorder.rotation.x = -Math.PI / 2;
    outerBorder.position.set(pos.x, 0.4, pos.y);
    scene.add(outerBorder);
    // Add center obstacle to prevent crossing the place
    obstacles.push({ x: pos.x - placeRadius / 2, y: pos.y - placeRadius / 2, width: placeRadius, height: placeRadius, type: 'place_center' });
    // Add ring segments for pathfinding
    const numCircleSegs = 64;
    for (let i = 0; i < numCircleSegs; i++) {
      const theta1 = (i / numCircleSegs) * Math.PI * 2;
      const theta2 = ((i + 1) / numCircleSegs) / numCircleSegs * Math.PI * 2;
      const start = {
        x: pos.x + placeRadius * Math.cos(theta1),
        y: pos.y + placeRadius * Math.sin(theta1)
      };
      const end = {
        x: pos.x + placeRadius * Math.cos(theta2),
        y: pos.y + placeRadius * Math.sin(theta2)
      };
      actualRoadSegments.push({
        start, end, width: roadWidth * 1.2, cities: ['place_ring']
      });
    }
  });
  // Create city connection indicators
  Object.entries(cities).forEach(([cityName, cityPos]) => {
    const connectionGeom = new THREE.RingGeometry(33, 37, 32);
    const connectionMat = new THREE.MeshBasicMaterial({
      color: 0x666666,
      transparent: true,
      opacity: 0.4,
      side: THREE.DoubleSide
    });
    const connectionRing = new THREE.Mesh(connectionGeom, connectionMat);
    connectionRing.rotation.x = -Math.PI / 2;
    connectionRing.position.set(cityPos.x, 0.1, cityPos.y);
    scene.add(connectionRing);
  });
  // Add decorative curved road markers
  roadSegments.forEach(seg => {
    if (seg.pathPoints.length > 3) {
      for (let i = 1; i < seg.pathPoints.length - 1; i += 3) {
        const point = seg.pathPoints[i];
        const marker = new THREE.Mesh(
          new THREE.CylinderGeometry(2, 2, 1, 8),
          new THREE.MeshBasicMaterial({ color: 0x888888, transparent: true, opacity: 0.6 })
        );
        marker.position.set(point.x, 0.5, point.y);
        scene.add(marker);
      }
    }
  });
  console.log(`Created ${actualRoadSegments.length} road segments for pathfinding`);
}
// Create vehicle
function createVehicle() {
  car = new THREE.Group();
  const bodyGeometry = new THREE.BoxGeometry(25, 8, 12);
  const bodyMaterial = new THREE.MeshStandardMaterial({ color: 0x0066ff, metalness: 0.8, roughness: 0.2, emissive: 0x000011 });
  const body = new THREE.Mesh(bodyGeometry, bodyMaterial);
  body.position.y = 6;
  body.castShadow = true;
  car.add(body);
  const roofGeometry = new THREE.BoxGeometry(18, 6, 10);
  const roofMaterial = new THREE.MeshStandardMaterial({ color: 0x1111aa, metalness: 0.9, roughness: 0.1 });
  const roof = new THREE.Mesh(roofGeometry, roofMaterial);
  roof.position.set(0, 12, 0);
  roof.castShadow = true;
  car.add(roof);
  // Wheels
  const wheelGeometry = new THREE.CylinderGeometry(4, 4, 3);
  const wheelMaterial = new THREE.MeshStandardMaterial({ color: 0x222222, metalness: 0.8, roughness: 0.6 });
  const wheelPositions = [{x:10,y:2,z:7},{x:10,y:2,z:-7},{x:-10,y:2,z:7},{x:-10,y:2,z:-7}];
  car.wheels = [];
  wheelPositions.forEach(pos => {
    const wheel = new THREE.Mesh(wheelGeometry, wheelMaterial);
    wheel.position.set(pos.x, pos.y, pos.z);
    wheel.rotation.z = Math.PI/2;
    wheel.castShadow = true;
    car.add(wheel);
    car.wheels.push(wheel);
  });
  // headlights & spotlights
  const lightGeometry = new THREE.SphereGeometry(2.5);
  const lightMaterial = new THREE.MeshBasicMaterial({ color: 0xffffff, emissive: 0xffffff, emissiveIntensity: 0.8 });
  [-5,5].forEach(z => {
    const headlight = new THREE.Mesh(lightGeometry, lightMaterial);
    headlight.position.set(13,6,z);
    car.add(headlight);
    const spotlight = new THREE.SpotLight(0xffffff, 0.8, 120, Math.PI/6);
    spotlight.position.set(15,6,z);
    spotlight.target.position.set(70, 0, z);
    spotlight.castShadow = true;
    car.add(spotlight);
    car.add(spotlight.target);
  });
  car.position.set(cities['Bengaluru'].x, 8, cities['Bengaluru'].y);
  scene.add(car);
}
// Create NPC vehicle
function createNPCVehicle() {
  const npcColors = [0xff0000, 0x00ff00, 0xffff00, 0xff00ff, 0x00ffff];
  const color = npcColors[Math.floor(Math.random() * npcColors.length)];
  const npc = new THREE.Group();
  const bodyGeometry = new THREE.BoxGeometry(20, 7, 10);
  const bodyMaterial = new THREE.MeshStandardMaterial({ color: color, metalness: 0.6, roughness: 0.3 });
  const body = new THREE.Mesh(bodyGeometry, bodyMaterial);
  body.position.y = 5;
  body.castShadow = true;
  npc.add(body);
  const roofGeometry = new THREE.BoxGeometry(15, 5, 8);
  const roofMaterial = new THREE.MeshStandardMaterial({ color: 0x333333, metalness: 0.7, roughness: 0.2 });
  const roof = new THREE.Mesh(roofGeometry, roofMaterial);
  roof.position.set(0, 10, 0);
  roof.castShadow = true;
  npc.add(roof);
  // Wheels
  const wheelGeometry = new THREE.CylinderGeometry(3, 3, 2);
  const wheelMaterial = new THREE.MeshStandardMaterial({ color: 0x111111, metalness: 0.8, roughness: 0.6 });
  const wheelPositions = [{x:8,y:2,z:5},{x:8,y:2,z:-5},{x:-8,y:2,z:5},{x:-8,y:2,z:-5}];
  npc.wheels = [];
  wheelPositions.forEach(pos => {
    const wheel = new THREE.Mesh(wheelGeometry, wheelMaterial);
    wheel.position.set(pos.x, pos.y, pos.z);
    wheel.rotation.z = Math.PI/2;
    wheel.castShadow = true;
    npc.add(wheel);
    npc.wheels.push(wheel);
  });
  return npc;
}
// Create NPC vehicles
function createNPCVehicles(num = 3) {
  for (let i = 0; i < num; i++) {
    const npc = createNPCVehicle();
    const segIndex = Math.floor(Math.random() * roadSegments.length);
    const seg = roadSegments[segIndex];
    if (seg.pathPoints.length < 2) continue;
    npc.pathPoints = seg.pathPoints.map(p => ({...p})); // deep copy
    npc.curve = new THREE.CatmullRomCurve3(npc.pathPoints.map(p => new THREE.Vector3(p.x, 8, p.y)));
    npc.t = Math.random();
    npc.speed = 1 + Math.random() * 2;
    const pos = npc.curve.getPointAt(npc.t);
    npc.position.set(pos.x, 8, pos.y);
    scene.add(npc);
    // Add as obstacle
    const obsWidth = 20;
    const obsHeight = 12;
    const obs = { x: pos.x - obsWidth / 2, y: pos.z - obsHeight / 2, width: obsWidth, height: obsHeight, type: 'npc_car' };
    const idx = obstacles.length;
    obstacles.push(obs);
    npc.obsIndex = idx;
    npcVehicles.push(npc);
  }
}
// Particle system
function createParticleSystem() {
  const particleCount = 100;
  const particles = new THREE.BufferGeometry();
  const positions = new Float32Array(particleCount * 3);
  const velocities = new Float32Array(particleCount * 3);
  const life = new Float32Array(particleCount);
  for (let i = 0; i < particleCount; i++) {
    const i3 = i * 3;
    positions[i3] = 0; positions[i3+1]=0; positions[i3+2]=0;
    velocities[i3] = (Math.random()-0.5)*0.5;
    velocities[i3+1] = Math.random()*0.3+0.1;
    velocities[i3+2] = (Math.random()-0.5)*0.5;
    life[i] = Math.random();
  }
  particles.setAttribute('position', new THREE.BufferAttribute(positions, 3));
  particles.setAttribute('velocity', new THREE.BufferAttribute(velocities, 3));
  particles.setAttribute('life', new THREE.BufferAttribute(life, 1));
  const particleMaterial = new THREE.PointsMaterial({ color: 0x666666, size: 3, transparent: true, opacity: 0.6, blending: THREE.AdditiveBlending });
  car.particles = new THREE.Points(particles, particleMaterial);
  scene.add(car.particles);
}
// Utility functions
function showLoading() {
  if (loadingOverlay) loadingOverlay.classList.add('active');
}
function hideLoading() {
  if (loadingOverlay) loadingOverlay.classList.remove('active');
}
function updateStatus(element, text, color) {
  if (element) {
    element.textContent = text;
    if (color) element.style.color = color;
  }
}
function updateObstacleCount() {
  if (obstacleCountDisplay) obstacleCountDisplay.textContent = `Obstacles: ${obstacles.length}`;
}
function calculateDistance(path) {
  if (path.length < 2) return 0;
  let total=0;
  for (let i=0;i<path.length-1;i++) {
    total += Math.hypot(path[i+1].x - path[i].x, path[i+1].y - path[i].y);
  }
  return total;
}
// Updated pathfinding functions that use the actual road segments
function isPointOnRoad(point) {
  for (let [placeName, placePos] of Object.entries(allPlaces)) {
    const dist = Math.hypot(point.x - placePos.x, point.y - placePos.y);
    if (dist <= 40) return true;
  }
  for (let roadSeg of actualRoadSegments) {
    const roadStart = roadSeg.start;
    const roadEnd = roadSeg.end;
    const roadWidth = roadSeg.width || 35;
    const roadDir = { x: roadEnd.x - roadStart.x, y: roadEnd.y - roadStart.y };
    const roadLength = Math.hypot(roadDir.x, roadDir.y);
    if (roadLength < 1) continue;
    const roadDirNorm = { x: roadDir.x / roadLength, y: roadDir.y / roadLength };
    const pointToRoadStart = { x: point.x - roadStart.x, y: point.y - roadStart.y };
    const projection = pointToRoadStart.x * roadDirNorm.x + pointToRoadStart.y * roadDirNorm.y;
    if (projection >= -10 && projection <= roadLength + 10) {
      const perpDist = Math.abs(pointToRoadStart.x * (-roadDirNorm.y) + pointToRoadStart.y * roadDirNorm.x);
      if (perpDist <= roadWidth / 2) {
        return true;
      }
    }
  }
  return false;
}
function isSegmentOnRoad(node1, node2) {
  const dist = Math.hypot(node1.x - node2.x, node1.y - node2.y);
  const numSamples = Math.max(2, Math.floor(dist / 10));
  for (let k = 0; k <= numSamples; k++) {
    let t = k / numSamples;
    let p = {x: node1.x * (1 - t) + node2.x * t, y: node1.y * (1 - t) + node2.y * t};
    if (!isPointOnRoad(p)) return false;
  }
  return true;
}
// Enhanced RRT for curved roads with better sampling
function rrt(start, goal, obstacles, stepSize=5, maxIterations=100000) {
  const tree = [start];
  const biasProb = 0.98; // High bias for road following
  for (let iter = 0; iter < maxIterations; iter++) {
    let sample;
    if (Math.random() < biasProb && actualRoadSegments.length > 0) {
      // Sample along actual road segments
      const roadSeg = actualRoadSegments[Math.floor(Math.random() * actualRoadSegments.length)];
      const t = Math.random();
      // Small random offset for exploration
      const offset = (Math.random() - 0.5) * 2;
      const roadDir = { x: roadSeg.end.x - roadSeg.start.x, y: roadSeg.end.y - roadSeg.start.y };
      const roadLength = Math.hypot(roadDir.x, roadDir.y);
      if (roadLength > 0) {
        const roadDirNorm = { x: roadDir.x / roadLength, y: roadDir.y / roadLength };
        const perpDir = { x: -roadDirNorm.y, y: roadDirNorm.x };
        sample = {
          x: roadSeg.start.x + t * roadDir.x + perpDir.x * offset,
          y: roadSeg.start.y + t * roadDir.y + perpDir.y * offset
        };
      } else {
        sample = { x: roadSeg.start.x, y: roadSeg.start.y };
      }
    } else {
      // Goal-biased sampling or random sampling
      if (Math.random() < 0.4) {
        // Sample towards goal
        const dirToGoal = { x: goal.x - start.x, y: goal.y - start.y };
        const t = Math.random();
        sample = {
          x: start.x + t * dirToGoal.x,
          y: start.y + t * dirToGoal.y
        };
      } else {
        // Random sampling
        sample = { x: Math.random() * mapWidth, y: Math.random() * mapHeight };
      }
    }
    // Find nearest node
    let nearest = tree[0];
    let minDist = Math.hypot(sample.x - nearest.x, sample.y - nearest.y);
    for (let node of tree) {
      const d = Math.hypot(sample.x - node.x, sample.y - node.y);
      if (d < minDist) {
        minDist = d;
        nearest = node;
      }
    }
    // Create new node
    let dx = sample.x - nearest.x;
    let dy = sample.y - nearest.y;
    let dist = Math.hypot(dx, dy);
    if (dist > stepSize) {
      dx = (dx / dist) * stepSize;
      dy = (dy / dist) * stepSize;
    }
    let newNode = { x: nearest.x + dx, y: nearest.y + dy, parent: nearest };
    // Check if new node is valid (on road and no collision)
    if (isSegmentOnRoad(nearest, newNode) && !checkCollision(nearest, newNode, obstacles)) {
      tree.push(newNode);
      // Check if we're close to goal
      const distToGoal = Math.hypot(newNode.x - goal.x, newNode.y - goal.y);
      if (distToGoal < stepSize * 2) {
        // Try direct connection to goal
        if (isSegmentOnRoad(newNode, goal) && !checkCollision(newNode, goal, obstacles)) {
          let path = [];
          let current = newNode;
          while (current) {
            path.unshift({ x: current.x, y: current.y });
            current = current.parent;
          }
          path.push({ x: goal.x, y: goal.y });
          return path;
        }
      }
    }
  }
  return [];
}
function checkCollision(node1, node2, obstacles) {
  for (let obs of obstacles) {
    if (lineRectIntersect(node1.x, node1.y, node2.x, node2.y, obs.x, obs.y, obs.x + obs.width, obs.y + obs.height)) {
      return true;
    }
  }
  return false;
}
function lineRectIntersect(x1, y1, x2, y2, rx1, ry1, rx2, ry2) {
  function lineLine(x1, y1, x2, y2, x3, y3, x4, y4) {
    let den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4);
    if (den === 0) return false;
    let t = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / den;
    let u = ((x1 - x3) * (y1 - y2) - (y1 - y3) * (x1 - x2)) / den;
    return t >= 0 && t <= 1 && u >= 0 && u <= 1;
  }
  if (lineLine(x1, y1, x2, y2, rx1, ry1, rx1, ry2)) return true;
  if (lineLine(x1, y1, x2, y2, rx2, ry1, rx2, ry2)) return true;
  if (lineLine(x1, y1, x2, y2, rx1, ry1, rx2, ry1)) return true;
  if (lineLine(x1, y1, x2, y2, rx1, ry2, rx2, ry2)) return true;
  return false;
}
function smoothPath(path) {
  if (path.length < 3) return path;
  let smoothed = [path[0]];
  let i = 0;
  while (i < path.length - 1) {
    let maxJ = i + 1;
    for (let j = path.length - 1; j > i + 1; j--) {
      if (isSegmentOnRoad(path[i], path[j]) && !checkCollision(path[i], path[j], obstacles)) {
        maxJ = j;
        break;
      }
    }
    smoothed.push(path[maxJ]);
    i = maxJ;
  }
  return smoothed;
}
function isPathBlocked(fromIndex) {
  for (let i = fromIndex; i < currentPath.length - 1; i++) {
    if (checkCollision(currentPath[i], currentPath[i+1], obstacles)) {
      return true;
    }
  }
  return false;
}
function isCurveBlocked(fromT) {
  const samples = 50;
  let prevP = pathCurve.getPointAt(fromT);
  for (let k = 1; k <= samples; k++) {
    let t = fromT + (1 - fromT) * (k / samples);
    let p = pathCurve.getPointAt(t);
    if (checkCollision({x: prevP.x, y: prevP.z}, {x: p.x, y: p.z}, obstacles)) {
      return true;
    }
    prevP = p;
  }
  return false;
}
function updatePathVisualization() {
  if (pathLine) scene.remove(pathLine);
  pathNodes.forEach(n => scene.remove(n));
  pathNodes = [];
  if (currentPath.length > 0) {
    const visCurve = new THREE.CatmullRomCurve3(currentPath.map(p => new THREE.Vector3(p.x, 5, p.y)));
    const curvePoints = visCurve.getPoints(200);
    const lineGeometry = new THREE.BufferGeometry().setFromPoints(curvePoints);
    const lineMaterial = new THREE.LineBasicMaterial({ color: 0x00ff00, linewidth: 5 });
    pathLine = new THREE.Line(lineGeometry, lineMaterial);
    scene.add(pathLine);
    for (let i = 0; i < currentPath.length; i += Math.floor(currentPath.length / 10) + 1) {
      const pt = currentPath[i];
      const node = new THREE.Mesh(new THREE.SphereGeometry(3), new THREE.MeshBasicMaterial({ color: 0x00ffff }));
      node.position.set(pt.x, 6, pt.y);
      scene.add(node);
      pathNodes.push(node);
    }
  }
  const distance = pathCurve ? pathCurve.getLength() : 0;
  if (distanceDisplay) distanceDisplay.textContent = distance.toFixed(2) + ' units';
}
// --- Improved Obstacle creation: cars, buses, trucks, roadwork ---
function createRandomObstacle() {
  const types = ['car','bus','truck','roadwork'];
  const type = types[Math.floor(Math.random()*types.length)];
  const sizeMap = { car:18, bus:40, truck:45, roadwork:30 };
  const size = sizeMap[type] || 20;
  const obs = { x: Math.random() * (mapWidth - size - 100) + 50, y: Math.random() * (mapHeight - size - 100) + 50, width: size, height: size, type: type };
  const idx = obstacles.length;
  obstacles.push(obs);
  obstacleMeshGroups[idx] = [];
  if (type === 'car') {
    const bodyMat = new THREE.MeshStandardMaterial({ color: 0x0077cc, metalness: 0.3, roughness: 0.4 });
    const bodyGeom = new THREE.BoxGeometry(16,6,10);
    const body = new THREE.Mesh(bodyGeom, bodyMat);
    body.position.set(obs.x + obs.width/2, 3, obs.y + obs.height/2);
    body.castShadow = true;
    body.receiveShadow = true;
    body.userData = { obsIndex: idx, role: 'main', baseY: 3 };
    scene.add(body);
    obstacleMeshes.push(body);
    obstacleMeshGroups[idx].push(body);
    const wheelGeom = new THREE.CylinderGeometry(2.5,2.5,3);
    const wheelMat = new THREE.MeshStandardMaterial({ color: 0x222222 });
    const wheelOffsets = [[6,-4],[6,4],[-6,-4],[-6,4]];
    wheelOffsets.forEach(off => {
      const wheel = new THREE.Mesh(wheelGeom, wheelMat);
      wheel.rotation.z = Math.PI/2;
      wheel.position.set(body.position.x + off[0], 1.5, body.position.z + off[1]);
      wheel.userData = { obsIndex: idx, role: 'wheel', baseY: 1.5 };
      scene.add(wheel);
      obstacleMeshes.push(wheel);
      obstacleMeshGroups[idx].push(wheel);
    });
  } else if (type === 'bus') {
    const bodyMat = new THREE.MeshStandardMaterial({ color: 0xff9900, metalness: 0.2, roughness: 0.4 });
    const bodyGeom = new THREE.BoxGeometry(36,8,12);
    const body = new THREE.Mesh(bodyGeom, bodyMat);
    body.position.set(obs.x + obs.width/2, 4, obs.y + obs.height/2);
    body.castShadow=true;
    body.receiveShadow=true;
    body.userData = { obsIndex: idx, role: 'main', baseY: 4 };
    scene.add(body);
    obstacleMeshes.push(body);
    obstacleMeshGroups[idx].push(body);
    for (let i=-12;i<=12;i+=8) {
      const win = new THREE.Mesh(new THREE.BoxGeometry(6,4,0.5), new THREE.MeshStandardMaterial({color:0x222222}));
      win.position.set(body.position.x + i, body.position.y + 1, body.position.z + 5.5);
      win.userData = { obsIndex: idx, role: 'window', baseY: body.position.y + 1 };
      scene.add(win);
      obstacleMeshes.push(win);
      obstacleMeshGroups[idx].push(win);
    }
    const wheelGeom = new THREE.CylinderGeometry(3,3,3);
    for (let wx of [-10,10]) {
      for (let wz of [-5,5]) {
        const wheel = new THREE.Mesh(wheelGeom, new THREE.MeshStandardMaterial({color:0x111111}));
        wheel.rotation.z = Math.PI/2;
        wheel.position.set(body.position.x + wx, 2, body.position.z + wz);
        wheel.userData = { obsIndex: idx, role: 'wheel', baseY: 2 };
        scene.add(wheel);
        obstacleMeshes.push(wheel);
        obstacleMeshGroups[idx].push(wheel);
      }
    }
  } else if (type === 'truck') {
    const cabMat = new THREE.MeshStandardMaterial({ color: 0x5555ff, metalness:0.3 });
    const trailerMat = new THREE.MeshStandardMaterial({ color: 0x666666 });
    const cab = new THREE.Mesh(new THREE.BoxGeometry(14,8,12), cabMat);
    cab.position.set(obs.x + obs.width/2 - 10, 4, obs.y + obs.height/2);
    cab.userData = { obsIndex: idx, role:'cab', baseY:4 };
    scene.add(cab);
    obstacleMeshes.push(cab);
    obstacleMeshGroups[idx].push(cab);
    const trailer = new THREE.Mesh(new THREE.BoxGeometry(28,8,12), trailerMat);
    trailer.position.set(obs.x + obs.width/2 + 12, 4, obs.y + obs.height/2);
    trailer.userData = { obsIndex: idx, role:'trailer', baseY:4 };
    scene.add(trailer);
    obstacleMeshes.push(trailer);
    obstacleMeshGroups[idx].push(trailer);
    const wheelGeom = new THREE.CylinderGeometry(3,3,3);
    const wheelPositions = [ [-12,-6],[-12,6],[8,-6],[8,6],[18,-6],[18,6] ];
    wheelPositions.forEach(wpos => {
      const wheel = new THREE.Mesh(wheelGeom, new THREE.MeshStandardMaterial({color:0x111111}));
      wheel.rotation.z = Math.PI/2;
      wheel.position.set(obs.x + obs.width/2 + wpos[0], 2, obs.y + obs.height/2 + wpos[1]);
      wheel.userData = { obsIndex: idx, role:'wheel', baseY:2 };
      scene.add(wheel);
      obstacleMeshes.push(wheel);
      obstacleMeshGroups[idx].push(wheel);
    });
  } else if (type === 'roadwork') {
    const bar = new THREE.Mesh(new THREE.BoxGeometry(24,6,4), new THREE.MeshStandardMaterial({color:0xffcc00}));
    bar.position.set(obs.x + obs.width/2, 3, obs.y + obs.height/2);
    bar.userData = { obsIndex: idx, role:'barricade', baseY:3 };
    scene.add(bar);
    obstacleMeshes.push(bar);
    obstacleMeshGroups[idx].push(bar);
    for (let i=-1;i<=1;i++) {
      const cone = new THREE.Mesh(new THREE.ConeGeometry(3,8,8), new THREE.MeshStandardMaterial({color:0xff4500}));
      cone.position.set(bar.position.x + i*8, 4, bar.position.z + 6);
      cone.userData = { obsIndex: idx, role:'cone', baseY:4 };
      scene.add(cone);
      obstacleMeshes.push(cone);
      obstacleMeshGroups[idx].push(cone);
    }
    const lamp = new THREE.PointLight(0xffaa00, 1, 60);
    lamp.position.set(bar.position.x, 10, bar.position.z);
    bar.add(lamp);
  }
  updateObstacleCount();
}
function createConstructionZone() {
  const size = 60;
  const obs = { x: Math.random() * (mapWidth - size * 2) + size, y: Math.random() * (mapHeight - size * 2) + size, width: size, height: size, type: 'construction' };
  const idx = obstacles.length;
  obstacles.push(obs);
  obstacleMeshGroups[idx] = [];
  const block = new THREE.Mesh(new THREE.BoxGeometry(size, 12, size), new THREE.MeshStandardMaterial({color:0xffdd55}));
  block.position.set(obs.x + size/2, 6, obs.y + size/2);
  block.userData = { obsIndex: idx, role: 'main', baseY: 6 };
  scene.add(block);
  obstacleMeshes.push(block);
  obstacleMeshGroups[idx].push(block);
  const coneCount = 12;
  for (let i = 0; i < coneCount; i++) {
    const angle = (i / coneCount) * Math.PI * 2;
    const radius = size/2 + 12;
    const cx = obs.x + size/2 + Math.cos(angle) * radius;
    const cz = obs.y + size/2 + Math.sin(angle) * radius;
    const cone = new THREE.Mesh(new THREE.ConeGeometry(3,8,8), new THREE.MeshStandardMaterial({color:0xff4500}));
    cone.position.set(cx, 4, cz);
    cone.userData = { obsIndex: idx, role: 'cone', angle, radius, baseY:4 };
    scene.add(cone);
    obstacleMeshes.push(cone);
    obstacleMeshGroups[idx].push(cone);
  }
  const light = new THREE.PointLight(0xffaa00, 1, 200);
  light.position.set(0, 40, 0);
  block.add(light);
  updateObstacleCount();
}
function refreshObstacleMeshes(idx) {
  if (!obstacleMeshGroups[idx]) return;
  const obs = obstacles[idx];
  const centerX = obs.x + obs.width/2;
  const centerZ = obs.y + obs.height/2;
  obstacleMeshGroups[idx].forEach(mesh => {
    if (!mesh.userData || !mesh.userData.role) return;
    const role = mesh.userData.role;
    if (role === 'main' || role === 'cab' || role === 'trailer' || role === 'barricade') {
      mesh.position.x = centerX;
      mesh.position.z = centerZ;
      mesh.position.y = mesh.userData.baseY !== undefined ? mesh.userData.baseY : mesh.position.y;
    } else if (role === 'cone') {
      if (mesh.userData.angle !== undefined && mesh.userData.radius !== undefined) {
        const a = mesh.userData.angle;
        const r = mesh.userData.radius;
        mesh.position.x = centerX + Math.cos(a) * r;
        mesh.position.z = centerZ + Math.sin(a) * r;
        mesh.position.y = mesh.userData.baseY !== undefined ? mesh.userData.baseY : mesh.position.y;
      } else {
        mesh.position.x = centerX + (Math.random()-0.5)* (obs.width/2);
        mesh.position.z = centerZ + (Math.random()-0.5)* (obs.height/2);
      }
    } else if (role === 'wheel' || role === 'window') {
      if (mesh.userData.offset) {
        mesh.position.x = centerX + mesh.userData.offset.x;
        mesh.position.z = centerZ + mesh.userData.offset.z;
      } else {
        mesh.userData.offset = { x: mesh.position.x - centerX, z: mesh.position.z - centerZ };
        mesh.position.x = centerX + mesh.userData.offset.x;
        mesh.position.z = centerZ + mesh.userData.offset.z;
      }
      mesh.position.y = mesh.userData.baseY !== undefined ? mesh.userData.baseY : mesh.position.y;
    } else {
      mesh.position.x = centerX;
      mesh.position.z = centerZ;
    }
  });
}
// Path finding (using RRT)
function findPath() {
  const startCity = document.getElementById('startCity').value;
  const goalCity = document.getElementById('goalCity').value;
  const stepSize = parseInt(document.getElementById('stepSize').value) || 5;
  const maxIterations = 100000;
  if (startCity === goalCity) {
    alert('Please select different start and goal cities!');
    return;
  }
  const startCityPos = allPlaces[startCity];
  const goalCityPos = allPlaces[goalCity];
  const dir = { x: goalCityPos.x - startCityPos.x, y: goalCityPos.y - startCityPos.y };
  const dist = Math.hypot(dir.x, dir.y);
  if (dist < 1) return;
  const normDir = { x: dir.x / dist, y: dir.y / dist };
  const cityOffset = 35;
  const startPoint = { x: startCityPos.x + normDir.x * cityOffset, y: startCityPos.y + normDir.y * cityOffset };
  const goalPoint = { x: goalCityPos.x - normDir.x * cityOffset, y: goalCityPos.y - normDir.y * cityOffset };
  const start = startPoint;
  const goal = goalPoint;
  currentGoal = goal;
  updateStatus(pathStatus, 'Calculating...', '#ffaa00');
  let path = rrt(start, goal, obstacles, stepSize, maxIterations);
  if (path.length === 0) {
    updateStatus(pathStatus, 'No Path', '#f44336');
    alert('No path found!');
    return;
  }
  path = smoothPath(path);
  currentPath = path;
  pathCurve = new THREE.CatmullRomCurve3(currentPath.map(p => new THREE.Vector3(p.x, 8, p.y)));
  updatePathVisualization();
  pathIndex = 0;
  car.position.set(start.x, 8, start.y);
  car.t = 0;
  updateStatus(vehicleStatus, 'Ready', '#4CAF50');
  updateStatus(pathStatus, 'Path Found', '#4CAF50');
}
// Simulation control
function startSimulation() {
  if (currentPath.length === 0) {
    alert('Please find a path first!');
    return;
  }
  isSimulating = true;
  isPaused = false;
  updateStatus(vehicleStatus, 'Moving', '#2196F3');
}
function pauseSimulation() {
  isPaused = !isPaused;
  updateStatus(vehicleStatus, isPaused ? 'Paused' : 'Moving', isPaused ? '#ff9800' : '#2196F3');
}
function resetObstacles() {
  obstacles = [];
  obstacleMeshes.forEach(m=>{ try { scene.remove(m); } catch(e){} });
  obstacleMeshes = [];
  obstacleMeshGroups = [];
  updateObstacleCount();
}
// Animate loop
function animate() {
  requestAnimationFrame(animate);
  // City glow pulse & labels facing camera
  Object.values(cityMarkers).forEach(marker => {
    if (marker.glow) marker.glow.material.opacity = 0.12 + (Math.sin(Date.now()*0.002)*0.02);
    if (marker.label) marker.label.lookAt(camera.position);
  });
  // Town glow pulse & labels facing camera
  Object.values(townMarkers).forEach(marker => {
    if (marker.glow) marker.glow.material.opacity = 0.12 + (Math.sin(Date.now()*0.002)*0.02);
    if (marker.label) marker.label.lookAt(camera.position);
  });
  // NPC vehicles movement
  npcVehicles.forEach(npc => {
    const len = npc.curve.getLength();
    npc.t += npc.speed / len;
    if (npc.t > 1) {
      npc.pathPoints.reverse();
      npc.curve = new THREE.CatmullRomCurve3(npc.pathPoints.map(p => new THREE.Vector3(p.x, 8, p.y)));
      npc.t = npc.t - 1;
    }
    const pos = npc.curve.getPointAt(npc.t);
    npc.position.set(pos.x, 8, pos.z);
    const tangent = npc.curve.getTangentAt(npc.t);
    npc.rotation.y = Math.atan2(-tangent.z, tangent.x);
    npc.wheels.forEach(w => w.rotation.x += npc.speed * 0.1);
    // Update obstacle position
    if (npc.obsIndex !== undefined) {
      const obs = obstacles[npc.obsIndex];
      obs.x = npc.position.x - obs.width / 2;
      obs.y = npc.position.z - obs.height / 2;
    }
  });
  // Vehicle simulation
  if (isSimulating && !isPaused && pathCurve) {
    // Check if path is blocked, re-plan if yes
    if (isCurveBlocked(car.t)) {
      updateStatus(pathStatus, 'Re-planning...', '#ffaa00');
      const currentPos = {x: car.position.x, y: car.position.z};
      const stepSize = 5;
      const maxIterations = 100000;
      let path = rrt(currentPos, currentGoal, obstacles, stepSize, maxIterations);
      if (path.length === 0) {
        isSimulating = false;
        updateStatus(pathStatus, 'No Path', '#f44336');
      } else {
        path = smoothPath(path);
        currentPath = path;
        pathCurve = new THREE.CatmullRomCurve3(currentPath.map(p => new THREE.Vector3(p.x, 8, p.y)));
        car.t = 0;
        updatePathVisualization();
        updateStatus(pathStatus, 'Re-planned', '#4CAF50');
      }
    }
    const totalLength = pathCurve.getLength();
    car.t += simulationSpeed / totalLength;
    if (car.t >= 1) {
      isSimulating = false;
      updateStatus(vehicleStatus, 'Arrived', '#4CAF50');
      updateStatus(obstacleStatus, 'Destination Reached', '#4CAF50');
      return;
    }
    const pos = pathCurve.getPointAt(car.t);
    car.position.set(pos.x, 8, pos.z);
    const tangent = pathCurve.getTangentAt(car.t);
    car.rotation.y = Math.atan2(-tangent.z, tangent.x);
    if (car.wheels) car.wheels.forEach(w=> w.rotation.x += simulationSpeed * 0.1);
    // particle update
    if (car.particles) {
      const pos = car.particles.geometry.attributes.position.array;
      const vel = car.particles.geometry.attributes.velocity.array;
      const life = car.particles.geometry.attributes.life.array;
      for (let i=0;i<life.length;i++) {
        life[i] -= 0.01;
        if (life[i] < 0) {
          pos[i*3] = car.position.x - Math.cos(car.rotation.y) * 10;
          pos[i*3+1] = 2;
          pos[i*3+2] = car.position.z + Math.sin(car.rotation.y) * 10;
          life[i] = 1;
        } else {
          pos[i*3] += vel[i*3];
          pos[i*3+1] += vel[i*3+1];
          pos[i*3+2] += vel[i*3+2];
        }
      }
      car.particles.geometry.attributes.position.needsUpdate = true;
      car.particles.geometry.attributes.life.needsUpdate = true;
    }
    // Obstacle detection
    let detected = 'None';
    let minD = Infinity;
    obstacles.forEach(obs => {
      const ox = obs.x + obs.width/2, oz = obs.y + obs.height/2;
      const od = Math.hypot(car.position.x - ox, car.position.z - oz);
      if (od < 60 && od < minD) {
        detected = obs.type;
        minD = od;
      }
    });
    updateStatus(obstacleStatus, detected, detected==='None' ? '#4CAF50' : '#ff9800');
  }
  renderer.render(scene, camera);
}
// Pointer / Drag handlers
function setupPointerDragEvents() {
  const canvas = renderer.domElement;
  canvas.style.cursor = 'grab';
  canvas.addEventListener('pointerdown', (ev) => {
    const rect = canvas.getBoundingClientRect();
    mouse.x = ((ev.clientX - rect.left) / rect.width) * 2 - 1;
    mouse.y = -((ev.clientY - rect.top) / rect.height) * 2 + 1;
    raycaster.setFromCamera(mouse, camera);
    const intersects = raycaster.intersectObjects(obstacleMeshes, true);
    if (intersects.length > 0) {
      let chosen = null;
      for (let it of intersects) {
        if (it.object && it.object.userData && it.object.userData.obsIndex !== undefined) {
          chosen = it;
          break;
        }
      }
      if (chosen) {
        ev.stopPropagation();
        ev.preventDefault();
        const mesh = chosen.object;
        selectedObsIndex = mesh.userData.obsIndex;
        const planePoint = new THREE.Vector3();
        raycaster.ray.intersectPlane(dragPlane, planePoint);
        if (!planePoint) return;
        const obs = obstacles[selectedObsIndex];
        const center = new THREE.Vector3(obs.x + obs.width/2, 0, obs.y + obs.height/2);
        dragOffset.copy(center).sub(planePoint);
        isDragging = true;
        canvas.style.cursor = 'grabbing';
      }
    }
  });
  canvas.addEventListener('pointermove', (ev) => {
    if (!isDragging || selectedObsIndex === null) return;
    const rect = canvas.getBoundingClientRect();
    mouse.x = ((ev.clientX - rect.left) / rect.width) * 2 - 1;
    mouse.y = -((ev.clientY - rect.top) / rect.height) * 2 + 1;
    raycaster.setFromCamera(mouse, camera);
    const planePoint = new THREE.Vector3();
    raycaster.ray.intersectPlane(dragPlane, planePoint);
    if (!planePoint) return;
    const newCenter = planePoint.clone().add(dragOffset);
    const obs = obstacles[selectedObsIndex];
    obs.x = newCenter.x - obs.width/2;
    obs.y = newCenter.z - obs.height/2;
    refreshObstacleMeshes(selectedObsIndex);
  });
  const endDrag = () => {
    isDragging = false;
    selectedObsIndex = null;
    canvas.style.cursor = 'grab';
    if (isSimulating && pathCurve) {
      if (isCurveBlocked(car.t)) {
        updateStatus(pathStatus, 'Re-planning...', '#ffaa00');
        const currentPos = {x: car.position.x, y: car.position.z};
        const stepSize = 5;
        const maxIterations = 100000;
        let path = rrt(currentPos, currentGoal, obstacles, stepSize, maxIterations);
        if (path.length === 0) {
          isSimulating = false;
          updateStatus(pathStatus, 'No Path', '#f44336');
        } else {
          path = smoothPath(path);
          currentPath = path;
          pathCurve = new THREE.CatmullRomCurve3(currentPath.map(p => new THREE.Vector3(p.x, 8, p.y)));
          car.t = 0;
          updatePathVisualization();
          updateStatus(pathStatus, 'Re-planned', '#4CAF50');
        }
      }
    }
  };
  canvas.addEventListener('pointerup', endDrag);
  canvas.addEventListener('pointercancel', endDrag);
  canvas.addEventListener('pointerleave', endDrag);
}
// Event listeners: wire buttons if present
document.addEventListener('DOMContentLoaded', () => {
  document.body.style.margin = '0';
  document.body.style.overflow = 'hidden';
  // Populate start and goal city selects with all places
  const startSelect = document.getElementById('startCity');
  const goalSelect = document.getElementById('goalCity');
  if (startSelect && goalSelect) {
    Object.keys(allPlaces).sort().forEach(place => {
      const option = document.createElement('option');
      option.value = place;
      option.textContent = place;
      startSelect.appendChild(option.cloneNode(true));
      goalSelect.appendChild(option);
    });
  }
  if (document.getElementById('findPath')) document.getElementById('findPath').addEventListener('click', findPath);
  if (document.getElementById('startSimulation')) document.getElementById('startSimulation').addEventListener('click', startSimulation);
  if (document.getElementById('pauseSimulation')) document.getElementById('pauseSimulation').addEventListener('click', pauseSimulation);
  if (document.getElementById('addRandomObstacle')) document.getElementById('addRandomObstacle').addEventListener('click', createRandomObstacle);
  if (document.getElementById('addConstruction')) document.getElementById('addConstruction').addEventListener('click', createConstructionZone);
  if (document.getElementById('resetObstacles')) document.getElementById('resetObstacles').addEventListener('click', resetObstacles);
  try {
    initScene();
    updateStatus(vehicleStatus, 'Ready', '#4CAF50');
    updateStatus(pathStatus, 'Idle', '#666');
    updateStatus(trafficStatus, 'Clear', '#4CAF50');
  } catch(e) {
    console.error(e);
    alert('Initialization error: ' + e.message);
  }
});
// Resize handler
window.addEventListener('resize', () => {
  const container = document.getElementById('scene-container');
  if (!container) return;
  camera.aspect = container.clientWidth / container.clientHeight;
  camera.updateProjectionMatrix();
  renderer.setSize(container.clientWidth, container.clientHeight);
});